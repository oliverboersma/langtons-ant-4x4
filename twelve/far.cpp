// S with one more black square that its ant first reads in lap K, for a whole family of later laps at once.
// S is Payden Miller's start with 11 black squares. Written with Claude (Anthropic). MIT licence.
//   g++ -DWW=3600 -O3 -march=native -std=c++17 -o far far.cpp
//   FAMILIES=families.txt ./far K PART PARTS     proves the families of lap K in the list again (LIST=1 prints them)
//   LIST=1 ./far K PART PARTS                    looks for a family for every square of lap K (TL = seconds for each square)
//
// WHAT IS PROVED. A line "F K x y type step D order" says: let the ant start with S and the square (x,y), which S reads for the first
// time in lap K. Then it ends on the highway. For n = 1, 2, ... the same is true for S and the square (x,y) + n*step*v, which S reads
// for the first time in lap K + n*step/4. Here v moves the square outwards along with its side of the spiral. With type 1 it keeps its
// distance to the axis, with type 2 its distance to the corner, and type 3 allows both kinds of steps, mixed in any way.
// "B" is the same for squares after which the ant makes a short detour and is back on the walk of S for ever.
//
// THE ARGUMENT.
// 1. The spiral of S (as in settle.cpp): the board of the next lap is this board with a strip of four rows or columns repeated on each
//    side. The strips can be put in many places ("aligned squares", number j). So for every square p we know some moves v of a square
//    such that the board of lap K+n has at p + 4nv the colour that this board has at p: mask9. The regions between the diagonals and
//    the axes are white, and there p may move anywhere inside its region: cone().
// 2. Cuts. Across a band that the ant crosses (a side, a diagonal, an axis, a highway) we look for a block of w lines such that in
//    every stay of the ant in the band, it crosses the first line of the block and the first line after it in exactly the same way.
//    Then the block can be repeated any number of times, and the walk goes on in the same way behind the copies.
// 3. The cuts split the walk into pieces. In a later member of the family every piece is moved by n times its own shift. verify() checks:
//    the crossings of every cut, that every square belongs to one piece or block and that the shifts fit together at the cuts, that every
//    piece and every copy of a block finds the same colours after its move (by 1.), that different squares never land on the same square,
//    for any n, and that the final highway moves outwards at the full rate, so that it still leaves everything else behind.
//    Shifts are counted in units of H = step/D. With D = 2 or 4 a piece can move at a half or a quarter of the full rate.
// 4. Zigzags. Some ants fill a triangle with trips there and back, each a bit shorter than the one before. There a block of trips is
//    repeated, and copy number i of the block has i strips fewer across the trips. zigzag() checks that all trips keep the same pace,
//    that they cross the strips in the same way, and that a trip and the same trip one block later differ by exactly one strip.
// 5. Two stages. If highways later run across such a triangle, one shift for every square is not enough. Then the walk is split at the end
//    of the zigzag. The first stage gives the board of every member at that moment. between() works out how squares may move on this
//    board: with their piece, along a line in which everything repeats, or inside a triangle in which everything repeats in both
//    directions. With these moves the rest of the walk is checked like the first part. fresh() checks that squares which only the second
//    stage visits don't meet the first stage.
// The program looks for cuts and shifts by trial and error, in the part "the search". Nothing depends on how they are found: verify(),
// between() and fresh() check everything that is used, move by move and without hashes.
#include <algorithm>
#include <array>
#include <climits>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <ctime>
#include <map>
#include <set>
#include <string>
#include <vector>
using namespace std;
typedef long long ll;
typedef unsigned long long ull;
typedef unsigned __int128 M128;
#ifndef WW
#define WW 2800
#endif
enum { W = WW, O = W / 2, Q = 8, WIN = 14, LM = 192 };
static const int S[11][2] = {{-3, -2}, {-4, -2}, {-5, -1}, {-3, 1}, {-9, -6}, {-8, -7}, {-7, -8}, {-6, -7}, {-6, -6}, {4, 1}, {0, 6}};
static const int DX[4] = {0, 1, 0, -1}, DY[4] = {1, 0, -1, 0};
static const ll LIMIT = 20000000;
static inline int id(int x, int y) { return (y + O) * W + x + O; }
struct Ant {
  int x, y, h;
};
struct Ext {
  int a[4] = {INT_MIN, INT_MIN, INT_MIN, INT_MIN};
  void add(int x, int y) {
    a[0] = max(a[0], x);
    a[1] = max(a[1], -x);
    a[2] = max(a[2], y);
    a[3] = max(a[3], -y);
  }
};
static inline int step(vector<char>& b, Ant& a) {
  int p = id(a.x, a.y), c = b[p];
  b[p] ^= 1;
  a.h = (a.h + (c ? 3 : 1)) & 3;
  a.x += DX[a.h];
  a.y += DY[a.h];
  return c;
}
[[noreturn]] static void stop(const char* s) {
  printf("FAILED: %s\n", s);
  exit(1);
}
struct V2 {
  int x, y;
  bool operator==(const V2& o) const { return x == o.x && y == o.y; }
  bool operator<(const V2& o) const { return x != o.x ? x < o.x : y < o.y; }
  V2 operator+(V2 o) const { return {x + o.x, y + o.y}; }
  V2 operator-(V2 o) const { return {x - o.x, y - o.y}; }
  V2 operator*(int k) const { return {x * k, y * k}; }
};
// A region: a straight or diagonal band. s = sgn*(x or y) runs along it, o = the offset across; the band is lo<o<hi for s0<=s<=s1.
struct Reg {
  int e, axis, sgn, cross, lo, hi, s0, s1;
  V2 dir;
  int along(int x, int y) const { return sgn * (axis ? y : x); }
  int across(int x, int y) const { return axis ? x - cross * y : y - cross * x; }
};
// A cut: the block s..s+w-1 of a region is repeated; between lo and hi the ant never leaves the band sideways.
// role 0: ordinary; in a zigzag (tri>=0): 1 = across the trips' path of progress, 2 = across the trips, 3 = where those two meet
struct Cut {
  Reg r;
  int lo, hi, s, w;
  int cax = -1, clo = INT_MIN, chi = INT_MAX, tri = -1, role = 0;
  int where(int x, int y) const {
    int o = r.across(x, y), z = cax < 0 ? 0 : cax ? y : x;
    if (o < r.lo || o > r.hi || (cax >= 0 && (z < clo || z > chi))) return 0;
    return o == r.lo || o == r.hi || (cax >= 0 && (z == clo || z == chi)) ? 1 : 2;
  }  // 0 outside, 1 border, 2 inside
  bool block(int x, int y) const {
    int a = r.along(x, y);
    return a >= s && a < s + w && where(x, y) == 2;
  }
};
// inv: the trips get longer instead of shorter, so the strips across the trips are on the inner side of the block.
// A zigzag: between the times tau[k] and tau[k+1] the ant makes one trip there and back. s = out*(x or y) falls by c per trip.
struct Tri {
  bool inv;
  vector<size_t> tau;
  int pax, out, c, lsgn;
  V2 dA, dB;
  int a, w;
  vector<int> col, row, cor;
};
struct Sol {
  vector<int> t;
  V2 start = {0, 0}, x = {0, 0}, end = {0, 0};
  vector<V2> low;
};  // copies of every cut that one step adds; shifts in units H
static vector<short> mask9(W* W);
static int inner;
static M128 sums[9 * 512];  // index: triangle*512 + mask
// the six white regions between the diagonals and the seams along the right and lower axes; 0 if the square is within M of one of those
static int tri(int x, int y, int M) {
  int a = abs(x), b = abs(y);
  if (abs(a - b) <= M || (x > 0 && a > b && b <= M) || (y < 0 && b > a && a <= M)) return 0;
  return b > a ? (y > 0 ? 1 : x > 0 ? 5 : 6) : (x < 0 ? 2 : y > 0 ? 3 : 4);
}
static bool cone(int s, V2 v) {
  int a = abs(v.x), b = abs(v.y);
  switch (s) {
    case 1:
      return v.y >= a;
    case 2:
      return -v.x >= b;
    case 3:
      return v.x >= b && v.y >= 0;
    case 4:
      return v.x >= b && v.y <= 0;
    case 5:
      return -v.y >= a && v.x >= 0;
    default:
      return -v.y >= a && v.x <= 0;
  }
}
static int D, H;
static inline int cd(V2 v) { return abs(v.x) > D || abs(v.y) > D ? -1 : (v.x + D) * (2 * D + 1) + v.y + D; }
static void tables() {
  for (int m = 0; m < 512; m++) {
    vector<V2> c = {{0, 0}};
    for (int k = 0; k < D; k++) {
      set<V2> n;
      for (auto& v : c)
        for (int q = 0; q < 9; q++)
          if (m >> q & 1) n.insert(v + V2{q / 3 - 1, q % 3 - 1});
      c.assign(n.begin(), n.end());
    }
    M128 r = 0;
    for (auto& v : c) r |= (M128)1 << cd(v);
    sums[m] = r;
  }
  for (int s = 1; s < 7; s++) {
    M128 r = 0;
    for (int x = -D; x <= D; x++)
      for (int y = -D; y <= D; y++)
        if (cone(s, {x, y})) r |= (M128)1 << cd({x, y});
    for (int m = 0; m < 512; m++) { sums[s * 512 + m] = r | sums[m]; }
  }
}

static const M128* am = nullptr;  // second stage: what may move where on the board after the first stage
static inline M128 may(int p) { return am ? am[p] : sums[mask9[p]]; }
static inline bool allowed(int p, V2 v) {
  int c = cd(v);
  return c >= 0 && (may(p) >> c & 1);
}
static const char* verr = "";
// The whole argument for one family: path = the base walk; cuts; P = one or two independent steps.
static const char* base;
// One zigzag: copy number j of the trips in the block is the base trip with j extra strips across the trips.
static bool zigzag(const vector<int>& path, int p0, const vector<Cut>& C, const Tri& T) {
  auto fail = [&](const char* s) {
    verr = s;
    return false;
  };
  int N = T.tau.size() - 1, w = T.w, c = T.c;
  if (w % c) return fail("zigzag step");
  int s = w / c;
  auto S_ = [&](int p) { return T.out * (T.pax ? p / W - O : p % W - O); };
  auto Lg = [&](int p) { return T.lsgn * (T.pax ? p % W - O : p / W - O); };
  int m1 = 0, m2 = 0, X0 = S_(path[T.tau[0]] >> 2);
  for (int k = 0; k < N; k++) {
    int X = X0 - c * k;
    if (S_(path[T.tau[k]] >> 2) != X) return fail("zigzag pace");
    for (size_t q = T.tau[k]; q < T.tau[k + 1]; q++) {
      int d = S_(path[q] >> 2) - X;
      m1 = max(m1, -d);
      m2 = max(m2, d);
    }
  }
  int R = (m1 + m2) / c + 2, k0 = 0, m = m1 + m2 + c;
  while (k0 <= N && X0 - c * k0 >= T.a + w) k0++;
  if (k0 - R < 0 || k0 + s + R + 1 >= N) return fail("zigzag too short");
  int nr = T.row.size();
  vector<int> h;
  for (int q : T.row) h.push_back(C[q].s);
  // the trips up to the block cross both sides of every strip in the same way; the walk with these strips taken out
  auto cut = [&](int k, bool take, vector<int>& out, int off = 0) -> bool {  // off = w: the next strip instead
    vector<int> h;
    for (int q : T.row) h.push_back(C[q].s + off);
    out.clear();
    vector<int> P(path.begin() + T.tau[k], path.begin() + T.tau[k + 1] + 1);
    for (int q = nr - 1; q >= 0; q--) {
      vector<int> A, B;
      vector<size_t> ia, ib;
      for (size_t u = 0; u + 1 < P.size(); u++) {
        int l = Lg(P[u] >> 2), l2 = Lg(P[u + 1] >> 2);
        if (l == l2) continue;
        int ln = max(l, l2), o = S_(P[u] >> 2) * 4 + (l2 > l);
        if (ln == h[q]) A.push_back(o), ia.push_back(u);
        if (ln == h[q] + w) B.push_back(o), ib.push_back(u);
      }
      if (A != B || A.empty()) return false;
      if (!take) continue;
      vector<int> n;
      size_t at = 0;
      int sd = Lg(P[0] >> 2) < h[q] ? 0 : 1;
      if (sd) return false;  // trips start on side A
      int sh = T.lsgn * w, dq = T.pax ? -sh : -sh * W;
      size_t cr = 0;
      while (true) {
        size_t e = cr < A.size() ? (sd ? ib[cr] : ia[cr]) : P.size() - 1;
        for (size_t u = at; u <= e; u++) {
          int l = Lg(P[u] >> 2);
          if (sd ? l < h[q] + w : l >= h[q]) return false;
          n.push_back(sd ? P[u] + dq * 4 : P[u]);
        }
        if (cr >= A.size()) break;
        sd ^= 1;
        at = (sd ? ib[cr] : ia[cr]) + 1;
        cr++;
      }
      P = n;
    }
    out = P;
    return true;
  };
  vector<int> t1, t2;
  for (int k = T.inv ? k0 : 0; k < (T.inv ? N : k0 + s); k++)
    if (!cut(k, false, t1)) return fail("zigzag crossings");
  int dA = (T.dA.x + T.dA.y * W) * w * 4;
  for (int k = k0 - R; k <= k0; k++) {
    int k1 = T.inv ? k + s : k, k2 = T.inv ? k : k + s;
    if (!cut(k1, true, t1) || !cut(k1, true, t2, w) || t1 != t2) return fail("zigzag strip");
    for (int& q : t1) q += T.inv ? dA : -dA;
    t2.assign(path.begin() + T.tau[k2], path.begin() + T.tau[k2 + 1] + 1);
    if (t1 != t2) return fail("zigzag trips differ");
  }
  // the board before and after: near the block it repeats with the block
  static vector<char> pa(W * W, 0), pb(W * W, 0);
  static vector<char> vi(W * W, 0);
  vector<int> used;
  for (size_t q = 0; q < T.tau[N]; q++) {
    int p = path[q] >> 2;
    if (q < T.tau[0]) pa[p] ^= 1;
    pb[p] ^= 1;
    if (q >= T.tau[0]) {
      if (!vi[p]) used.push_back(p);
      vi[p] = 1;
    }
  }
  bool ok = true;
  auto same = [&](int p, V2 d) {
    int p2 = p + (d.x + d.y * W) * w;
    if (p == p0 || p2 == p0 || !vi[p2] || (base[p] ^ pa[p]) != (base[p2] ^ pa[p2]) || (base[p] ^ pb[p]) != (base[p2] ^ pb[p2])) ok = false;
  };
  auto dir = [&](int q) { return C[T.col[q]].r.dir; };
  for (int p : used) {
    if (!ok) break;
    int z = S_(p), l = Lg(p), q = 0;
    while (q < nr && l >= h[q] + w) q++;
    bool in = q < nr && l >= h[q];
    auto neg = [](V2 d) { return V2{-d.x, -d.y}; };
    if (abs(z - T.a) <= m) {
      same(p, dir(q));
      if (in && !T.inv) same(p, dir(q + 1));
    }
    if (abs(z - T.a - w) <= m) {
      same(p, neg(dir(q)));
      if (in && T.inv) same(p, neg(dir(q + 1)));
    }
  }
  for (size_t q = 0; q < T.tau[N]; q++) pa[path[q] >> 2] = pb[path[q] >> 2] = vi[path[q] >> 2] = 0;
  return ok ? true : fail("zigzag board");
}
struct Rec {
  vector<pair<int, int>> cells;
  vector<V2> L;
  vector<char> known;
  vector<V2> cd2;
  V2 end;
};
static Rec* rec = nullptr;         // what verify found out
static vector<int> lab(W* W, -1);  // >=1000 block, else index in L
static bool separate(const vector<Cut>& C, const vector<Sol>& P, const vector<int>& cells, const vector<array<V2, 2>>& L, const vector<char>& known,
                     const vector<V2>& cd2) {
  int nc = C.size(), np = P.size();
  auto low = [&](int c, int k) { return P[min(k, np - 1)].low[c]; };
  // 4. different squares never land on the same square. f = one of 8 directions
  int nl = L.size();
  static const V2 F[8] = {{1, 0}, {-1, 0}, {0, 1}, {0, -1}, {1, 1}, {1, -1}, {-1, 1}, {-1, -1}};
  auto dot = [](V2 a, V2 b) { return a.x * b.x + a.y * b.y; };
  vector<array<int, 8>> bmin(nc), bmax(nc);
  for (auto& a : bmin) a.fill(INT_MAX);
  for (auto& a : bmax) a.fill(INT_MIN);
  vector<array<int, 4>> box(nl, {INT_MAX, INT_MIN, INT_MAX, INT_MIN});
  for (int p : cells) {
    V2 v = {p % W - O, p / W - O};
    if (lab[p] >= 1000) {
      int c = lab[p] - 1000;
      for (int f = 0; f < 8; f++) {
        int d = dot(F[f], v);
        bmin[c][f] = min(bmin[c][f], d);
        bmax[c][f] = max(bmax[c][f], d);
      }
    } else {
      auto& b = box[lab[p]];
      b[0] = min(b[0], v.x);
      b[1] = max(b[1], v.x);
      b[2] = min(b[2], v.y);
      b[3] = max(b[3], v.y);
    }
  }
  auto smax = [&](int c, int f, int k) {
    int a = dot(F[f], low(c, k)), m = P[k].t[c] * (C[c].w / H), r = max(a, a + dot(F[f], C[c].r.dir) * m);
    return C[c].role == 3 ? max(r, a + dot(F[f], cd2[c]) * m) : r;
  };
  auto smin = [&](int c, int f, int k) {
    int a = dot(F[f], low(c, k)), m = P[k].t[c] * (C[c].w / H), r = min(a, a + dot(F[f], C[c].r.dir) * m);
    return C[c].role == 3 ? min(r, a + dot(F[f], cd2[c]) * m) : r;
  };
  // A second way to see it: all copies of a block lie on its lines in the direction dir, at places with the same remainder mod w.
  auto unit = [&](int c) {
    V2 d = C[c].r.dir;
    return d.x < 0 || (d.x == 0 && d.y < 0) ? V2{-d.x, -d.y} : d;
  };
  auto line = [](V2 d, V2 v) { return v.x * d.y - v.y * d.x; };
  auto place = [](V2 d, V2 v) { return d.x ? v.x * d.x : v.y * d.y; };
  auto key = [&](V2 d, int w, V2 v) { return (ll)(line(d, v) + 8 * O) * w + ((place(d, v) % w) + w) % w; };
  auto level = [&](V2 d, int w, V2 v) { return line(d, v) == 0 && H * place(d, v) % w == 0; };  // a difference of shifts that keeps both
  vector<vector<V2>> sq(nc);
  for (int p : cells)
    if (lab[p] >= 1000) sq[lab[p] - 1000].push_back({p % W - O, p / W - O});
  auto apart = [&](int a, int b) {
    if (C[a].role == 3 || C[b].role == 3 || !(unit(a) == unit(b))) return false;
    V2 d = unit(a);
    int w = C[a].w, q = C[b].w;
    while (q) {
      int z = w % q;
      w = q;
      q = z;
    }
    for (int k = 0; k < np; k++)
      if (!level(d, w, low(a, k) - low(b, k))) return false;
    set<ll> s;
    for (V2 v : sq[a]) s.insert(key(d, w, v));
    for (V2 v : sq[b])
      if (s.count(key(d, w, v))) return false;
    return true;
  };
  vector<set<ll>> rem(nc);
  for (int c = 0; c < nc; c++)
    if (C[c].role != 3)
      for (V2 v : sq[c]) rem[c].insert(key(unit(c), C[c].w, v));
  for (int a = 0; a < nc; a++)
    for (int b = 0; b < a; b++)
      if (known[a] && known[b] && (C[a].tri < 0 || C[a].tri != C[b].tri)) {
        bool ok = false;
        for (int f = 0; f < 8 && !ok; f++) {
          if (bmin[a][f] <= bmax[b][f]) continue;
          bool g = true;
          for (int k = 0; k < np; k++)
            if (smin(a, f, k) < smax(b, f, k)) g = false;
          ok = g;
        }
        if (!ok) ok = apart(a, b);
        if (!ok) {
          verr = "blocks meet";
          return false;
        }
      }
  vector<vector<pair<int, int>>> th(nl * nc);
  for (int l = 0; l < nl; l++)
    for (int c = 0; c < nc; c++)
      if (known[c])
        for (int f = 0; f < 8; f++) {
          bool g = true;
          for (int k = 0; k < np; k++)
            if (dot(F[f], L[l][k]) < smax(c, f, k)) g = false;
          if (g) th[l * nc + c].push_back({f, bmax[c][f]});
        }
  struct Pr {
    int b;
    V2 al, be;
  };
  vector<vector<Pr>> pr(nl);
  for (int a = 0; a < nl; a++)
    for (int b = 0; b < nl; b++)
      if (a < b) pr[a].push_back({b, (L[a][0] - L[b][0]) * H, np > 1 ? (L[a][1] - L[b][1]) * H : V2{0, 0}});
  for (int p : cells)
    if (lab[p] < 1000) {
      V2 v = {p % W - O, p / W - O};
      int l = lab[p];
      for (int c = 0; c < nc; c++)
        if (known[c]) {
          bool ok = false;
          for (auto& t : th[l * nc + c])
            if (dot(F[t.first], v) > t.second) {
              ok = true;
              break;
            }
          if (!ok && C[c].role != 3 && !rem[c].count(key(unit(c), C[c].w, v))) {
            ok = true;
            for (int k = 0; k < np; k++)
              if (!level(unit(c), C[c].w, L[l][k] - low(c, k))) ok = false;
          }
          if (!ok) {
            verr = "block meets a piece";
            return false;
          }
        }
      for (auto& t : pr[l]) {
        auto& b = box[t.b];  // v + i*al + j*be = a square with label b?
        auto away = [&](V2 z, V2 d) {
          return (z.x > b[1] && d.x >= 0) || (z.x < b[0] && d.x <= 0) || (z.y > b[3] && d.y >= 0) || (z.y < b[2] && d.y <= 0);
        };
        bool a0 = t.al == V2{0, 0}, b0 = t.be == V2{0, 0};
        if (!a0 && !b0 && t.al.x * t.be.y == t.al.y * t.be.x && dot(t.al, t.be) < 0) {
          verr = "opposite";
          return false;
        }
        for (int j = 0;; j++) {
          V2 z = v + t.be * j;
          if (j) {
            if (away(z, t.be) && (a0 || away(z, t.al))) {  // both directions lead away on the same side?
              bool s = false;
              if ((z.x > b[1] && t.be.x >= 0 && t.al.x >= 0) || (z.x < b[0] && t.be.x <= 0 && t.al.x <= 0) ||
                  (z.y > b[3] && t.be.y >= 0 && t.al.y >= 0) || (z.y < b[2] && t.be.y <= 0 && t.al.y <= 0))
                s = true;
              if (s) break;
            }
            if (j > 1200) {
              verr = "long";
              return false;
            }
          }
          for (int i = 0;; i++) {
            V2 u = z + t.al * i;
            if (i + j > 0 && abs(u.x) < O && abs(u.y) < O && lab[id(u.x, u.y)] == t.b) {
              verr = "pieces meet";
              return false;
            }
            if (a0 || away(u, t.al)) break;
          }
          if (b0) break;
        }
      }
    }
  return true;
}
// The whole argument for one family: path = the base walk; cuts; P = one or two independent steps.
static bool verify(const vector<int>& path, size_t c0, int res, int g0, int p0, const vector<Cut>& C, const vector<Tri>& TR, const vector<Sol>& P) {
  int nc = C.size(), np = P.size();
  vector<int> cells;
  vector<array<V2, 2>> L;
  struct Clean {
    vector<int>& c;
    vector<int>& l;
    ~Clean() {
      for (int q : c) l[q] = -1;
    }
  } clean{cells, lab};
  auto during = [&](int t, size_t q) { return t >= 0 && q >= TR[t].tau.front() && q < TR[t].tau.back(); };
  // 1. every stay in the band of a cut crosses both ends of the block in the same way
  for (int c1 = 0; c1 < nc; c1++) {
    const Cut& c = C[c1];
    if (c.w <= 0 || c.w % H) {
      verr = "width";
      return false;
    }
    vector<int> A, B;
    bool in = false;
    for (size_t q = 0; q <= path.size(); q++) {
      int x = 0, y = 0, s = 0;
      bool now = false;
      if (q < path.size()) {
        x = (path[q] >> 2) % W - O;
        y = (path[q] >> 2) / W - O;
        if (!during(c.tri, q)) {
          s = c.r.along(x, y);
          if (c.role == 3) {
            if (c.block(x, y)) {
              verr = "meeting block";
              return false;
            }
          } else if (s >= c.lo && s <= c.hi) {
            int u = c.where(x, y);
            if (u == 1) {
              verr = "barrier";
              return false;
            }
            now = u == 2;
          }
        }
        if ((q == 0 || (res == 1 && q >= c0) || q + 1 == path.size() || (path[q] >> 2) == p0) && c.block(x, y)) {
          verr = "block";
          return false;
        }
      }
      if (!now) {
        if (in && A != B) {
          verr = "crossings";
          return false;
        }
        A.clear();
        B.clear();
        in = false;
        continue;
      }
      in = true;
      int h = path[q] & 3;
      if ((h & 1) == !c.r.axis) {
        bool up = (h < 2) == (c.r.sgn > 0);
        int ln = up ? s + 1 : s, o = c.r.across(x, y);
        if (ln == c.s) A.push_back((o + 3 * O) * 4 + h);
        if (ln == c.s + c.w) B.push_back((o + 3 * O) * 4 + h);
      }
    }
    if (c.role != 3 && (c.lo >= c.s || c.hi < c.s + c.w)) {
      verr = "no margin";
      return false;
    }
  }
  // 2. shifts
  auto lid = [&](array<V2, 2> a) {
    for (size_t q = 0; q < L.size(); q++)
      if (L[q] == a) return (int)q;
    L.push_back(a);
    return (int)L.size() - 1;
  };
  auto low = [&](int c, int k) { return P[min(k, np - 1)].low[c]; };
  auto high = [&](int c, int k) {
    k = min(k, np - 1);
    return P[k].low[c] + C[c].r.dir * (P[k].t[c] * (C[c].w / H));
  };
  vector<char> known(nc, 0);
  array<V2, 2> cur = {P[0].start, P[np - 1].start};
  int ins = -1;
  array<V2, 2> xs = {V2{99, 99}, V2{99, 99}};
  int px = 0, py = 0, cl = lid(cur);
  for (size_t q = 0; q < path.size(); q++) {
    int p = path[q] >> 2, x = p % W - O, y = p / W - O, w = -1;
    if (lab[p] >= 1000) w = lab[p] - 1000;
    else if (lab[p] < 0) {
      for (int c = 0; c < nc; c++)
        if (C[c].block(x, y)) {
          if (w >= 0) {
            verr = "two blocks";
            return false;
          }
          w = c;
        }
      if (w >= 0) {
        lab[p] = 1000 + w;
        cells.push_back(p);
      }
    }
    if (w >= 0) {
      known[w] = 1;
      if (ins != w) {
        if (ins >= 0) {
          if (C[ins].tri < 0 || C[ins].tri != C[w].tri || !during(C[w].tri, q) || !during(C[w].tri, q - 1)) {
            verr = "block to block";
            return false;
          }
        } else {
          bool up = C[w].r.along(px, py) >= C[w].s;
          if (C[w].role == 3 && up != TR[C[w].tri].inv) {
            verr = "meeting block side";
            return false;
          }
          for (int k = 0; k < 2; k++)
            if (!(cur[k] == (up ? high(w, k) : low(w, k)))) {
              verr = "shift at a cut";
              return false;
            }
        }
        ins = w;
      }
    } else {
      if (ins >= 0) {
        bool up = C[ins].r.along(x, y) >= C[ins].s;
        if (C[ins].role == 3 && up != TR[C[ins].tri].inv) {
          verr = "meeting block side";
          return false;
        }
        for (int k = 0; k < 2; k++) cur[k] = up ? high(ins, k) : low(ins, k);
        ins = -1;
        cl = lid(cur);
      }
      if (lab[p] < 0) {
        lab[p] = cl;
        cells.push_back(p);
        for (int k = 0; k < np; k++)
          if (!allowed(p, cur[k])) {
            verr = "board";
            return false;
          }
      } else if (lab[p] != cl) {
        verr = "two shifts";
        return false;
      }
      if (p == p0) xs = cur;
    }
    px = x;
    py = y;
  }
  if (ins >= 0) {
    verr = "end in a block";
    return false;
  }
  for (int k = 0; k < np; k++) {
    if (!(xs[k] == P[k].x)) {
      verr = "square";
      return false;
    }
    V2 e = cur[k];
    int sg[4] = {e.x, -e.x, e.y, -e.y};
    if (res == 1 && sg[g0] != D) {
      verr = "highway side";
      return false;
    }
  }
  // zigzags: the cuts of one belong together
  vector<V2> cd2(nc, V2{0, 0});  // for a meeting block: the second direction
  for (size_t t = 0; t < TR.size(); t++) {
    const Tri& T = TR[t];
    if (res == 1 && T.tau.back() > c0) {
      verr = "zigzag at the end";
      return false;
    }
    int nr = T.row.size();
    if ((int)T.col.size() != nr + 1 || (int)T.cor.size() != nr) {
      verr = "zigzag cuts";
      return false;
    }
    for (size_t u = 0; u < t; u++)
      if (!(TR[u].tau.back() <= T.tau.front() || T.tau.back() <= TR[u].tau.front())) {
        verr = "zigzags overlap";
        return false;
      }
    if (!(C[T.col[0]].r.dir == T.dA) || !(C[T.col[nr]].r.dir == T.dB)) {
      verr = "zigzag directions";
      return false;
    }
    V2 leg = T.pax ? V2{T.lsgn, 0} : V2{0, T.lsgn};
    for (int q = 0; q <= nr; q++) {
      const Cut& c = C[T.col[q]];
      if (c.role != 1 || c.tri != (int)t || c.w != T.w || c.s != T.a || c.r.axis != T.pax || c.r.sgn != T.out) {
        verr = "zigzag column";
        return false;
      }
      for (int k = 0; k < np; k++)
        if (P[k].t[T.col[q]] != P[k].t[T.col[0]] || (!T.inv && !(P[k].low[T.col[q]] == P[k].low[T.col[0]]))) {
          verr = "zigzag copies";
          return false;
        }
    }
    for (int q = 0; q < nr; q++) {
      const Cut &c = C[T.row[q]], &e = C[T.cor[q]];
      if (c.role != 2 || e.role != 3 || c.tri != (int)t || e.tri != (int)t || c.w != T.w || e.w != T.w || e.s != T.a || e.r.axis != T.pax ||
          e.r.sgn != T.out || c.r.axis != 1 - T.pax || c.r.sgn != T.lsgn || !(c.r.dir == leg) || (q && C[T.row[q - 1]].s + T.w >= c.s)) {
        verr = "zigzag row";
        return false;
      }
      V2 dq = C[T.col[q]].r.dir, dn = C[T.col[q + 1]].r.dir;
      if (!(T.inv ? dq == dn + leg : dn == dq + leg) || !(e.r.dir == dq)) {
        verr = "zigzag directions";
        return false;
      }
      cd2[T.cor[q]] = T.inv ? leg : dn;
      for (int k = 0; k < np; k++) {
        int n = P[k].t[T.col[0]];
        if (P[k].t[T.row[q]] != n || P[k].t[T.cor[q]] != n || !(P[k].low[T.cor[q]] == P[k].low[T.col[q]]) ||
            !(P[k].low[T.row[q]] == (T.inv ? P[k].low[T.col[q]] : P[k].low[T.col[0]] + dq * (n * T.w / H))) ||
            (T.inv && !(P[k].low[T.col[q + 1]] == P[k].low[T.col[q]] + leg * (n * T.w / H)))) {
          verr = "zigzag copies";
          return false;
        }
      }
    }
    // the blocks of the columns, the rows and their meetings are separated by the lines of the rows and of the block
    for (int p : cells) {
      int x = p % W - O, y = p / W - O, s = T.out * (T.pax ? y : x), l = T.lsgn * (T.pax ? x : y);
      if (lab[p] < 1000 || C[lab[p] - 1000].tri != (int)t) continue;
      const Cut& c = C[lab[p] - 1000];
      int q = 0;
      while (q < nr && l >= C[T.row[q]].s + T.w) q++;
      bool in = q < nr && l >= C[T.row[q]].s;
      bool blk = s >= T.a && s < T.a + T.w, rs = T.inv ? s < T.a : s >= T.a + T.w;
      int want = blk ? (in ? T.cor[q] : T.col[q]) : rs && in ? T.row[q] : -1;
      (void)c;
      if (want != lab[p] - 1000) {
        verr = "zigzag parts";
        return false;
      }
    }
    for (size_t u = T.tau.front(); u < T.tau.back(); u++) {
      int p = path[u] >> 2, x = p % W - O, y = p / W - O, s = T.out * (T.pax ? y : x), l = T.lsgn * (T.pax ? x : y);
      int q = 0;
      while (q < nr && l >= C[T.row[q]].s + T.w) q++;
      bool in = q < nr && l >= C[T.row[q]].s;
      bool blk = s >= T.a && s < T.a + T.w, rs = T.inv ? s < T.a : s >= T.a + T.w;
      int want = blk ? (in ? T.cor[q] : T.col[q]) : rs && in ? T.row[q] : -1;
      if (want >= 0 ? lab[p] != 1000 + want : lab[p] >= 1000) {
        verr = "zigzag parts";
        return false;
      }
    }
    if (!zigzag(path, p0, C, T)) return false;
  }
  // 3. boards in the blocks
  for (int p : cells)
    if (lab[p] >= 1000) {
      int c = lab[p] - 1000;
      for (int k = 0; k < np; k++)
        for (int t = 0; t <= P[k].t[c]; t++)
          if (!allowed(p, low(c, k) + C[c].r.dir * (t * (C[c].w / H))) || (C[c].role == 3 && !allowed(p, low(c, k) + cd2[c] * (t * (C[c].w / H))))) {
            verr = "board in a block";
            return false;
          }
    }
  if (!separate(C, P, cells, L, known, cd2)) return false;
  if (rec) {
    rec->cells.clear();
    for (int p : cells) rec->cells.push_back({p, lab[p]});
    rec->L.clear();
    for (auto& a : L) rec->L.push_back(a[0]);
    rec->known = known;
    rec->cd2 = cd2;
    rec->end = cur[0];
  }
  return true;
}

// A Walk is the walk of a family, or one stage of it.
struct Zig {
  vector<size_t> ta;
  int leg;
  V2 A, Bp, dA, dB;
};
struct Dat {
  vector<ull> h;
  vector<char> hit, dd;
  bool done = false;
};
struct Walk {
  vector<int> path;
  size_t from, tail;
  int res, g0, p0;
  vector<char> board;
  bool am = false;
  V2 start = {0, 0};
  int xe = -1, sx = 0, sd = 0;  // the final highway begins at move tail
  vector<Reg> hw;
  vector<Zig> zz;
  map<int, Dat> dat;
  vector<char> vis;
};
struct Found {
  vector<Cut> C;
  vector<Tri> T;
  Sol s1, s2;
};
static vector<vector<Reg>> RG(16);
static const int NV = 14, WD = 24, WB = 80, INF = 4 * O;
static string why;
static vector<int> dm(W* W, -1), cid(W* W, -1);
// ---- two stages. After the first stage the walk of every later member of the family is known up to the end of a zigzag, and so is its board.
static vector<M128> table;  // table[p]: the shifts v for which the square p + v*H*n of the n-th board after the first stage has the colour of p
static void between(const Walk& w1, const Walk& w2, const Found& f, const Sol& so, const Rec& rc) {
  static vector<int> l1(W * W, -1);
  table.resize(W * W);
  for (auto& q : rc.cells) l1[q.first] = q.second;
  const vector<char>&bd = w2.board, &vi = w1.vis;
  const vector<Cut>& C = f.C;
  auto bit = [&](V2 v) {
    int c = cd(v);
    return c < 0 ? (M128)0 : (M128)1 << c;
  };
  auto high = [&](int c) { return so.low[c] + C[c].r.dir * (so.t[c] * (C[c].w / H)); };
  vector<int> sq;
  for (int q : w2.path) sq.push_back(q >> 2);
  sort(sq.begin(), sq.end());
  sq.erase(unique(sq.begin(), sq.end()), sq.end());
  // (a) p was visited: it moves as in the first stage. Not visited: as on the board of S
  for (int p : sq) {
    int l = l1[p];
    if (l < 0) table[p] = sums[mask9[p]];
    else if (l < 1000) table[p] = bit(rc.L[l]);
    else {
      int c = l - 1000;
      M128 m = 0;
      if (C[c].role != 3)
        for (int t = 0; t <= so.t[c]; t++) m |= bit(so.low[c] + C[c].r.dir * (t * (C[c].w / H)));
      table[p] = m;
    }
  }
  auto same = [&](int p, int p2) { return vi[p] == vi[p2] && (!vi[p] || bd[p] == bd[p2]); };
  auto in = [&](int x, int y) { return abs(x) < O - 2 && abs(y) < O - 2; };
  // (b) a line of squares along a cut, in which visits and colours repeat every w: the line of a later member is longer and repeats in the
  // same way, so a square may move by any multiple of w that keeps it on the line
  auto band = [&](const Reg& r, int lo, int hi, int c) {
    int w = C[c].w, s0 = C[c].s, t = so.t[c] * (w / H);
    if (!t) return;
    V2 lw = so.low[c], hg = high(c);
    auto at = [&](int s, int o) -> int {
      int u = r.sgn * s, x = r.axis ? o + r.cross * u : u, y = r.axis ? u : o + r.cross * u;
      return in(x, y) ? id(x, y) : -1;
    };
    auto row = [&](int s, int s2, int part) -> bool {
      for (int o = lo; o <= hi; o++) {
        int p = at(s, o), p2 = at(s2, o);
        if (p < 0 || p2 < 0 || !same(p, p2)) return false;
        if (vi[p]) {
          int l = l1[p];
          if (part == 1 ? l != 1000 + c : l >= 1000 || l < 0 || !(rc.L[l] == (part ? hg : lw))) return false;
        }
      }
      return true;
    };
    for (int s = s0; s < s0 + w; s++)
      if (!row(s, s + w, 1)) return;
    int a = s0, b = s0 + w - 1;
    while (row(b + 1, b + 1 - w, 2)) b++;
    while (row(a - 1, a - 1 + w, 0)) a--;
    M128 m = 0;
    for (int u = 0; u <= t; u++)
      if (H * u % w == 0) m |= bit(lw + C[c].r.dir * u);
    for (int s = a; s <= b; s++)
      for (int o = lo; o <= hi; o++) {
        int p = at(s, o);
        if (vi[p]) l1[p] >= 0 ? (void)(table[p] |= m) : (void)0;
      }
  };
  // table[] of squares that the second stage doesn't visit is never read
  for (size_t c = 0; c < C.size(); c++)
    if (C[c].role == 0 || C[c].role == 2) {
      Reg r = C[c].r;
      int lo = max(r.lo + 1, -(int)O), hi = min(r.hi - 1, (int)O);
      if (r.cross == 0) {
        lo = max(lo, -inner - 60);
        hi = min(hi, inner + 60);
      }
      // narrow to the squares visited in the block
      int a = INT_MAX, b = INT_MIN;
      for (int s = C[c].s; s < C[c].s + C[c].w; s++)
        for (int o = lo; o <= hi; o++) {
          int u = r.sgn * s, x = r.axis ? o + r.cross * u : u, y = r.axis ? u : o + r.cross * u;
          if (in(x, y) && vi[id(x, y)]) a = min(a, o), b = max(b, o);
        }
      for (int o = a; o <= b; o++) band(r, o, o, c);
    }
  for (const Tri& T : f.T) {
    int nr = T.row.size();
    size_t N = T.tau.size() - 1;
    auto S_ = [&](int p) { return T.out * (T.pax ? p / W - O : p % W - O); };
    auto Lg = [&](int p) { return T.lsgn * (T.pax ? p % W - O : p / W - O); };
    int pA = w1.path[T.tau[0]] >> 2, X0 = S_(pA), lA = Lg(pA), c0 = T.col[0], c1 = T.col[nr];
    const Zig* z = nullptr;
    for (auto& q : w1.zz)
      if (q.ta == T.tau) z = &q;
    if (!z) continue;
    int pB = id(z->Bp.x, z->Bp.y), sB = S_(pB), lB = Lg(pB);
    auto lg = [&](V2 v) { return T.lsgn * (T.pax ? v.x : v.y); };
    auto ss = [&](V2 v) { return T.out * (T.pax ? v.y : v.x); };
    int kA = lg(T.dA), kB = lg(T.dB);
    if (ss(T.dA) != 1 || ss(T.dB) != 1) continue;
    for (int e = 0; e < 2; e++) {
      int c = e ? c1 : c0;
      const Reg& r = C[c].r;
      int o = e ? r.across(z->Bp.x, z->Bp.y) : r.across(z->A.x, z->A.y);
      for (int q = -60; q <= 60; q++) band(r, o + q, o + q, c);
    }
    // (c) the inside of the triangle: squares and colours repeat every w in both directions, and every part moves by multiples of w.
    // Then a square may make any move by multiples of w that keeps it inside the larger triangle
    const int M = 16, w = T.w, sE = X0 - T.c * (int)N;
    auto inside = [&](int p) {
      int s = S_(p), l = Lg(p);
      return s >= sE + M && s <= X0 - M && l >= lA + kA * (s - X0) + M && l <= lB + kB * (s - sB) - M;
    };
    // the blocks and strips keep the distance M from the sides, so that taking out the copies never leads out of the inside
    bool ok = T.a - 1 >= sE + M && T.a + w <= X0 - M;
    for (int q = 0; q < nr; q++)
      for (int s : {T.a - 1, T.a + w, T.inv ? sE : X0}) {
        int h = C[T.row[q]].s;
        if (h - 1 < lA + kA * (s - X0) + M || h + w > lB + kB * (s - sB) - M) ok = false;
      }
    vector<int> R;
    vector<signed char> pat(w * w, -1);  // pat: not visited, white or black, for each pair of remainders
    for (int y = -inner; y <= inner && ok; y++)
      for (int x = -inner; x <= inner; x++) {
        int p = id(x, y);
        if (!inside(p)) continue;
        R.push_back(p);
        signed char &z = pat[((x % w + w) % w) * w + (y % w + w) % w], v = vi[p] ? 1 + bd[p] : 0;
        if (z < 0) z = v;
        else if (z != v) ok = false;
        if (vi[p]) {
          int s = S_(p), l = Lg(p), q = 0;
          while (q < nr && l >= C[T.row[q]].s + w) q++;
          bool ir = q < nr && l >= C[T.row[q]].s, blk = s >= T.a && s < T.a + w, rs = T.inv ? s < T.a : s >= T.a + w;
          int b = l1[p], cq = T.col[q];
          if (blk || (ir && rs)) {
            if (b != 1000 + (blk ? (ir ? T.cor[q] : cq) : T.row[q])) ok = false;
          } else if (b < 0 || b >= 1000 || !(rc.L[b] == (s < T.a ? so.low[cq] : high(cq)))) ok = false;
        }
        if (!ok) break;
      }
    if (!ok || R.empty()) continue;
    M128 m = 0;
    V2 A = so.low[c0], B = so.low[c1];
    int t = so.t[c0] * (w / H);
    for (int x = -D; x <= D; x++)
      for (int y = -D; y <= D; y++) {
        V2 v = {x, y}, a = v - A, b = v - B;
        if ((H * (x - A.x)) % w || (H * (y - A.y)) % w || ss(v) < ss(A) || ss(v) > ss(A) + t || ss(A) != ss(B) || lg(a) < kA * ss(a) ||
            lg(b) > kB * ss(b))
          continue;
        m |= bit(v);
      }
    for (int p : R)
      if (vi[p]) table[p] |= m;
  }
  for (auto& q : rc.cells) l1[q.first] = -1;
}
// Squares that are new in the second stage never land on squares of the first stage: both sets, with their shifts, go through separate()
static bool fresh(const Found& f1, const Sol& s1, const Rec& r1, const Found& f2, const Sol& s2, const Rec& r2) {
  vector<Cut> C = f1.C;
  Sol so = s1;
  vector<char> known = r1.known;
  vector<V2> cd2 = r1.cd2;
  vector<array<V2, 2>> L;
  for (V2 v : r1.L) L.push_back({v, v});
  vector<int> cells, mp(f2.C.size());
  for (size_t c = 0; c < f2.C.size(); c++) {
    Cut q = f2.C[c];
    if (q.tri >= 0) q.tri += f1.T.size();
    int to = -1;
    for (size_t a = 0; a < f1.C.size(); a++) {
      const Cut& o = f1.C[a];
      if (o.role == 0 && q.role == 0 && o.r.axis == q.r.axis && o.r.sgn == q.r.sgn && o.r.cross == q.r.cross && o.s == q.s && o.w == q.w &&
          s1.t[a] == s2.t[c] && s1.low[a] == s2.low[c])
        to = a;
    }
    if (to < 0) {
      to = C.size();
      C.push_back(q);
      so.t.push_back(s2.t[c]);
      so.low.push_back(s2.low[c]);
      known.push_back(0);
      cd2.push_back(r2.cd2[c]);
    }
    mp[c] = to;
  }
  for (auto& q : r1.cells) lab[q.first] = q.second, cells.push_back(q.first);
  for (auto& q : r2.cells)
    if (lab[q.first] < 0) {
      int l = q.second;
      if (l >= 1000) {
        l = 1000 + mp[l - 1000];
        known[l - 1000] = 1;
      } else {
        V2 v = r2.L[l];
        l = -1;
        for (size_t u = 0; u < L.size(); u++)
          if (L[u][0] == v) l = u;
        if (l < 0) {
          l = L.size();
          L.push_back({v, v});
        }
      }
      lab[q.first] = l;
      cells.push_back(q.first);
    }
  bool ok = separate(C, {so}, cells, L, known, cd2);
  for (int p : cells) lab[p] = -1;
  return ok;
}
// ---- the search: finds cuts and shifts, all of which verify() checks
static Reg reg(Walk& w, int e2, int vv) {
  auto& hw = w.hw;
  if (e2 < 16) return RG[e2][vv];
  Reg r = hw[e2 - 16];
  static const int g1[16] = {0, 8, 16, 30, 0, 0, 16, 30, 45, 0, 45, 60, 60, 0, 16, 45},
                   g2[16] = {0, 8, 16, 30, 16, 30, 0, 0, 45, 45, 0, 60, 0, 60, 45, 16};
  r.lo -= g1[vv];
  r.hi += g2[vv];
  return r;
}
static Dat& data(Walk& w, int e2, int vv) {
  const vector<int>& path = w.path;
  auto& dat = w.dat;
  Dat& d = dat[e2 * 16 + vv];
  if (d.done) return d;
  d.done = true;
  d.h.assign(2 * O + 4, 1);
  d.hit.assign(2 * O + 4, 0);
  d.dd.assign(2 * O + 4, 0);
  const Reg r = reg(w, e2, vv);
  int sl = -INF;
  ull stay = 0;
  bool in = false;
  for (size_t q = 0; q < path.size(); q++) {
    int x = (path[q] >> 2) % W - O, y = (path[q] >> 2) / W - O, s = r.along(x, y), o = r.across(x, y);
    if (s < r.s0 || s > r.s1 || o < r.lo || o > r.hi) {
      in = false;
      continue;
    }
    if (o == r.lo || o == r.hi) {
      d.hit[s + O] = 1;
      in = false;
      continue;
    }
    if (!in) {
      stay++;
      in = true;
    }
    if (q >= w.tail) d.dd[s + O] = 1;
    int h = path[q] & 3;
    if ((h & 1) == !r.axis) {
      bool up = (h < 2) == (r.sgn > 0);
      int ln = up ? s + 1 : s;
      ull& u = d.h[ln + O];
      u = (u ^ (((ull)(o + 3 * O) * 4 + h + 1) + stay * 1000003ull)) * 0x9E3779B97F4A7C15ull;
      u ^= u >> 29;
    }
  }
  (void)sl;
  return d;
}
static void prepare(Walk& w) {
  const vector<int>& path = w.path;
  vector<char> turn(path.size(), 9);
  for (size_t q = 1; q < path.size(); q++) turn[q] = (path[q] - path[q - 1]) & 3;
  auto& hw = w.hw;
  auto& zz = w.zz;
  w.vis.assign(W * W, 0);
  for (int p : path) w.vis[p >> 2] = 1;
  {
    ll run = 0, st = 0;
    auto endrun = [&](ll q) {
      if (run < 104 * 12) return;
      int r0 = path[st] >> 2, r1 = path[q - 1] >> 2, x0 = r0 % W - O, y0 = r0 / W - O, x1 = r1 % W - O, y1 = r1 / W - O;
      if (abs(abs(x1 - x0) - abs(y1 - y0)) <= 20 && abs(x1 - x0) > 30) {
        int cr = (x1 > x0) == (y1 > y0) ? 1 : -1, om = (y0 - cr * x0 + y1 - cr * x1) / 2, lo = min(x0, x1) + 8, hi = max(x0, x1) - 8;
        while (lo <= hi && max(abs(lo), abs(cr * lo + om)) > inner - 14) lo++;
        while (lo <= hi && max(abs(hi), abs(cr * hi + om)) > inner - 14) hi--;
        bool dup = false;
        for (auto& g : hw)
          if (g.cross == cr && abs((g.lo + g.hi) / 2 - om) <= 26 && lo < g.s1 && hi > g.s0) dup = true;
        if (!dup && hi - lo > 24 && hw.size() < 30) {
          Reg r;
          r.e = 16 + hw.size();
          r.axis = 0;
          r.sgn = 1;
          r.cross = cr;
          r.lo = om - 14;
          r.hi = om + 14;
          r.s0 = lo;
          r.s1 = hi;
          r.dir = {1, cr};
          hw.push_back(r);
        }
      }
    };
    for (ll q = w.from + 105; q < (ll)turn.size(); q++) {
      if (turn[q] == turn[q - 104]) {
        if (!run) st = q;
        run++;
      } else {
        endrun(q);
        run = 0;
      }
    }
  }
  for (int ax = 0; ax < 2; ax++) {
    vector<array<int, 3>> e;
    int dir2 = 0;
    size_t ex = w.from;
    auto co = [&](size_t q) {
      int p = path[q] >> 2;
      return ax ? p / W - O : p % W - O;
    };
    auto ot = [&](size_t q) {
      int p = path[q] >> 2;
      return ax ? p % W - O : p / W - O;
    };
    for (size_t q = w.from; q < path.size(); q++) {
      int c = co(q), u = co(ex);
      if ((dir2 > 0 && c > u) || (dir2 < 0 && c < u)) {
        ex = q;
        continue;
      }
      if (!dir2) {
        if (abs(c - u) > 30) dir2 = c > u ? 1 : -1, ex = q;
      } else if (dir2 > 0 ? u - c > 30 : c - u > 30) {
        e.push_back({(int)ex, u, ot(ex)});
        dir2 = -dir2;
        ex = q;
      }
    }
    for (size_t q = 0; q + 4 < e.size();) {
      bool found = false;  // the pattern may take g = 1, 2 or 3 trips there and back
      for (int g = 1; g <= 3 && !found; g++) {
        if (q + 2 * g + 1 >= e.size()) break;
        auto dl = [&](size_t k) { return array<int, 2>{e[k + 2 * g][1] - e[k][1], e[k + 2 * g][2] - e[k][2]}; };
        const array<int, 2> d = dl(q), f = dl(q + 1);
        size_t u = q;
        while (u + 2 * g < e.size() && dl(u) == ((u - q) & 1 ? f : d)) u++;  // e[q..u+2g-1]
        if (u - q >= (g == 1 ? 31u : 20u) && d[1] == f[1] && d[1] && abs(d[1]) <= 16 && (d[0] == 0 || abs(d[0]) == abs(d[1])) &&
            (f[0] == 0 || abs(f[0]) == abs(f[1]))) {
          Zig z;
          z.leg = ax;
          size_t st = q, en = u + 2 * g - 2;
          if (d[0] != 0 && f[0] == 0) st++;
          for (size_t k = st; k <= en; k += 2 * g) z.ta.push_back(e[k][0]);
          auto pt = [&](size_t k) { return ax ? V2{e[k][2], e[k][1]} : V2{e[k][1], e[k][2]}; };
          z.A = pt(st);
          z.Bp = pt(st + 1);
          z.dA = pt(st + 2 * g) - pt(st);
          z.dB = pt(st + 1 + 2 * g) - pt(st + 1);
          zz.push_back(z);
          q = u + 2 * g - 1;
          found = true;
        }
      }
      if (!found) q++;
    }
  }
}
static ll periods(Walk& w) {
  ll per = 4;
  for (int e2 = 0; e2 < 16; e2++) {
    int bp = 0;
    for (int vv : {0, 1, 3, 6}) {
      if (e2 >= 8 && vv == 3) continue;
      const Reg r = reg(w, e2, vv);
      Dat& d = data(w, e2, vv);
      int bl = 0, bs = 0;
      for (int st = r.s0; st <= r.s1;) {
        if (d.hit[st + O]) {
          st++;
          continue;
        }
        int hi = st;
        while (hi < r.s1 && !d.hit[hi + 1 + O]) hi++;
        if (hi - st > bl) bl = hi - st, bs = st;
        st = hi + 1;
      }
      for (int P = 4; P <= 192 && P * 2 < bl && (!bp || P < bp); P += 4)
        for (int s = bs + 1; s + P <= bs + bl; s++)
          if (d.h[s + O] == d.h[s + P + O]) {
            bp = P;
            break;
          }
    }
    if (bp) {
      ll a = per, b2 = bp;
      while (b2) {
        ll c = a % b2;
        a = b2;
        b2 = c;
      }
      per = per / a * bp;
    }
  }
  return per;
}
static bool attempt(Walk& w, int LA, int order, int need, Found& out) {
  const vector<int>& path = w.path;
  auto& hw = w.hw;
  auto& zz = w.zz;
  auto& vis = w.vis;
  (void)zz;
  (void)vis;
  const int NE = 16 + hw.size();
  const int p0 = w.p0, g0 = w.g0, xe = w.xe, sx = w.sx, sd = w.sd;
  const size_t NP = path.size();
  (void)NP;
  (void)LA;
  base = w.board.data();
  bool good = false;
  const bool plain = order >= 72;
  if (plain) order -= 72;  // the last attempts leave the zigzags out
  vector<Cut> C;
  vector<Tri> TV;
  bool tbad = false;
  for (auto& z : zz) {
    if (plain) break;
    int c = abs(z.leg ? z.dA.x : z.dA.y), w = H;
    if (w % c) w = LA;
    if (w % c) {
      tbad = true;
      break;
    }
    Tri T;
    T.inv = false;
    T.tau = z.ta;
    T.pax = 1 - z.leg;
    T.out = (z.leg ? z.dA.x : z.dA.y) > 0 ? -1 : 1;
    T.c = c;
    T.dA = {-z.dA.x / c, -z.dA.y / c};
    T.dB = {-z.dB.x / c, -z.dB.y / c};
    int lA = z.leg ? z.A.y : z.A.x, lB = z.leg ? z.Bp.y : z.Bp.x;
    T.lsgn = lB > lA ? 1 : -1;
    T.w = w;
    int X0 = T.out * (z.leg ? z.A.x : z.A.y), N = z.ta.size() - 1, ti = TV.size();
    static const int fa[3] = {50, 35, 65}, fh[4] = {50, 30, 70, 15};
    int k = N * fa[order % 3] / 100;
    T.a = X0 - c * k;
    int gA = T.lsgn * lA + T.lsgn * (z.leg ? z.dA.y : z.dA.x) * k,
        gB = T.lsgn * lB + T.lsgn * (z.leg ? z.dB.y : z.dB.x) * k;  // leg coordinates of both ends at the block
    V2 leg = z.leg ? V2{0, T.lsgn} : V2{T.lsgn, 0};
    int nr = T.lsgn * ((z.leg ? T.dB.y : T.dB.x) - (z.leg ? T.dA.y : T.dA.x));
    if (nr < 0) T.inv = true, nr = -nr;
    if (nr > 2) {
      tbad = true;
      break;
    }
    int f = fh[order / 3 % 4];
    vector<int> h;
    if (nr == 1) h.push_back(gA + (gB - gA) * f / 100);
    if (nr == 2) {
      h.push_back(gA + (gB - gA) * (f / 2) / 100);
      h.push_back(gB - (gB - gA) * (f / 2) / 100);
    }
    const int g = order >= 24 && order < 48 ? 40 : 6, mg = order < 24 ? 40 : order < 48 ? 70 : 22;
    V2 d = T.dA;
    int INFc = 2 * O;
    for (int q = 0; q <= nr; q++) {
      Cut cu;
      cu.r.e = 100;
      cu.r.axis = T.pax;
      cu.r.sgn = T.out;
      int pr = T.pax ? d.y : d.x, le = T.pax ? d.x : d.y;
      cu.r.cross = pr * le;
      cu.r.s0 = cu.r.s1 = 0;
      cu.r.dir = d;
      cu.s = T.a;
      cu.w = w;
      cu.lo = T.a - g;
      cu.hi = T.a + w + g;
      cu.tri = ti;
      cu.role = 1;
      // the leg coordinate is limited by the strips on both sides and by the rails
      cu.r.lo = -3 * O;
      cu.r.hi = 3 * O;
      int l0 = q ? h[q - 1] + w - 1 : -INFc, l1 = q < nr ? h[q] : INFc;
      if (q == 0) {
        int o = (T.pax ? z.A.x : z.A.y) - cu.r.cross * (T.pax ? z.A.y : z.A.x);
        if (T.lsgn > 0) cu.r.lo = o - mg;
        else cu.r.hi = o + mg;
      }
      if (q == nr) {
        int o = (T.pax ? z.Bp.x : z.Bp.y) - cu.r.cross * (T.pax ? z.Bp.y : z.Bp.x);
        if (T.lsgn > 0) cu.r.hi = o + mg;
        else cu.r.lo = o - mg;
      }
      cu.cax = 1 - T.pax;
      cu.clo = T.lsgn > 0 ? l0 : -l1;
      cu.chi = T.lsgn > 0 ? l1 : -l0;
      T.col.push_back(C.size());
      C.push_back(cu);
      if (q < nr) {
        Cut ro;
        ro.r.e = 101;
        ro.r.axis = 1 - T.pax;
        ro.r.sgn = T.lsgn;
        ro.r.cross = 0;
        ro.r.s0 = ro.r.s1 = 0;
        ro.r.dir = leg;
        int b0 = T.inv ? T.a : T.a + w - 1;
        if ((T.out > 0) != T.inv) {
          ro.r.lo = T.out * b0;
          ro.r.hi = 3 * O;
        } else {
          ro.r.lo = -3 * O;
          ro.r.hi = T.out * b0;
        }
        // the strips end at the first empty line past the last trip (longer trips last) or, as a second try, past the first trip
        if (T.inv || order / 12 & 1) {
          int sd = T.inv ? -1 : 1, s0 = T.inv ? X0 - c * N : X0, s1 = s0;
          for (int s = s0 + sd * (T.inv ? (order / 12 & 1 ? 40 : 1) : 4); abs(s) < O - 60; s += sd) {
            bool em = true;
            for (int l = h[q] - g; l <= h[q] + w + g && em; l++) {
              int u = T.out * s, v2 = T.lsgn * l;
              if (vis[T.pax ? id(v2, u) : id(u, v2)]) em = false;
            }
            if (em) {
              s1 = s;
              break;
            }
          }
          if (s1 != s0) {
            int e = T.out * s1;
            if (e < T.out * b0) ro.r.lo = e;
            else ro.r.hi = e;
          }
        }
        ro.s = h[q];
        ro.w = w;
        ro.lo = h[q] - g;
        ro.hi = h[q] + w + g;
        ro.tri = ti;
        ro.role = 2;
        T.row.push_back(C.size());
        C.push_back(ro);
        Cut co = cu;
        co.role = 3;
        co.cax = -1;
        co.r.cross = 0;
        co.r.e = 102;
        co.r.lo = T.lsgn > 0 ? h[q] - 1 : -h[q] - w;
        co.r.hi = T.lsgn > 0 ? h[q] + w : -h[q] + 1;
        T.cor.push_back(C.size());
        C.push_back(co);
      }
      d = T.inv ? d - leg : d + leg;
    }
    TV.push_back(T);
  }
  if (tbad) return false;
  int NTC = C.size();
  for (int e2 = 0; e2 < NE; e2++) {
    vector<pair<int, int>> taken;
    for (int v0 = 0; v0 < (e2 < 16 ? NV : order % 16 < 8 ? 8 : 16); v0++) {
      static const int hs[16] = {0, 3, 2, 5, 7, 4, 6, 1, 8, 9, 10, 11, 12, 13, 14, 15};
      int vv = e2 >= 16  ? (v0 + hs[order % 16]) % (order % 16 < 8 ? 8 : 16)
               : e2 >= 8 ? (v0 + (order % 4 == 0   ? 6
                                  : order % 4 == 1 ? 0
                                  : order % 4 == 2 ? 10
                                                   : 12)) %
                               NV
               : order & 2 ? NV - 1 - v0
                           : v0;
      const Reg r = reg(w, e2, vv);
      {
        bool full = false;
        for (auto& q : taken)
          if (q.first <= r.s0 + 40 && q.second >= r.s1 - 40) full = true;
        if (full) continue;
      }
      Dat& d = data(w, e2, vv);
      for (int st = r.s0; st <= r.s1;) {
        if (d.hit[st + O]) {
          st++;
          continue;
        }
        int hi = st;
        while (hi < r.s1 && !d.hit[hi + 1 + O]) hi++;
        vector<pair<int, int>> pt = {{st, hi}};
        if (e2 == xe && sx > st && sx < hi) pt = {{st, sx - 1}, {sx + 1, hi}};
        for (auto& q : pt) {
          bool no = false;
          for (auto& t : taken)
            if (q.first <= t.second && q.second >= t.first) no = true;
          if (no) continue;
          bool got = false;
          for (int m = 1; m <= D && !got; m *= 2) {
            int w = m * H, l2 = q.first + 1, h2 = q.second - w, tries = 0;
            for (int k = 0; k <= h2 - l2 && tries < 3; k++) {
              int s = (l2 + h2) / 2 + (k & 1 ? (k + 1) / 2 : -k / 2);
              if (s < l2 || s > h2 || d.h[s + O] != d.h[s + w + O]) continue;
              bool db = false;
              for (int u = s; u < s + w; u++) db |= d.dd[u + O];
              if (db) continue;
              tries++;
              C.push_back({r, st, hi, s, w});
              taken.push_back({q.first, q.second});
              got = true;
              break;
            }
          }
        }
        st = hi + 1;
      }
    }
  }
  vector<int> painted, cells;
  vector<Cut> C2;
  for (size_t ci = 0; ci < C.size(); ci++) {
    auto& c = C[ci];
    bool keep = (int)ci < NTC;
    vector<int> sq;
    bool cl = false;
    auto put = [&](int x, int y) {
      if (abs(x) >= O || abs(y) >= O) return;
      int p = id(x, y);
      if (vis[p] && c.block(x, y)) {
        if (dm[p] >= 0) cl = true;
        sq.push_back(p);
      }
    };
    int ol = max(c.r.lo + 1, -O + 1), oh = min(c.r.hi - 1, O - 1);
    for (int s = c.s; s < c.s + c.w; s++)
      for (int o = ol; o <= oh; o++) {
        int u = c.r.sgn * s;
        if (c.r.axis) put(o + c.r.cross * u, u);
        else put(u, o + c.r.cross * u);
      }
    if (keep) {
      if (cl) { tbad = true; }
    } else if (cl || sq.empty()) continue;
    for (int p : sq) dm[p] = C2.size(), painted.push_back(p);
    C2.push_back(c);
  }
  int NC = C2.size();
  if (tbad) {
    for (int p : painted) dm[p] = -1;
    why = "zigzag cuts clash";
    return false;
  }
  vector<int> uf;
  auto fnd = [&](int q) {
    while (uf[q] != q) q = uf[q] = uf[uf[q]];
    return q;
  };
  auto uni = [&](int p, int q) {
    p = fnd(p);
    q = fnd(q);
    if (p != q) uf[p] = q;
  };
  vector<array<int, 2>> sdn(NC, {-1, -1});
  int cur = -1, ins = -1;
  bool bad = false;
  int px = 0, py = 0;
  for (size_t q = 0; q < path.size(); q++) {
    int r = path[q] >> 2, w = dm[r], x = r % W - O, y = r / W - O;
    if (w >= 0) {
      if (ins != w) {
        if (ins >= 0 && C2[ins].tri >= 0 && C2[ins].tri == C2[w].tri) {
          ins = w;
          px = x;
          py = y;
          continue;
        }
        if (ins >= 0 || cur < 0) {
          bad = true;
          break;
        }
        int& t = sdn[w][C2[w].r.along(px, py) >= C2[w].s];
        if (t < 0) t = cur;
        else uni(t, cur);
        ins = w;
        cur = -1;
      }
    } else {
      if (ins >= 0) {
        int& t = sdn[ins][C2[ins].r.along(x, y) >= C2[ins].s];
        if (t < 0) {
          t = uf.size();
          uf.push_back(t);
        }
        cur = t;
        ins = -1;
      }
      if (cur < 0) {
        cur = uf.size();
        uf.push_back(cur);
      }
      if (cid[r] < 0) {
        cid[r] = cur;
        cells.push_back(r);
      } else if (cid[r] != cur) uni(cid[r], cur);
    }
    px = x;
    py = y;
  }
  if (!bad && ins < 0 && (p0 < 0 || dm[p0] < 0)) {
    int nn = uf.size();
    vector<M128> cm(nn, ~(M128)0);
    for (int r : cells) cm[fnd(cid[r])] &= may(r);
    struct Ed {
      int c, a, b, m;
      V2 d;
      M128 dk;
    };
    vector<Ed> E;
    vector<M128> dk(NC, ~(M128)0);
    for (int p : painted) dk[dm[p]] &= may(p);
    for (int c = 0; c < NC; c++) {
      int a2 = sdn[c][0] < 0 ? -1 : fnd(sdn[c][0]), b2 = sdn[c][1] < 0 ? -1 : fnd(sdn[c][1]);
      if (a2 < 0 || b2 < 0 || a2 == b2 || C2[c].role == 3) continue;
      E.push_back({c, a2, b2, C2[c].w / H, C2[c].r.dir, dk[c]});
    }
    int sc = fnd(cid[path[0] >> 2]), ec = fnd(cur), xc = p0 < 0 ? -1 : fnd(cid[p0]);
    if (w.res == 1) {
      M128 m = 0;
      for (int u = -D; u <= D; u++)
        for (int t = -D; t <= D; t++) {
          int sg[4] = {u, -u, t, -t};
          if (sg[g0] == D) m |= (M128)1 << cd({u, t});
        }
      cm[ec] &= m;
    }
    auto solve = [&](int nd, Sol& out) -> bool {
      V2 full = w.am ? w.start : V2{D, D};
      V2 want = RG[max(xe, 0)][0].dir * (nd == 1 ? 0 : D) + (sd == 0 ? V2{0, D} : sd == 1 ? V2{D, 0} : sd == 2 ? V2{0, -D} : V2{-D, 0});
      const V2 NO = {99, 99};
      int budget = 4000, leaves = 12;
      auto okv = [&](int k, V2 s) {
        int c = cd(s);
        return c >= 0 && (cm[k] >> c & 1);
      };
      auto rec = [&](auto&& self, vector<V2> P, vector<int> t) -> bool {
        if (--budget < 0 || leaves <= 0) return false;
        for (;;) {
          int be = -1, bn = 99;
          vector<int> bo;
          bool ch = false;
          for (size_t k = 0; k < E.size(); k++) {
            auto& g = E[k];
            if (t[g.c] >= 0) continue;
            bool ka = !(P[g.a] == NO), kb = !(P[g.b] == NO);
            if (!ka && !kb) continue;
            if (!ka && g.a == -1) continue;
            vector<int> op;
            for (int u = 0; u * g.m <= D; u++) {
              V2 s = g.d * (u * g.m);
              V2 lo = ka ? P[g.a] : P[g.b] - s, h2 = lo + s;
              if (kb && !(h2 == P[g.b])) continue;
              if (!okv(g.a, lo) || !okv(g.b, h2)) continue;
              bool f = true;
              for (int q = 0; q <= u && f; q++) {
                int c = cd(lo + g.d * (q * g.m));
                f = c >= 0 && (g.dk >> c & 1);
              }
              if (f) op.push_back(u);
            }
            if (op.empty()) return false;
            if ((int)op.size() < bn) {
              bn = op.size();
              be = k;
              bo = op;
            }
            if (bn == 1) break;
          }
          if (be < 0) break;
          auto& g = E[be];
          if (bn == 1) {
            int u = bo[0];
            t[g.c] = u;
            V2 s = g.d * (u * g.m);
            if (P[g.a] == NO) P[g.a] = P[g.b] - s;
            else P[g.b] = P[g.a] + s;
            ch = true;
          } else {
            for (int q = bn - 1; q >= 0; q--) {
              auto P3 = P;
              auto t3 = t;
              int u = bo[q];
              t3[g.c] = u;
              V2 s = g.d * (u * g.m);
              if (P3[g.a] == NO) P3[g.a] = P3[g.b] - s;
              else P3[g.b] = P3[g.a] + s;
              if (self(self, P3, t3)) return true;
            }
            return false;
          }
          if (!ch) break;
        }
        for (int k = 0; k < nn; k++)
          if (fnd(k) == k && P[k] == NO) return false;
        Sol so;
        so.t.assign(NC, 0);
        for (int c = 0; c < NC; c++) so.t[c] = max(t[c], 0);
        so.low.assign(NC, V2{0, 0});
        for (int c = 0; c < NC; c++)
          if (C2[c].role != 3) {
            int a2 = sdn[c][0], b2 = sdn[c][1];
            so.low[c] = a2 >= 0 ? P[fnd(a2)] : b2 >= 0 ? P[fnd(b2)] - C2[c].r.dir * (so.t[c] * (C2[c].w / H)) : V2{0, 0};
          }
        for (auto& T : TV) {
          for (int c : T.col)
            if (sdn[c][0] < 0 && sdn[c][1] < 0) {
              so.t[c] = so.t[T.col[0]];
              so.low[c] = so.low[T.col[0]];
            }
          for (size_t q = 0; q < T.cor.size(); q++) so.t[T.cor[q]] = so.t[T.col[0]], so.low[T.cor[q]] = so.low[T.col[q]];
        }
        so.start = full;
        so.x = xc < 0 ? V2{99, 99} : want;
        so.end = P[ec];
        leaves--;
        if (!verify(path, w.tail, w.res, g0, p0, C2, TV, {so})) {
          why = verr;
          return false;
        }
        out = so;
        return true;
      };
      vector<V2> P(nn, NO);
      if (!okv(sc, full) || (xc >= 0 && (!okv(xc, want) || (sc == xc && !(want == full))))) return false;
      P[sc] = full;
      if (xc >= 0) P[xc] = want;
      return rec(rec, P, vector<int>(NC, -1));
    };
    Sol s1, s2;
    bool g = true;
    if (need & 1) g = solve(1, s1);
    if (g && need & 2) g = solve(2, s2);
    if (g && need == 3 && !verify(path, w.tail, w.res, g0, p0, C2, TV, {s1, s2})) {
      why = string("both: ") + verr;
      g = false;
    }
    if (g) {
      good = true;
      out = {C2, TV, s1, s2};
    }
  }
  for (int r : cells) cid[r] = -1;
  for (int p : painted) dm[p] = -1;
  return good;
}
int main(int n, char** v) {
  const int K = atoi(v[1]), part = atoi(v[2]), parts = atoi(v[3]);
  bool LIST = getenv("LIST");
  // FAMILIES=file: only these squares, one line "lap x y type step D order" each. Type 0: any type; step 0: any step; D 0: any D; order -1: any order.
  struct Want {
    int type, step, D, order;
  };
  map<pair<int, int>, Want> todo;
  const bool listed = getenv("FAMILIES");
  if (listed) {
    FILE* f = fopen(getenv("FAMILIES"), "r");
    if (!f) stop("no file");
    int k, x, y;
    Want w;
    while (fscanf(f, "%d %d %d %d %d %d %d", &k, &x, &y, &w.type, &w.step, &w.D, &w.order) == 7)
      if (k == K) todo[{x, y}] = w;
    fclose(f);
  }
  vector<char> b(W * W), seen(W * W);
  vector<vector<char>> B(Q), V(2);
  for (auto& s : S) b[id(s[0], s[1])] = 1;
  Ant a = {0, 0, 0};
  vector<int> lap, spath;
  vector<char> first;
  Ext e0, eS;
  for (auto& s : S) e0.add(s[0], s[1]);
  for (int k = 0;;) {
    if (max(abs(a.x), abs(a.y)) > O - 9) stop("the ant leaves the board");
    int p = id(a.x, a.y);
    if (a.x == 10 + 4 * k && a.y == 8 + 4 * k && !seen[p]) {
      if (k >= K) {
        if (a.h) stop("heading");
        B[k - K] = b;
        if (k - K < 2) V[k - K] = seen;
        if (k == K) eS = e0;
        if (k == K + Q - 1) break;
      }
      k++;
    }
    if (k == K + 1) first.push_back(!seen[p]);
    seen[p] = 1;
    e0.add(a.x, a.y);
    step(b, a);
    if (k == K + 1) lap.push_back(p * 4 + a.h);
    if (k > K) spath.push_back(p * 4 + a.h);
  }
  inner = W;
  for (int p : lap) inner = min(inner, max(abs((p >> 2) % W - O), abs((p >> 2) / W - O)));
  // aligned squares j: board and visits of the next lap = those of this lap with four strips repeated, except in windows at the corners
  auto L = [&](int j) { return -80 - 4 * j; };
  auto R = [&](int j) { return 67 + 4 * j; };
  auto Dn = [&](int j) { return -77 - 4 * j; };
  auto U = [&](int j) { return 69 + 4 * j; };
  auto win = [&](int z, int c) { return z >= c - WIN && z < c + 4 + WIN; };
  auto fits = [&](int j) {
    int l = L(j), r = R(j), d = Dn(j), u = U(j);
    if (l + 4 > r || d + 4 > u) return false;
    for (int y = -O + 6; y < O - 6; y++)
      for (int x = -O + 6; x < O - 6; x++) {
        int gx = x < l ? x + 4 : x >= r + 4 ? x - 4 : x, gy = y < d ? y + 4 : y >= u + 4 ? y - 4 : y;
        if ((B[1][id(x, y)] != B[0][id(gx, gy)] || V[1][id(x, y)] != V[0][id(gx, gy)]) && !((win(gx, l) || win(gx, r)) && (win(gy, d) || win(gy, u))))
          return false;
      }
    for (int i = 0; i < 4; i++) {
      int c = i == 0 ? l : i == 1 ? r : i == 2 ? d : u;
      vector<int> A2, B2;
      for (int p : lap) {
        int h = p & 3, x = (p >> 2) % W - O, y = (p >> 2) / W - O;
        if ((h & 1) != (i < 2)) continue;
        int ln = i < 2 ? (h == 1 ? x + 1 : x) : (h == 0 ? y + 1 : y), o = (i < 2 ? y : x) * 4 + h;
        if (ln == c) A2.push_back(o);
        if (ln == c + 4) B2.push_back(o);
      }
      if (A2 != B2 || A2.empty()) return false;
    }
    return true;
  };
  int J0 = 0, J1 = 0;
  if (!fits(0)) stop("spiral");
  while (-L(J1 + 1) + WIN < inner - 2 && fits(J1 + 1)) J1++;
  while (U(J0 - 1) > 20 && L(J0 - 1) < -20 && fits(J0 - 1)) J0--;
  {
    vector<short> col[2], row[2];
    auto side = [&](int z, bool c, int j) {
      int l = c ? L(j) : Dn(j), r = c ? R(j) : U(j);
      return z < l ? -1 : z >= r + 4 ? 1 : 0;
    };
    for (int y = -O + 8; y < O - 8; y++)
      for (int x = -O + 8; x < O - 8; x++) {
        int m = max(abs(x), abs(y)) < inner - 1 ? 1 << 4 : 0;
        // the squares j fall into at most a few ranges with the same sides; try all of them near the changes
        int cx = max(abs(x), abs(y));
        (void)cx;
        for (int j = J0; j <= J1; j++) {
          if (j > J0 + 1 && j < J1 - 1) {
            int near = min(min(abs(x - L(j)), abs(x - R(j))), min(abs(y - Dn(j)), abs(y - U(j))));
            if (near > 28) { continue; }
          }
          if ((win(x, L(j)) || win(x, R(j))) && (win(y, Dn(j)) || win(y, U(j)))) continue;
          m |= 1 << ((side(x, true, j) + 1) * 3 + side(y, false, j) + 1);
        }
        int s = max(abs(x), abs(y)) < inner - 15 ? tri(x, y, 24) : 0;
        if (s) {
          if (B[0][id(x, y)] || B[1][id(x, y)]) stop("white triangles");
          for (int q = 0; q < 9; q++)
            if (m >> q & 1 && !cone(s, {q / 3 - 1, q % 3 - 1})) stop("triangle shift");
        }
        mask9[id(x, y)] = s * 512 + m;
      }
  }
  for (int q = 0; q < Q; q++)
    for (int y = -O + 8; y < O - 8; y++)
      for (int x = -O + 8; x < O - 8; x++)
        if (max(abs(x), abs(y)) < inner + 4 * q - 15 && tri(x, y, 24) && B[q][id(x, y)]) stop("white regions");
  if (!part) printf("lap %d: %zu moves, inner %d, squares j %d..%d\n", K, lap.size(), inner, J0, J1);
  // regions: edges 0-7 half sides, 8-11 diagonals, 12-15 axes; several shapes each
  for (int e = 0; e < 16; e++)
    for (int vv = 0; vv < NV; vv++) {
      Reg r;
      r.e = e;
      r.cross = 0;
      if (e < 8) {
        static const int g[NV] = {15, 30, 50, 80, 120, 180, 15, 50, 120, 180, 30, 80, 30, 120};
        static const int mg[NV] = {24, 24, 24, 24, 24, 24, 80, 80, 80, 80, 50, 50, 120, 120};
        int sd = e / 2;
        r.axis = sd & 1;
        r.sgn = e & 1 ? -1 : 1;
        int Y0 = inner - g[vv];
        r.lo = sd < 2 ? Y0 : -INF;
        r.hi = sd < 2 ? INF : -Y0;
        r.s0 = WD + 2;
        r.s1 = Y0 - mg[vv] - 3;
        r.dir = r.axis ? V2{0, r.sgn} : V2{r.sgn, 0};
      } else {
        static const int g[NV] = {12, 60, 12, 60, 12, 60, 12, 60, 12, 60, 12, 60, 12, 60},
                         s0[NV] = {52, 52, 110, 110, 180, 180, 110, 110, 180, 180, 80, 80, 200, 200};
        int w = vv < 6 ? WD : vv < 10 ? (e >= 12 ? 36 : WB) : vv < 12 ? 48 : e >= 12 ? 70 : 120;
        r.lo = -w;
        r.hi = w;
        r.s0 = s0[vv];
        r.s1 = inner - g[vv];
        if (e < 12) {
          int sx = e < 10 ? 1 : -1, sy = e == 8 || e == 11 ? 1 : -1;
          r.axis = 0;
          r.sgn = sx;
          r.cross = sx * sy;
          r.dir = {sx, sy};
        } else {
          int sd = e - 12;
          r.axis = !(sd & 1);
          r.sgn = sd < 2 ? 1 : -1;
          r.dir = r.axis ? V2{0, r.sgn} : V2{r.sgn, 0};
        }
      }
      RG[e].push_back(r);
    }
  b = B[0];
  a = {10 + 4 * K, 8 + 4 * K, 0};
  ll cnt = 0, ok = 0, nb = 0, tot = 0;
  map<pair<int, int>, int> byc;
  int nopen = 0, nzig = 0, ntwo = 0;
  vector<int> path;
  vector<char> turn;
  vector<Ext> ext;
  for (size_t i = 0; i < lap.size(); i++) {
    int p0 = id(a.x, a.y);
    if (first[i] && (!listed || todo.count({a.x, a.y})) && cnt++ % parts == part) {
      tot++;
      int X = a.x, Y = a.y;
      Ant z = a;
      Ext e = eS;
      path.assign(lap.begin(), lap.begin() + i);
      for (int q : path) e.add((q >> 2) % W - O, (q >> 2) / W - O);
      size_t j0 = i;
      b[p0] = 1;
      turn.clear();
      ext.clear();
      ll j = 0, mis = 0, c0 = 0;
      int res = 0, g0 = -1;
      for (; j < LIMIT && !res; j++) {
        if (j % 256 == 0) ext.push_back(e);
        if (j % 128 == 0 && j - mis > 2816) {
          c0 = (mis + 104 + 255) / 256 * 256;
          if (j - c0 >= 2704) {
            Ext tail, last;
            for (ll q = j - 2704; q < j; q++) {
              int r = path[j0 + q] >> 2;
              tail.add(r % W - O, r / W - O);
              if (q >= j - 104) last.add(r % W - O, r / W - O);
            }
            int r1 = path[j0 + j - 1] >> 2, r0 = path[j0 + j - 105] >> 2, sx = r1 % W - r0 % W, sy = r1 / W - r0 / W, sh[4] = {sx, -sx, sy, -sy};
            for (int g = 0; g < 4; g++)
              if (-tail.a[g ^ 1] > ext[c0 / 256].a[g] && sh[g] == 2 && last.a[g] + last.a[g ^ 1] <= 40) res = 1, g0 = g;
            if (res) break;
          }
        }
        int q = (z.x - 10) / 4 - K;
        if (z.h == 0 && z.x - 10 == z.y - 8 && (z.x - 10) % 4 == 0 && q >= 1 && q < Q) {
          bool same = true;
          int far = inner - 1 + 4 * q;
          for (int y = -O; y < O && same; y++) {
            if (!memcmp(&b[id(-O, y)], &B[q][id(-O, y)], W)) continue;
            for (int x = -O; x < O; x++)
              if (b[id(x, y)] != B[q][id(x, y)] && (abs(x) > far || abs(y) > far)) {
                same = false;
                break;
              }
          }
          if (same) {
            res = 2;
            break;
          }
        }
        if (max(abs(z.x), abs(z.y)) > O - 8) break;
        int p = id(z.x, z.y);
        e.add(z.x, z.y);
        turn.push_back(step(b, z));
        path.push_back(p * 4 + z.h);
        if (j < 104 || turn[j] != turn[j - 104]) mis = j + 1 > 104 ? j + 1 - 104 : 0;
      }
      for (size_t q = path.size(); q-- > j0;) b[path[q] >> 2] ^= 1;
      b[p0] = 0;
      if (res == 2) {  // from the end back: how long has the ant been on S's own path?
        size_t u = path.size(), q = 0;
        int qe = (z.x - 10) / 4 - K;
        for (size_t k = 0; k < spath.size(); k++)
          if (spath[k] / 4 == id(10 + 4 * (K + qe), 8 + 4 * (K + qe))) {
            q = k;
            break;
          }
        while (u > i && q > 0 && path[u - 1] == spath[q - 1]) u--, q--;
        if (u < path.size()) u++, q++;  // the first common move may still turn on a different colour
        // the detour path[i..u) is short and its squares, and those S has read meanwhile, all move together
        vector<int> sq;
        for (size_t k = i; k < u; k++) sq.push_back(path[k] >> 2);
        for (size_t k = i; k < q; k++) sq.push_back(spath[k] >> 2);
        if (u < path.size()) sq.push_back(path[u] >> 2);
        sq.push_back(p0);
        Ext w;
        int m = 511;
        for (int p : sq) w.add(p % W - O, p / W - O), m &= mask9[p] & 511;
        bool ok2 = u - i < 2000 && w.a[0] + w.a[1] < 120 && w.a[2] + w.a[3] < 120;
        // squares that differ when it is back are never read by S again: not in the laps that follow here, and later laps stay outside
        map<int, int> df;
        df[p0] ^= 1;
        for (size_t k = i; k < u; k++) df[path[k] >> 2] ^= 1;
        for (size_t k = i; k < q; k++) df[spath[k] >> 2] ^= 1;
        set<int> D2;
        int mx = 0;
        for (auto& g : df)
          if (g.second) D2.insert(g.first), mx = max(mx, max(abs(g.first % W - O), abs(g.first / W - O)));
        for (size_t k = q; k < spath.size(); k++)
          if (D2.count(spath[k] >> 2)) ok2 = false;
        if (mx >= inner + 4 * (Q - 1)) ok2 = false;
        bool o1 = false, o2 = false;
        for (size_t k = j0; k < path.size(); k++) {
          o1 |= path[k] >> 2 == id(-3, 3);
          o2 |= path[k] >> 2 == id(-2, 9);
        }
        if (o1 && o2) ok2 = false;
        int ax = abs(X), ay = abs(Y);
        V2 v = {0, 0};
        int ty = 0;
        V2 c2 = {X > 0 ? 1 : -1, Y > 0 ? 1 : -1}, c1 = ay >= ax ? V2{0, c2.y} : V2{c2.x, 0};
        auto has = [&](V2 v) { return m >> ((v.x + 1) * 3 + v.y + 1) & 1; };
        if (has(c2)) ty = 2, v = c2;
        else if (has(c1)) ty = 1, v = c1;
        (void)v;
        if (max(abs(X), abs(Y)) < 300) ok2 = false;
        if (ok2 && ty && (!listed || !todo[{X, Y}].type || todo[{X, Y}].type == ty)) {
          nb++;
          if (LIST) printf("B %d %d %d %d 4 1 0\n", K, X, Y, ty);
        } else {
          nopen++;
          printf("OPEN %d %d back on S, no family: detour %zu, S %zu, window [%d,%d]x[%d,%d], shifts %d, ok %d, differ %zu\n", X, Y, u - i, q - i,
                 -w.a[1], w.a[0], -w.a[3], w.a[2], m, (int)ok2, D2.size());
        }
      } else if (!res) {
        nopen++;
        printf("OPEN %d %d unsettled\n", X, Y);
      } else {
        int ax = abs(X), ay = abs(Y), sd = ay >= ax ? (Y > 0 ? 0 : 2) : (X > 0 ? 1 : 3), sv = sd & 1 ? Y : X, xe = sd * 2 + (sv < 0), sx = abs(sv);
        int mid = (26 + inner - 60 - LM) / 2, need0 = sx < mid ? 1 : sx >= mid + LM ? 2 : 3, need = need0;
        Want wt = {0, 0, 0, 0};
        if (listed) wt = todo[{X, Y}];
        const int force = wt.type;
        if (force) need0 = need = force;  // 1: keeps its distance to the axis, 2: to the corner, 3: both
        Walk w;
        w.path = path;
        w.from = j0;
        w.tail = j0 + c0;
        w.res = 1;
        w.g0 = g0;
        w.p0 = p0;
        w.board = B[0];
        w.board[p0] ^= 1;
        w.xe = xe;
        w.sx = sx;
        w.sd = sd;
        prepare(w);
        bool done = false;
        int ula = 0, ud = 0, uo = 0;
        why = "no choice of cuts";
        V2 sh1 = {0, 0}, sh2 = {0, 0}, en1 = {0, 0}, en2 = {0, 0};
        clock_t t0 = clock();
        static const double TL = getenv("TL") ? atof(getenv("TL")) : 6;
        auto late = [&]() { return !(wt.step && wt.order >= 0) && double(clock() - t0) / CLOCKS_PER_SEC > TL; };
        vector<array<int, 2>> TO;
        static const int TR[][2] = {{4, 1},  {8, 1},  {8, 2},  {16, 1},  {16, 2},  {16, 4}, {12, 1},  {24, 1},  {24, 2},  {32, 1}, {32, 2},
                                    {32, 4}, {48, 1}, {48, 2}, {64, 1},  {64, 2},  {96, 1}, {96, 2},  {192, 1}, {20, 1},  {20, 2}, {40, 1},
                                    {40, 2}, {60, 1}, {80, 1}, {120, 1}, {128, 2}, {80, 2}, {160, 2}, {240, 2}, {104, 2}, {208, 2}};
        auto steps = [&](ll per) {
          TO.clear();
          if (per <= 240)
            for (auto& q : vector<array<int, 2>>{{1, 1}, {1, 2}, {2, 2}, {2, 1}, {4, 4}, {1, 4}, {2, 4}, {3, 2}, {3, 1}, {4, 2}})
              if (per * q[0] % (4 * q[1]) == 0 && per * q[0] <= 480) TO.push_back({(int)per * q[0], q[1]});
          for (int f = 0; f < 2; f++)
            for (auto& q : TR)
              if ((q[0] % per == 0) == !f) TO.push_back({q[0], q[1]});
          if (wt.step) {
            TO.clear();
            for (int d : {1, 2, 4})
              if (wt.D ? d == wt.D : wt.step % (4 * d) == 0) TO.push_back({wt.step, d});
          }
        };
        auto setD = [&](int d, int LA) {
          static int lastD = 0;
          D = d;
          H = LA / D;
          if (lastD != D) {
            tables();
            lastD = D;
          }
        };
        if (wt.order < 10000) {
          steps(periods(w));
          for (int alt = 0; alt < (need0 == 3 && !force ? 3 : 1) && !done; alt++) {
            need = need0 == 3 ? (alt == 0 ? 3 : alt) : need0;
            t0 = clock();
            for (auto& tr : TO) {
              int LA = tr[0];
              if (done || late()) break;
              if (need == 3 && LM % LA) continue;
              setD(tr[1], LA);
              for (int order = 0; order < (w.zz.empty() ? 16 : 88) && !done && !late(); order++) {
                if (wt.step && wt.order >= 0 && order != wt.order) continue;
                Found f;
                if (attempt(w, LA, order, need, f)) {
                  done = true;
                  ula = LA;
                  ud = D;
                  uo = order;
                  sh1 = f.s1.x * H;
                  sh2 = f.s2.x * H;
                  en1 = f.s1.end * H;
                  en2 = f.s2.end * H;
                }
              }
            }
          }
        }
        if (!done && need0 != 3 && !w.zz.empty() && (!wt.step || wt.order < 0 || wt.order >= 10000)) {
          need = need0;
          t0 = clock();  // two stages, split where a zigzag ends
          for (size_t z = 0; z < w.zz.size() && !done; z++) {
            if (wt.order >= 10000 && (int)z != wt.order / 10000 - 1) continue;
            size_t T = w.zz[z].ta.back() + 1;
            Walk w1 = w, w2;
            w1.path.assign(path.begin(), path.begin() + T);
            w1.tail = T;
            w1.res = 3;
            w1.hw.clear();
            w1.zz.clear();
            w1.dat.clear();
            prepare(w1);
            if (w1.zz.empty()) continue;
            w2.path.assign(path.begin() + T, path.end());
            w2.from = 0;
            w2.tail = j0 + c0 - T;
            w2.res = 1;
            w2.g0 = g0;
            w2.p0 = -1;
            w2.board = w.board;
            for (size_t q = 0; q < T; q++) w2.board[path[q] >> 2] ^= 1;
            prepare(w2);
            ll a = periods(w1), b2 = periods(w2), a0 = a, b0 = b2;
            while (b2) {
              ll c = a % b2;
              a = b2;
              b2 = c;
            }
            steps(a0 / a * b0);
            for (auto& tr : TO) {
              int LA = tr[0];
              if (done || late()) break;
              setD(tr[1], LA);
              int got = 0;
              for (int o1 = 0; o1 < 72 && !done && !late() && got < 4; o1++) {
                if (wt.order >= 10000 && o1 != wt.order / 100 % 100) continue;
                am = nullptr;
                Found f1;
                Rec r1;
                rec = &r1;
                bool g = attempt(w1, LA, o1, need, f1);
                rec = nullptr;
                if (!g) continue;
                got++;
                Sol& so = need == 1 ? f1.s1 : f1.s2;
                between(w1, w2, f1, so, r1);
                am = table.data();
                w2.am = true;
                w2.start = r1.end;
                for (int o2 = 0; o2 < 16 && !done && !late(); o2++) {
                  if (wt.order >= 10000 && o2 != wt.order % 100) continue;
                  Found f2;
                  Rec r2;
                  rec = &r2;
                  bool g2 = attempt(w2, LA, o2, 1, f2);
                  rec = nullptr;
                  if (g2 && !fresh(f1, so, r1, f2, f2.s1, r2)) {
                    g2 = false;
                    why = string("second stage: ") + verr;
                  }
                  if (g2) {
                    done = true;
                    ntwo++;
                    ula = LA;
                    ud = D;
                    uo = 10000 * (z + 1) + 100 * o1 + o2;
                    (need == 1 ? sh1 : sh2) = so.x * H;
                    (need == 1 ? en1 : en2) = f2.s1.end * H;
                  }
                }
                am = nullptr;
              }
            }
          }
        }
        int sweep = 0;
        if (!done)
          for (int e2 = 8; e2 < 16; e2++) {
            Dat& d = data(w, e2, 6);
            const Reg r = reg(w, e2, 6);
            bool all = true;
            for (int s = r.s0 + 60; s <= r.s1 - 60; s++) all &= d.hit[s + O];
            if (all) sweep++;
          }
        if (done) {
          ok++;
          if (!w.zz.empty()) nzig++;
          byc[{ula, ud}]++;
          if (LIST) printf("F %d %d %d %d %d %d %d\n", K, X, Y, need, ula, ud, uo);
          if (getenv("PREDICT"))
            printf("P %d %d %d %d %d %d %d %d %d %d %d %d\n", X, Y, ula, need, sh1.x, sh1.y, en1.x, en1.y, sh2.x, sh2.y, en2.x, en2.y);
        } else {
          nopen++;
          printf("OPEN %d %d %s; %lld moves, need %d, highways %zu\n", X, Y,
                 (sweep ? ("SWEEP " + to_string(sweep) + " " + why).c_str() : why.c_str()), j, need, w.hw.size());
        }
      }
    }
    step(b, a);
  }
  printf("part %d: squares %lld, families %lld, back on S %lld, open %d (families with a zigzag %d, in two stages %d); by width:", part, tot, ok, nb,
         nopen, nzig, ntwo);
  for (auto& f : byc) printf(" %d/%d:%d", f.first.first, f.first.second, f.second);
  puts("");
}
