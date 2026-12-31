// Langton's ant with a fixed set of black squares and up to two or three more, each of them anywhere: does it always reach the
// period-104 highway? Method, checks and limits: see README.md in this folder. It is the program of ../three-far with fixed
// black squares added and the delay taken out. Written with Claude (Anthropic). MIT licence.
//
//   g++ -O3 -march=native -std=c++17 -w -o two_more two_more.cpp
//   ./two_more core.txt 2 JOBS JOB           both extra squares anywhere, one of JOBS jobs
//   BOX=20 BEFORE=18824 ./two_more core.txt 2 JOBS JOB
//                                            the first one within BOX, or read before move BEFORE by the fixed squares
//                                            alone; the second one anywhere
//   ./two_more core.txt 1 1 0                one extra square, anywhere
//   ./two_more nine.txt 3 JOBS JOB           three extra squares, all of them anywhere
//   g++ ... -DTEST_FAR -o test_far two_more.cpp   a test of the coverage with three extra squares, see test_far.h
//
// core.txt lists the fixed squares, "x y" on each line: x east, y north, the ant at (0,0) facing north.
// White: right, black: left. A start for which no highway is found is printed as OPEN and counted. Anything else the program
// can't settle stops it with a message and exit code 3. The last line "open 0" with exit code 0 means: all reach the highway.
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cstdint>
#include <vector>
#include <algorithm>
#include <array>
#include <numeric>
using namespace std;
typedef uint64_t u64;
typedef uint8_t u8;
static const int DX[4] = {0, 1, 0, -1}, DY[4] = {1, 0, -1, 0};
#ifndef WW
#define WW 4160
#endif
enum { W = WW, O = W / 2 };
#define die(...)         \
  do {                   \
    printf(__VA_ARGS__); \
    puts("");            \
    fflush(stdout);      \
    exit(3);             \
  } while (0)
struct P {
  int x, y;
};
/* ---- reference highway: for each of 104 phases, the squares it will still read, in order, with colours ---- */
enum { NPER = 700 };
static vector<short> rx[104], ry[104];
static vector<u8> rc[104];
static int rend_[104][NPER + 1], rdx[104], rdy[104], reach_;
static u64 rword[104];
static short htab[4096];
static unsigned H(u64 w) { return (w * 0x9E3779B97F4A7C15ull) >> 52; }
static void rot(int h, int a, int b, int& x, int& y) {
  switch (h) {
    case 0:
      x = a;
      y = b;
      break;
    case 1:
      x = -b;
      y = a;
      break;
    case 2:
      x = -a;
      y = -b;
      break;
    default:
      x = b;
      y = -a;
  }
}
static void reference() {
  const int Z = 3600;
  vector<u8> b(Z * Z), c2, seen;
  int x = Z - 900, y = Z - 900, h = 0;
  u64 w = 0;
  auto st = [&](vector<u8>& g, int& X, int& Y, int& D) {
    int c = g[Y * Z + X];
    D = (D + 1 + 2 * c) & 3;
    g[Y * Z + X] = c ^ 1;
    X += DX[D];
    Y += DY[D];
    return c;
  };
  for (int t = 0; t < 10400; t++) w = w << 1 | st(b, x, y, h);
  memset(htab, -1, sizeof htab);
  for (int j = 0; j < 104; j++) {
    c2 = b;
    seen.assign(Z * Z, 0);
    int X = x, Y = y, D = h;
    rword[j] = w;
    for (int k = 0; k < NPER; k++) {
      int X1 = X, Y1 = Y;
      for (int s = 0; s < 104; s++) {
        if (!seen[Y * Z + X]) {
          seen[Y * Z + X] = 1;
          int a, c;
          rot(h, X - x, Y - y, a, c);
          rx[j].push_back(a);
          ry[j].push_back(c);
          rc[j].push_back(c2[Y * Z + X]);
          if (k > 20 && c2[Y * Z + X]) die("ref");
        }
        st(c2, X, Y, D);
        reach_ = max(reach_, max(abs(X - X1), abs(Y - Y1)));
      }
      rend_[j][k + 1] = rx[j].size();
      if (abs(X - X1) != 2 || abs(Y - Y1) != 2 || D != h) die("ref2");
      if (!k) rot(h, X - X1, Y - Y1, rdx[j], rdy[j]);
    }
    unsigned q = H(w);
    while (htab[q] >= 0) q = (q + 1) & 4095;
    htab[q] = j;
    w = w << 1 | st(b, x, y, h);
  }
}
/* ---- one run ---- */
static u8 g[W * W];
static int fr[W * W];  // board; time of first reading + 1
struct Run {
  int n;
  P c[3];
  long tc, tt;
  P drift;
  long lastc;
  int tslo[2], tshi[2];
  vector<P> ord;
  vector<int> ot;
  size_t ntail;
  int x0, x1, y0, y1;
};
static u64 hs[2][2 * W + 8];
static int tmn[2][2 * W + 8], tmx[2][2 * W + 8];
static u64 steps, runs;
static int certify(int x, int y, int h, u64 hist, const Run& r, int& kk, P& dr, const u8* g = ::g) {
  unsigned q = H(hist);
  int j;
  for (;; q = (q + 1) & 4095) {
    j = htab[q];
    if (j < 0) return 0;
    if (rword[j] == hist) break;
  }
  int ex, ey, fx, fy;
  switch (h) {
    case 0:
      ex = 1;
      ey = 0;
      fx = 0;
      fy = 1;
      break;
    case 1:
      ex = 0;
      ey = -1;
      fx = 1;
      fy = 0;
      break;
    case 2:
      ex = -1;
      ey = 0;
      fx = 0;
      fy = -1;
      break;
    default:
      ex = 0;
      ey = 1;
      fx = -1;
      fy = 0;
  }
  int px = ex + ey * W, py = fx + fy * W, vx = ex * rdx[j] + fx * rdy[j], vy = ey * rdx[j] + fy * rdy[j];
  int ax = vx > 0 ? r.x1 - x : x - r.x0, ay = vy > 0 ? r.y1 - y : y - r.y0, m = min(ax, ay),
      k = max(m, 0) / 2 + reach_ / 2 + 3;
  if (k > NPER) die("NPER");
  kk = k;
  dr = {vx, vy};
  if (x + (vx > 0 ? 1 : -1) * (2 * k + 8) < 2 || x + (vx > 0 ? 1 : -1) * (2 * k + 8) > W - 3 ||
      y + (vy > 0 ? 1 : -1) * (2 * k + 8) < 2 || y + (vy > 0 ? 1 : -1) * (2 * k + 8) > W - 3)
    die("grid");
  int n = rend_[j][k];
  const u8* o = g + y * W + x;
  for (int i = 0; i < n; i++)
    if (o[rx[j][i] * px + ry[j][i] * py] != rc[j][i]) return 0;
  return 1;
}
static int NMAX;
/* the fixed black squares: they are on every board from the start, may never be read, and are not counted in Run::c */
static vector<P> FX;
static u8 isfx[W * W];
static bool ANYTIME; /* try the last square also where the ant reads it before the others */
static void place(Run& r, u8* b) {
  for (P f : FX) {
    int X = O + f.x, Y = O + f.y;
    b[Y * W + X] = 1;
    r.x0 = min(r.x0, X), r.x1 = max(r.x1, X), r.y0 = min(r.y0, Y), r.y1 = max(r.y1, Y);
  }
}
static u64 unread_;
static bool overflow_, LEFT;
static bool PATH_ = false;
static vector<int> path_;
/* full=1: record first readings and crossings, and go on until the highway is clear of everything */
static bool run(Run& r, bool full) {
  runs++;
  overflow_ = false;
  int x = O, y = O, h = 0;
  long t = 0, stop = -1;
  u64 w = 0;
  r.x0 = r.x1 = r.y0 = r.y1 = O;
  place(r, g);
  r.lastc = -1;
  int left = r.n;
  r.ord.clear();
  r.ot.clear();
  r.ntail = 0;
  for (int i = 0; i < r.n; i++) {
    int X = O + r.c[i].x, Y = O + r.c[i].y;
    if (X < 200 || Y < 200 || X > W - 200 || Y > W - 200) {
      for (int k = 0; k < r.n; k++) printf(" (%d,%d)", r.c[k].x, r.c[k].y);
      die(" seed outside grid");
    };
    g[Y * W + X] = 1;
    r.x0 = min(r.x0, X);
    r.x1 = max(r.x1, X);
    r.y0 = min(r.y0, Y);
    r.y1 = max(r.y1, Y);
  }
  if (full)
    for (int a = 0; a < 2; a++) {
      memset(hs[a], 0, sizeof hs[a]);
      for (int i = 0; i < 2 * W + 8; i++) {
        tmn[a][i] = 1 << 30;
        tmx[a][i] = -(1 << 30);
      }
    }
  int px[104], py[104], ph[104];
  r.tc = -1;
  bool ok = true;
  P p0 = {0, 0};
  if (PATH_) path_.clear();
  for (;; t++) {
    int i = t % 104;
    if (r.tc < 0 && i == 0 && t >= 104) {
      int dx = abs(x - px[0]), dy = abs(y - py[0]);
      int kk;
      if (dx == 2 && dy == 2 && h == ph[0] && certify(x, y, h, w, r, kk, r.drift)) {
        r.tc = t;
        if (!full) break;
        stop = t + 104L * kk;
      }
    }
    if (i == 0) {
      px[0] = x;
      py[0] = y;
      ph[0] = h;
    }
    if (t == stop) {
      r.tt = t;
      r.ntail = r.ord.size();
      r.tslo[0] = r.tslo[1] = 1 << 30;
      r.tshi[0] = r.tshi[1] = -(1 << 30);
      p0 = {x, y};
    }
    if (stop >= 0 && t >= stop) {
      int s[2] = {x + y, x - y + W};
      for (int a = 0; a < 2; a++) {
        r.tslo[a] = min(r.tslo[a], s[a]);
        r.tshi[a] = max(r.tshi[a], s[a]);
      }
      if (t == stop + 104) {
        if (x - p0.x != r.drift.x || y - p0.y != r.drift.y) die("drift");
        break;
      }
    }
    if (x < 150 || y < 150 || x > W - 150 || y > W - 150 || t > 40000000) {
      overflow_ = true;
      ok = false;
      break;
    }
    u8& q = g[y * W + x];
    int c = q;
    if (full) {
      int& f = fr[y * W + x];
      if (!f) {
        f = t + 1;
        if (!isfx[y * W + x]) {
          if (c) {
            r.lastc = t;
            left--;
          }
          r.ord.push_back({x - O, y - O});
          r.ot.push_back(t);
        }
      }
    }
    h = (h + 1 + 2 * c) & 3;
    q = c ^ 1;
    w = w << 1 | c;
    if (x < r.x0) r.x0 = x;
    if (x > r.x1) r.x1 = x;
    if (y < r.y0) r.y0 = y;
    if (y > r.y1) r.y1 = y;
    int X = x + DX[h], Y = y + DY[h];
    if (PATH_ && (stop < 0 || t <= stop)) path_.push_back(y * W + x);
    if (full && (stop < 0 || t < stop)) {
      int s0 = max(x + y, X + Y), s1 = max(x - y, X - Y) + W; /* boundary s: between s-1 and s */
      int w0 = min(x - y, X - Y) + W, w1 = min(x + y, X + Y); /* smaller transverse coordinate of the move */
      hs[0][s0] = (hs[0][s0] ^ (u64)(w0 * 4 + h + 1)) * 0xD6E8FEB86659FD93ull;
      hs[0][s0] ^= hs[0][s0] >> 32;
      hs[1][s1] = (hs[1][s1] ^ (u64)(w1 * 4 + h + 1)) * 0xD6E8FEB86659FD93ull;
      hs[1][s1] ^= hs[1][s1] >> 32;
      tmn[0][s0] = min(tmn[0][s0], w0);
      tmx[0][s0] = max(tmx[0][s0], w0 + 1);
      tmn[1][s1] = min(tmn[1][s1], w1);
      tmx[1][s1] = max(tmx[1][s1], w1 + 1);
    }
    x = X;
    y = Y;
  }
  steps += t;
  for (int Y = max(0, r.y0 - 1); Y <= r.y1 + 1; Y++) {
    memset(g + Y * W + r.x0 - 1, 0, r.x1 - r.x0 + 3);
    if (full) memset(fr + Y * W + r.x0 - 1, 0, 4 * (r.x1 - r.x0 + 3));
  }
  for (int i = 0; i < r.n; i++) g[(O + r.c[i].y) * W + O + r.c[i].x] = 0;
  if (ok && full && left && r.n == NMAX) unread_++;
  if (ok && full) {
    if (left && r.n < NMAX) {
      printf("seeds:");
      for (int i = 0; i < r.n; i++) printf(" (%d,%d) read %d;", r.c[i].x, r.c[i].y, 0);
      printf(" tc %ld tt %ld drift %d %d box %d %d %d %d\n", r.tc, r.tt, r.drift.x, r.drift.y, r.x0 - O, r.x1 - O,
             r.y0 - O, r.y1 - O);
      LEFT = true;
      return true;
    }
    size_t nt = r.ord.size() - r.ntail;
    if (nt != 22) die("tail has %zu new squares", nt);
    for (int a = 0; a < 2; a++) {
      int d = a == 0 ? r.drift.x + r.drift.y : r.drift.x - r.drift.y;
      if (d > 0) r.tshi[a] = 1 << 30;
      if (d < 0) r.tslo[a] = -(1 << 30);
    }
  }
  return ok;
}
/* ---- families: squares c[j] + sum of n_i * u_i over the i that move j ---- */
struct Fam {
  int n, d;
  P c[3];
  P u[3];
  int mv[3];
};
struct Chain {
  int ax, sg, a0, q, m;
};  // axis, sign of motion, first boundary, slabs, periods per slab
static P at(const Fam& F, int j, const int* n) {
  P p = F.c[j];
  for (int i = 0; i < F.d; i++)
    if (F.mv[i] >> j & 1) {
      p.x += n[i] * F.u[i].x;
      p.y += n[i] * F.u[i].y;
    }
  return p;
}
static int S(int ax, P p) { return ax == 0 ? p.x + p.y + 2 * O : p.x - p.y + W; }
static const int MM = 150;
/* longest chains of equal crossings for parameter i; m0: slab length must be a multiple of m0 (in units of u_i) */
static bool chain(const Fam& F, const Run& r, int i, int m0, Chain& C) {
  int ax = F.u[i].x == F.u[i].y ? 0 : 1, sg = F.u[i].x > 0 ? 1 : -1, unit = abs(F.u[i].x) * 2;
  int lo = -(1 << 30), hi = 1 << 30;
  auto below = [&](P p) { lo = max(lo, S(ax, p) + 1); };
  auto above = [&](P p) { hi = min(hi, S(ax, p)); };
  if (sg > 0) below({0, 0});
  else above({0, 0});
  for (P f : FX)
    if (sg > 0) below(f);
    else above(f);
  for (int j = 0; j < F.n; j++) {
    bool m = F.mv[i] >> j & 1;
    if (m == (sg > 0)) above(r.c[j]);
    else below(r.c[j]);
  }
  double best = 1e18;
  C.q = 0;
  for (int tier = 0; tier < 2 && !C.q; tier++)
    for (int side = 0; side < 2; side++) {
      int l = lo, u = hi;
      if (side == 0) u = min(u, r.tslo[ax]);
      else l = max(l, r.tshi[ax] + 1);
      if (l < 1) l = 1;
      if (u > 2 * W) u = 2 * W;
      for (int m = tier ? m0 * (24 / m0 + 1) : m0; m <= (tier ? max(MM, 2 * m0) : 24); m += m0) {
        int st = unit * m;
        if (l + st > u) break;
        static int len[2 * W + 64];
        for (int a = u; a >= l; a--) {
          len[a] = (a + st <= u && hs[ax][a] == hs[ax][a + st] && hs[ax][a]) ? len[a + st] + 1 : 0;
          if (len[a]) {
            double cost = -(double)len[a] * m + 3.0 * m;
            if (cost < best) {
              best = cost;
              C = {ax, sg, a, len[a], m};
            }
          }
        }
      }
    }
  return C.q > 0;
}
/* The crossings of the cuts of j must not lie in the strips of i, for i<j. If some do, use fewer strips or fewer cuts.
   Checked on the path of the run. */
static bool compatible(const Fam& F, Chain* C) {
  for (int j = 0; j < F.d; j++)
    for (int i = 0; i < j; i++) {
      int si = C[i].m * abs(F.u[i].x) * 2, sj = C[j].m * abs(F.u[j].x) * 2, li = C[i].a0, ui = li + C[i].q * si;
      if (C[i].ax == C[j].ax) {
        int lj = C[j].a0, uj = lj + C[j].q * sj;
        if (!(lj > ui || uj < li)) return false;
        continue;
      }
      vector<char> bs(C[i].q, 0), bc(C[j].q + 1, 0);
      bool any = false;
      int ai = C[i].ax, aj = C[j].ax;
      for (size_t t = 0; t + 1 < path_.size(); t++) {
        P a = {path_[t] % W - O, path_[t] / W - O}, b = {path_[t + 1] % W - O, path_[t + 1] / W - O};
        int cut = max(S(aj, a), S(aj, b)) - C[j].a0;
        if (cut < 0 || cut > C[j].q * sj || cut % sj) continue;
        for (P c : {a, b}) {
          int z = S(ai, c);
          if (z >= li && z < ui) {
            any = true;
            bs[(z - li) / si] = 1;
            bc[cut / sj] = 1;
          }
        }
      }
      if (!any) continue;
      int b1 = 0, p1 = 0, b2 = 0, p2 = 0;
      for (int k = 0, n = 0; k < C[i].q; k++) {
        n = bs[k] ? 0 : n + 1;
        if (n > b1) {
          b1 = n;
          p1 = k - n + 1;
        }
      }
      for (int k = 0, n = 0; k <= C[j].q; k++) {
        n = bc[k] ? 0 : n + 1;
        if (n > b2) {
          b2 = n;
          p2 = k - n + 1;
        }
      }
      b2--;
      if (b1 < 1 && b2 < 1) return false;
      if (b2 < 1 || (b1 >= 1 && (double)b1 / C[i].q >= (double)b2 / C[j].q)) {
        C[i].a0 += p1 * si;
        C[i].q = b1;
      } else {
        C[j].a0 += p2 * sj;
        C[j].q = b2;
      }
    }
  return true;
}
/* ---- for tests: list every covered set within radius RM ---- */
static int RM = 0;
static FILE* df;
static FILE* cf; /* test: every settled set and family, ten 16-bit numbers each */
#ifdef TEST_FAR
static vector<Fam> covered; /* everything settled since the last pair or family of pairs was started */
#endif
static void emit(const Fam& F) {
#ifdef TEST_FAR
  covered.push_back(F);
  return;
#endif
  if (cf) {
    short z[10] = {};
    for (int j = 0; j < F.n; j++) z[2 * j] = F.c[j].x, z[2 * j + 1] = F.c[j].y;
    for (int i = 0; i < F.d; i++) z[4 + 3 * i] = F.u[i].x, z[5 + 3 * i] = F.u[i].y, z[6 + 3 * i] = F.mv[i];
    if (F.n == 2) fwrite(z, 2, 10, cf);
  }
  if (!RM) return;
  int n[3] = {0, 0, 0};
  auto rec = [&](auto&& self, int i) -> void {
    if (i == F.d) {
      P p[3];
      for (int j = 0; j < F.n; j++) {
        p[j] = at(F, j, n);
        if (max(abs(p[j].x), abs(p[j].y)) > RM) return;
      }
      vector<int> v;
      for (int j = 0; j < F.n; j++) v.push_back((p[j].y + 500) * 1000 + p[j].x + 500);
      sort(v.begin(), v.end());
      while (v.size() < 3) v.insert(v.begin(), 0);
      fwrite(v.data(), 4, 3, df);
      return;
    }
    for (n[i] = 0; n[i] <= 2 * RM + 5; n[i]++) self(self, i + 1);
    n[i] = 0;
  };
  rec(rec, 0);
}
/* ---- last level, sharing the common beginning: walk along the run of a fixed set and branch at every new square ---- */
struct Wk {
  int p, h;
  long t;
  u64 w;
  int x0, x1, y0, y1;
};
static const int ST[4] = {W, 1, -W, -1};
static vector<int> lg;
static u64 lh[2][2 * W + 8];
static u64 lsteps, lruns, lhruns;
static inline u64 mix(u64 a, int code) {
  a = (a ^ (u64)code) * 0xD6E8FEB86659FD93ull;
  return a ^ a >> 32;
}
static long leafT;  // moves of the last leaf until its highway was certified
/* branch: the ant is on a new square that is black instead of white. Certified? The board is restored. */
template <bool HASH>
static bool leaf(Wk s, P& drift, int* lo, int* hi, int* slo, int* shi) {
  size_t n = 0;
  if (lg.size() < 1000) lg.resize(1 << 20);
  int p = s.p, h = s.h;
  u64 w = s.w;
  g[p] = 1;
  int pp = p, ph = -1;
  bool ok = false;
  Run bx;
  bx.x0 = s.x0;
  bx.x1 = s.x1;
  bx.y0 = s.y0;
  bx.y1 = s.y1;
  if (HASH) {
    lo[0] = lo[1] = 1 << 30;
    hi[0] = hi[1] = -(1 << 30);
  }
  long stop = -1;
  for (long t = 0;;) {
    if (n + 200 > lg.size()) lg.resize(2 * lg.size());
    pp = p;
    ph = h;
    if (HASH && stop >= 0 && t >= stop) { /* one more period: where the highway stays */
      int x = p % W, y = p / W;
      for (int a = 0; a < 2; a++) {
        slo[a] = 1 << 30;
        shi[a] = -(1 << 30);
      }
      for (int i = 0; i < 104; i++) {
        int c = g[p];
        h = (h + 1 + 2 * c) & 3;
        g[p] = c ^ 1;
        lg[n++] = p;
        x = p % W;
        y = p / W;
        int z[2] = {x + y, x - y + W};
        for (int a = 0; a < 2; a++) {
          slo[a] = min(slo[a], z[a]);
          shi[a] = max(shi[a], z[a]);
        }
        p += ST[h];
      }
      for (int a = 0; a < 2; a++) {
        int d = a == 0 ? drift.x + drift.y : drift.x - drift.y;
        if (d > 0) shi[a] = 1 << 30;
        if (d < 0) slo[a] = -(1 << 30);
      }
      break;
    }
    for (int b = 0; b < 13; b++) {
      for (int i = 0; i < 8; i++) {
        int c = g[p];
        h = (h + 1 + 2 * c) & 3;
        g[p] = c ^ 1;
        lg[n++] = p;
        w = w << 1 | c;
        if (HASH) {
          int x = p % W, y = p / W, X = x + DX[h], Y = y + DY[h], s0 = max(x + y, X + Y), s1 = max(x - y, X - Y) + W,
              w0 = min(x - y, X - Y) + W, w1 = min(x + y, X + Y);
          lh[0][s0] = mix(lh[0][s0], w0 * 4 + h + 1);
          lh[1][s1] = mix(lh[1][s1], w1 * 4 + h + 1);
          lo[0] = min(lo[0], s0);
          hi[0] = max(hi[0], s0);
          lo[1] = min(lo[1], s1);
          hi[1] = max(hi[1], s1);
        }
        p += ST[h];
      }
      int x = p % W, y = p / W;
      if (x - 5 < bx.x0) bx.x0 = x - 5;
      if (x + 5 > bx.x1) bx.x1 = x + 5;
      if (y - 5 < bx.y0) bx.y0 = y - 5;
      if (y + 5 > bx.y1) bx.y1 = y + 5;
    }
    t += 104;
    int d = p - pp, x = p % W, y = p / W;
    if (x < 150 || y < 150 || x > W - 150 || y > W - 150 || t > 40000000) {
      ok = false;
      break;
    }
    if (stop < 0 && h == ph && (d == 2 * W + 2 || d == 2 * W - 2 || d == -2 * W + 2 || d == -2 * W - 2)) {
      int kk;
      if (certify(x, y, h, w, bx, kk, drift)) {
        ok = true;
        leafT = t;
        if (!HASH) break;
        stop = t + 104L * kk;
      }
    }
  }
  lsteps += n;
  lruns++;
  lhruns += HASH;
  for (size_t i = 0; i < n; i++) g[lg[i]] ^= 1;
  g[s.p] = 0;
  return ok && (!HASH || stop >= 0);
}
/* single placements: four boards advanced together */
enum { LN = 4 };
struct Lane {
  u8 *g, *p, *pp;
  int h, ph, on;
  long t;
  Run b;
  P c[3];
  int n;
};
static Lane la[LN];
static long longest; /* moves until the highway was certified, single sets */
static u64 open_;
static int nfree = LN;
static void lclear(Lane& l) {
  for (int Y = l.b.y0; Y <= l.b.y1; Y++) memset(l.g + Y * W + l.b.x0, 0, l.b.x1 - l.b.x0 + 1);
  l.on = 0;
  nfree++;
}
static inline void lgrow(Lane& l, int m) {
  int o = l.p - l.g, x = o % W, y = o / W;
  l.b.x0 = min(l.b.x0, x - m);
  l.b.x1 = max(l.b.x1, x + m);
  l.b.y0 = min(l.b.y0, y - m);
  l.b.y1 = max(l.b.y1, y + m);
}
static void lafter(Lane& l) {
  long d = l.p - l.pp;
  l.t += 104;
  lgrow(l, 52);
  int o = l.p - l.g, x = o % W, y = o / W;
  if (x < 250 || y < 250 || x > W - 250 || y > W - 250 || l.t > 40000000) { /* no highway found: reported, not hidden */
    printf("OPEN: fixed squares and");
    for (int i = 0; i < l.n; i++) printf(" (%d,%d)", l.c[i].x, l.c[i].y);
    printf(", %ld moves\n", l.t);
    open_++;
    lclear(l);
    return;
  }
  if (l.h == l.ph && (d == 2 * W + 2 || d == 2 * W - 2 || d == -2 * W + 2 || d == -2 * W - 2)) {
    u64 w = 0;
    for (int i = 0; i < 64; i++) {
      int c = *l.p;
      l.h = (l.h + 1 + 2 * c) & 3;
      *l.p = c ^ 1;
      w = w << 1 | c;
      l.p += ST[l.h];
    }
    l.t += 64;
    lsteps += 64;
    lgrow(l, 52);
    o = l.p - l.g;
    int kk;
    P dr;
    if (certify(o % W, o / W, l.h, w, l.b, kk, dr, l.g)) {
      longest = max(longest, l.t);
      lclear(l);
      return;
    }
  }
  l.pp = l.p;
  l.ph = l.h;
}
static void lpump() {
#define V(i)          \
  u8* p##i = la[i].p; \
  int h##i = la[i].h;
#define Q(i)                       \
  {                                \
    int c = *p##i;                 \
    h##i = (h##i + 1 + 2 * c) & 3; \
    *p##i = c ^ 1;                 \
    p##i += ST[h##i];              \
  }
#define Z(i)      \
  la[i].p = p##i; \
  la[i].h = h##i;
  V(0) V(1) V(2) V(3) for (int s = 0; s < 104; s++){Q(0) Q(1) Q(2) Q(3)} Z(0) Z(1) Z(2) Z(3) lsteps += 4 * 104;
  for (int i = 0; i < LN; i++) lafter(la[i]);
}
static void ldrain() {
  for (int i = 0; i < LN; i++)
    while (la[i].on) {
      Lane& l = la[i];
      for (int s = 0; s < 104; s++) {
        int c = *l.p;
        l.h = (l.h + 1 + 2 * c) & 3;
        *l.p = c ^ 1;
        l.p += ST[l.h];
      }
      lsteps += 104;
      lafter(l);
    }
}
/* the ant is on a new square of the board g, which is black instead of white */
static void enqueue(const Wk& s, const Run& r) {
  lruns++;
  while (!nfree) lpump();
  int i = 0;
  while (la[i].on) i++;
  Lane& l = la[i];
  l.b.x0 = s.x0;
  l.b.x1 = s.x1;
  l.b.y0 = s.y0;
  l.b.y1 = s.y1;
  for (int Y = s.y0; Y <= s.y1; Y++) memcpy(l.g + Y * W + s.x0, g + Y * W + s.x0, s.x1 - s.x0 + 1);
  l.p = l.pp = l.g + s.p;
  *l.p = 1;
  l.h = s.h;
  l.ph = -1;
  l.t = s.t;
  l.on = 1;
  l.n = r.n + 1;
  for (int k = 0; k < r.n; k++) l.c[k] = r.c[k];
  l.c[r.n] = {s.p % W - O, s.p / W - O};
  nfree--;
}
struct Tally {
  u64 points, rays;
  int maxk;
};
static Tally tl;
static int maxM;
static u64 lanes_;
/* every third square for the fixed set r.c */
static void sweepPoint(Run& r) {
  if (!run(r, false)) { /* no highway even without a further square: endlessly many squares to try, so none is tried */
    printf("OPEN: fixed squares and");
    for (int i = 0; i < r.n; i++) printf(" (%d,%d)", r.c[i].x, r.c[i].y);
    puts(": no highway, further squares not tried");
    open_++;
    return;
  }
  overflow_ = false;
  int x = O, y = O, h = 0;
  long t = 0, tt = -1;
  u64 w = 0;
  r.x0 = r.x1 = r.y0 = r.y1 = O;
  place(r, g);
  int left = r.n;
  static vector<int> touched;
  touched.clear();
  for (int i = 0; i < r.n; i++) {
    int X = O + r.c[i].x, Y = O + r.c[i].y;
    g[Y * W + X] = 1;
    r.x0 = min(r.x0, X);
    r.x1 = max(r.x1, X);
    r.y0 = min(r.y0, Y);
    r.y1 = max(r.y1, Y);
  }
  memset(hs[0], 0, sizeof hs[0]);
  memset(hs[1], 0, sizeof hs[1]);
  static vector<array<int, 2>> cert[22];
  for (auto& c : cert) c.clear();
  int px = 0, py = 0, ph = -1, lane = 0, nopen = 22;
  bool open[22];
  fill(open, open + 22, true);
  r.tc = -1;
  for (;; t++) {
    if (t % 104 == 0) {
      if (r.tc < 0 && t >= 104 && abs(x - px) == 2 && abs(y - py) == 2 && h == ph) {
        int kk;
        if (certify(x, y, h, w, r, kk, r.drift)) {
          if (left && !ANYTIME) die("sweep: a square was never read");
          r.tc = t;
          tt = t + 104L * kk;
          longest = max(longest, t);
        }
      }
      px = x;
      py = y;
      ph = h;
      if (tt >= 0 && t >= tt) {
        if (t > tt && lane != 22) die("sweep: %d lanes", lane);
        lane = 0;
        if (!nopen) break;
        if ((t - tt) / 104 > 500) die("sweep: no repeating strip");
      }
    }
    if (x < 150 || y < 150 || x > W - 150 || y > W - 150 || t > 40000000) {
      die("sweep left the grid");
    }
    int p = y * W + x;
    int c = g[p];
    if (!fr[p]) {
      fr[p] = t + 1;
      touched.push_back(p);
      if (c) {
        left -= !isfx[p];
      } else if (!left || ANYTIME) {
        Wk s = {p, h, t, w, r.x0, r.x1, r.y0, r.y1};
        P dr;
        s.x0 = min(s.x0, x);
        s.x1 = max(s.x1, x);
        s.y0 = min(s.y0, y);
        s.y1 = max(s.y1, y);
        if (tt < 0 || t < tt) {
          enqueue(s, r);
          tl.points++;
          if (df || cf) {
            Fam E;
            E.n = r.n + 1;
            E.d = 0;
            for (int i = 0; i < r.n; i++) E.c[i] = r.c[i];
            E.c[r.n] = {x - O, y - O};
            emit(E);
          }
        } else {
          int l = lane++;
          int k = (t - tt) / 104;
          if (l >= 22) die("lanes");
          if (open[l]) {
            int lo[2], hi[2], slo[2], shi[2];
            if (!leaf<true>(s, dr, lo, hi, slo, shi)) die("tail leaf not resolved");
            tl.points++;
            Fam E;
            E.n = r.n + 1;
            E.d = 0;
            for (int i = 0; i < r.n; i++) E.c[i] = r.c[i];
            E.c[r.n] = {x - O, y - O};
            emit(E);
            longest = max(longest, t + leafT);
            /* cuts between the fixed squares and this one; strip of one period */
            int ax = r.drift.x == r.drift.y ? 0 : 1, sg = r.drift.x > 0 ? 1 : -1, sx = S(ax, {x - O, y - O});
            int L = 1, U = 2 * W;
            auto fix = [&](P q) {
              if (sg > 0) L = max(L, S(ax, q) + 1);
              else U = min(U, S(ax, q));
            };
            fix({0, 0});
            for (P f : FX) fix(f);
            for (int i = 0; i < r.n; i++) fix(r.c[i]);
            if (sg > 0) U = min(U, sx);
            else L = max(L, sx + 1);
            int q = 0, m = 1, za = 0;
            for (; m <= (k < 40 ? 4 : MM) && !q; m++)
              for (int side = 0; side < 2; side++) {
                int a0 = L, a1 = U;
                if (side == 0) a1 = min(a1, slo[ax]);
                else a0 = max(a0, shi[ax] + 1);
                int st = 4 * m;
                static int len[2 * W + 700];
                for (int a = max(a1 - st + 1, a0); a <= a1; a++) len[a] = 0; /* chains of cuts st apart */
                for (int a = a1 - st; a >= a0; a--) {
                  len[a] =
                      hs[ax][a] && hs[ax][a] == hs[ax][a + st] && lh[ax][a] == lh[ax][a + st] ? len[a + st] + 1 : 0;
                  if (len[a] > q) {
                    q = len[a];
                    za = a;
                  }
                }
              }
            m--;
            if (q >
                0) { /* certifies k+m*n for all n>=-q. The lane is closed when these cover every remainder; smaller k were run one by one */
              cert[l].push_back({k, m});
              int M = 1;
              for (auto& c : cert[l]) M = lcm(M, c[1]);
              if (M <= 600) {
                vector<char> cov(M, 0);
                int left = M;
                for (auto& c : cert[l])
                  for (int z = c[0] % c[1]; z < M; z += c[1])
                    if (!cov[z]) {
                      cov[z] = 1;
                      left--;
                    }
                if (!left) {
                  open[l] = false;
                  nopen--;
                  lanes_++;
                  tl.rays += M;
                  tl.maxk = max(tl.maxk, k - q * m);
                  maxM = max(maxM, M);
                  if (df || cf) {
                    E.d = 1;
                    E.mv[0] = 1 << r.n;
                    P e0 = E.c[r.n];
                    for (auto& c : cert[l]) {
                      E.u[0] = {c[1] * r.drift.x, c[1] * r.drift.y};
                      E.c[r.n] = {e0.x + (c[0] - k) * r.drift.x, e0.y + (c[0] - k) * r.drift.y};
                      emit(E);
                    }
                  }
                }
              }
            }
            for (int a = 0; a < 2; a++) memset(lh[a] + lo[a], 0, 8 * (hi[a] - lo[a] + 1));
          }
        }
      }
    }
    h = (h + 1 + 2 * c) & 3;
    g[p] = c ^ 1;
    w = w << 1 | c;
    if (x < r.x0) r.x0 = x;
    if (x > r.x1) r.x1 = x;
    if (y < r.y0) r.y0 = y;
    if (y > r.y1) r.y1 = y;
    int X = x + DX[h], Y = y + DY[h];
    {
      int s0 = max(x + y, X + Y), s1 = max(x - y, X - Y) + W, w0 = min(x - y, X - Y) + W, w1 = min(x + y, X + Y);
      hs[0][s0] = mix(hs[0][s0], w0 * 4 + h + 1);
      hs[1][s1] = mix(hs[1][s1], w1 * 4 + h + 1);
    }
    x = X;
    y = Y;
  }
  steps += t;
  for (int p : touched) {
    fr[p] = 0;
    g[p] = 0;
  }
  for (P f : FX) g[(O + f.y) * W + O + f.x] = 0;
  for (int i = 0; i < r.n; i++) g[(O + r.c[i].y) * W + O + r.c[i].x] = 0;
}
static int JOBS = 1, JOB = 0;
static u64 cnt[4][4];
static int maxP[4][4];
static u64 jobc, taken;
static void discharge(const Fam& F);
static bool FORK;
static int BASE = 16;
static u64 quick, slowc;
/* Third squares of a one-distance family, tried on the run with K = at least BASE strips. done[e]=1: the family with
   the e-th new square is certified for all n >= keep strips. */
static void sweepRay(const Fam& F, const Run& r, const Chain& C, int keep, vector<char>& done) {
  done.assign(r.ord.size(), 0);
  int x = O, y = O, h = 0;
  u64 w = 0;
  Run bx;
  bx.x0 = bx.x1 = bx.y0 = bx.y1 = O;
  place(bx, g);
  int x0 = bx.x0, x1 = bx.x1, y0 = bx.y0, y1 = bx.y1;
  for (int i = 0; i < r.n; i++) {
    int X = O + r.c[i].x, Y = O + r.c[i].y;
    g[Y * W + X] = 1;
    x0 = min(x0, X);
    x1 = max(x1, X);
    y0 = min(y0, Y);
    y1 = max(y1, Y);
  }
  memset(hs[0], 0, sizeof hs[0]);
  memset(hs[1], 0, sizeof hs[1]);
  size_t e = 0;
  vector<int> touched;
  int ax = C.ax, sg = C.sg, st = 4 * C.m;
  for (long t = 0; e < r.ntail; t++) {
    int p = y * W + x, c = g[p];
    if (r.ot[e] == t) {
      touched.push_back(p);
      if (t > r.lastc) {
        P q = r.ord[e];
        int sx = S(ax, q);
        int reg = sx < C.a0 ? -1 : sx >= C.a0 + C.q * st ? 1 : 0;
        if (reg) {
          bool mv = reg == sg; /* does it move with the far squares? */
          Wk s = {p, h, t, w, min(x0, x), max(x1, x), min(y0, y), max(y1, y)};
          P dr;
          int lo[2], hi[2], slo[2], shi[2];
          if (!leaf<true>(s, dr, lo, hi, slo, shi)) die("ray leaf not resolved");
          int L = C.a0, U = C.a0 + C.q * st, best = 0, za = 0;
          for (int side = 0; side < 2; side++) {
            int a0 = L, a1 = U;
            if (side == 0) a1 = min(a1, slo[ax]);
            else a0 = max(a0, shi[ax] + 1);
            for (int b = 0; b < st; b++) {
              int n = 0;
              for (int a = a1 - st - b; a >= a0; a -= st) {
                if (hs[ax][a] && hs[ax][a] == hs[ax][a + st] && lh[ax][a] == lh[ax][a + st]) {
                  if (++n > best) best = n, za = a;
                } else n = 0;
              }
            }
          }
          if (best > 0 && C.q - best <= keep) {
            done[e] = 1;
            quick++;
            if (df || cf) {
              Fam E;
              E.n = F.n + 1;
              E.d = 1;
              E.u[0] = {C.m * F.u[0].x, C.m * F.u[0].y};
              E.mv[0] = F.mv[0] | (mv ? 1 << F.n : 0);
              int bk = C.q - keep;
              for (int j = 0; j < F.n; j++) E.c[j] = r.c[j];
              E.c[F.n] = q;
              for (int j = 0; j <= F.n; j++)
                if (E.mv[0] >> j & 1) {
                  E.c[j].x -= bk * E.u[0].x;
                  E.c[j].y -= bk * E.u[0].y;
                }
              emit(E);
            }
          } else slowc++;
          for (int a = 0; a < 2; a++) memset(lh[a] + lo[a], 0, 8 * (hi[a] - lo[a] + 1));
        }
      }
      e++;
    }
    h = (h + 1 + 2 * c) & 3;
    g[p] = c ^ 1;
    w = w << 1 | c;
    x0 = min(x0, x);
    x1 = max(x1, x);
    y0 = min(y0, y);
    y1 = max(y1, y);
    int X = x + DX[h], Y = y + DY[h];
    {
      int s0 = max(x + y, X + Y), s1 = max(x - y, X - Y) + W, w0 = min(x - y, X - Y) + W, w1 = min(x + y, X + Y);
      hs[0][s0] = mix(hs[0][s0], w0 * 4 + h + 1);
      hs[1][s1] = mix(hs[1][s1], w1 * 4 + h + 1);
    }
    x = X;
    y = Y;
    steps++;
  }
  for (int p : touched) g[p] = 0;
  for (P f : FX) g[(O + f.y) * W + O + f.x] = 0;
}
#ifdef TEST_FAR
#include "test_far.h"
#endif
static void child(const Fam& F) {
  if (F.n == NMAX - 1) {
    u64 z = jobc++;
    z = (z ^ z >> 13) * 0x9E3779B97F4A7C15ull;
    z ^= z >> 31;
    if (z % JOBS != (u64)JOB) return;
#ifdef TEST_FAR
    testFar(F);
    return;
#endif
    taken++;
  }
  discharge(F);
}
/* children of a certified family: base squares b (0 strips), strip lengths, and the run r */
static void children(const Fam& F, const Run& r, const Chain* C, const int* keep) {
  if (F.n >= NMAX) return;
  Fam G;
  G.n = F.n + 1;
  vector<char> done(r.ord.size(), 0);
  if (FORK && F.n == NMAX - 1 && F.d == 1) sweepRay(F, r, C[0], keep[0], done);
  auto shift = [&](P p, int i, int k) { return P{p.x + k * C[i].m * F.u[i].x, p.y + k * C[i].m * F.u[i].y}; };
  for (size_t e = 0; e < r.ord.size(); e++) {
    bool tail = e >= r.ntail;
    if (r.ot[e] <= r.lastc || done[e]) continue;
    P x = r.ord[e];
    int where[3];
    bool skip = false;
    for (int i = 0; i < F.d; i++) {
      int st = C[i].m * abs(F.u[i].x) * 2, s = S(C[i].ax, x), k = s < C[i].a0 ? -1 : (s - C[i].a0) / st;
      if (k > C[i].q) k = C[i].q; /* -1 below, 0..q-1 strip, q above */
      if (tail) {
        k = r.tslo[C[i].ax] >= C[i].a0 + C[i].q * st ? C[i].q : -1;
      }
      if (k == -1) where[i] = C[i].sg > 0 ? 0 : 2;
      else if (k == C[i].q) where[i] = C[i].sg > 0 ? 2 : 0;
      else {
        where[i] = 1;
        if (k != (C[i].sg > 0 ? 0 : C[i].q - 1)) skip = true;
      }
    }
    if (skip) continue;
    /* strips removed: q-keep ; squares beyond the strips move back */
    G.d = 0;
    P y = x;
    for (int j = 0; j < F.n; j++) G.c[j] = r.c[j];
    for (int i = 0; i < F.d; i++) {
      int back = C[i].q - keep[i];
      P mu = {C[i].m * F.u[i].x, C[i].m * F.u[i].y};
      if (where[i] == 2) y = shift(y, i, -back);
      int extra = 0;
      if (where[i] == 1 && keep[i] == 0) extra = 1;
      for (int j = 0; j < F.n; j++)
        if (F.mv[i] >> j & 1) G.c[j] = shift(G.c[j], i, -back + extra);
      if (where[i] == 1) { /* keep[i]+extra strips, x in the first: n' before, n'' after */
        if (keep[i] > 1) { /* over-cover: start from one strip */
          for (int j = 0; j < F.n; j++)
            if (F.mv[i] >> j & 1) G.c[j] = shift(G.c[j], i, 1 - keep[i]);
        }
        if (G.d >= 3) die("too many parameters");
        G.u[G.d] = mu;
        G.mv[G.d++] = F.mv[i] | 1 << F.n;
      }
      if (G.d >= 3) die("too many parameters");
      G.u[G.d] = mu;
      G.mv[G.d++] = F.mv[i] | (where[i] == 2 ? 1 << F.n : 0);
    }
    if (tail) {
      if (G.d >= 3) die("too many parameters");
      G.u[G.d] = r.drift;
      G.mv[G.d++] = 1 << F.n;
    }
    G.c[F.n] = y;
    child(G);
  }
}
static void show(const Fam& F) {
  printf("family n=%d d=%d:", F.n, F.d);
  for (int j = 0; j < F.n; j++) printf(" (%d,%d)", F.c[j].x, F.c[j].y);
  for (int i = 0; i < F.d; i++) printf(" + n*(%d,%d)[%d]", F.u[i].x, F.u[i].y, F.mv[i]);
  puts("");
}
static void discharge(const Fam& F) {
  Run r;
  r.n = F.n;
  if (F.d == 0) {
    for (int j = 0; j < F.n; j++) r.c[j] = F.c[j];
    if (FORK && F.n == NMAX - 1) {
      sweepPoint(r);
      cnt[F.n][0]++;
      return;
    }
    if (!run(r, F.n < NMAX)) {
      show(F);
      die("point not resolved");
    }
    if (LEFT) {
      show(F);
      die("never read");
    }
    longest = max(longest, r.tc);
    cnt[F.n][0]++;
    if (F.n == NMAX) emit(F);
    int k[1] = {0};
    if (F.n == 0) fprintf(stderr, "level-1 children before the lanes: %zu\n", r.ntail);
    children(F, r, nullptr, k);
    return;
  }
  int base[3], M[3] = {1, 1, 1};
  for (int i = 0; i < F.d; i++) base[i] = 10;
  bool wide = FORK && F.n == NMAX - 1 && F.d == 1;
  if (wide) base[0] = BASE + 8;
  struct Res {
    Run r;
    Chain C[3];
    int L[3];
  };
  vector<Res> all;
  for (int tries = 0;; tries++) {
    if (tries > 40) {
      show(F);
      printf("base %d %d %d\n", base[0], base[1], base[2]);
      die("no repeating strip found");
    }
    all.clear();
    int tot = 1;
    for (int i = 0; i < F.d; i++) tot *= M[i];
    bool again = false;
    for (int z = 0; z < tot && !again; z++) {
      Res R;
      int q = z, n[3];
      for (int i = 0; i < F.d; i++) {
        n[i] = base[i] + q % M[i];
        q /= M[i];
      }
      R.r.n = F.n;
      for (int j = 0; j < F.n; j++) R.r.c[j] = at(F, j, n);
      PATH_ = true;
      bool rr = run(R.r, true);
      PATH_ = false;
      if (!rr) {
        show(F);
        die("run left the grid, base %d", base[0]);
      }
      if (LEFT) {
        show(F);
        die("never read, n=%d %d", n[0], n[1]);
      }
      for (int i = 0; i < F.d; i++) {
        if (!chain(F, R.r, i, M[i], R.C[i])) {
          base[i] += max(6, base[i] / 2);
          again = true;
          continue;
        }
        if (R.C[i].m != M[i]) {
          if (R.C[i].m % M[i]) die("m");
          M[i] = R.C[i].m;
          again = true;
          continue;
        }
      }
      if (!again && !compatible(F, R.C)) {
        for (int i = 0; i < F.d; i++) base[i] += 6;
        again = true;
      }
      if (!again) {
        for (int i = 0; i < F.d; i++) R.L[i] = n[i] - R.C[i].q * M[i];
        all.push_back(move(R));
      }
    }
    if (!again) break;
  }
  int Pm[3];
  for (int i = 0; i < F.d; i++) {
    Pm[i] = 0;
    for (auto& R : all) Pm[i] = max(Pm[i], R.L[i]);
    if (wide) Pm[i] = max(Pm[i], BASE);
    maxP[F.n][F.d] = max(maxP[F.n][F.d], Pm[i]);
    maxM = max(maxM, M[i]);
  }
  for (auto& R : all) {
    cnt[F.n][F.d]++;
    int keep[3];
    for (int i = 0; i < F.d; i++) keep[i] = max(0, (Pm[i] - R.L[i] + M[i] - 1) / M[i]);
    if ((df || cf) && F.n == NMAX) {
      Fam E = F;
      for (int j = 0; j < F.n; j++) E.c[j] = R.r.c[j];
      for (int i = 0; i < F.d; i++) {
        E.u[i] = {M[i] * F.u[i].x, M[i] * F.u[i].y};
        for (int j = 0; j < F.n; j++)
          if (F.mv[i] >> j & 1) {
            int b = R.C[i].q - keep[i];
            E.c[j].x -= b * E.u[i].x;
            E.c[j].y -= b * E.u[i].y;
          }
      }
      emit(E);
    }
    children(F, R.r, R.C, keep);
  }
  /* faces: n_i = v < Pm[i], n_j >= Pm[j] for j<i */
  for (int i = 0; i < F.d; i++)
    for (int v = 0; v < Pm[i]; v++) {
      int s[3] = {0, 0, 0};
      for (int j = 0; j < i; j++) s[j] = Pm[j];
      s[i] = v;
      Fam G;
      G.n = F.n;
      G.d = 0;
      for (int j = 0; j < F.n; j++) G.c[j] = at(F, j, s);
      for (int k = 0; k < F.d; k++)
        if (k != i) {
          G.u[G.d] = F.u[k];
          G.mv[G.d++] = F.mv[k];
        }
      discharge(G);
    }
}
int main(int a, char** v) {
  if (a < 5) die("usage: two_more core.txt 1|2|3 JOBS JOB");
  FILE* f = fopen(v[1], "r");
  if (!f) die("no file %s", v[1]);
  P p;
  while (fscanf(f, "%d %d", &p.x, &p.y) == 2) {
    u8& q = isfx[(O + p.y) * W + O + p.x];
    if (q) die("square (%d,%d) twice", p.x, p.y);
    q = 1;
    FX.push_back(p);
  }
  fclose(f);
  NMAX = atoi(v[2]);
  JOBS = atoi(v[3]);
  JOB = atoi(v[4]);
  FORK = true;
  if (getenv("RM")) { /* test: write every settled set within radius RM to the file OUT */
    RM = atoi(getenv("RM"));
    df = fopen(getenv("OUT"), "wb");
  }
  if (getenv("COVER")) cf = fopen(getenv("COVER"), "wb");
#ifdef TEST_FAR
  cf = stdout; /* so that all settled families are listed; emit() keeps them in memory */
#endif
  reference();
  for (int i = 0; i < LN; i++) {
    la[i].g = (u8*)aligned_alloc(4096, W * W + 4096 * (i + 1));
    memset(la[i].g, 0, W * W);
    la[i].p = la[i].pp = la[i].g + O * W + O;
  }
  if (getenv("BOX")) {
    int B = atoi(getenv("BOX"));
    long T = atol(getenv("BEFORE"));
    vector<int> first;
    vector<u8> b(isfx, isfx + W * W), in(W * W, 0);
    for (int y = -B; y <= B; y++)
      for (int x = -B; x <= B; x++) in[(O + y) * W + O + x] = 1;
    int q = O * W + O, h = 0;
    for (long t = 0; t < T; t++) {
      in[q] = 1;
      h = (h + 1 + 2 * b[q]) & 3;
      b[q] ^= 1;
      q += ST[h];
    }
    ANYTIME = true;
    for (int i = 0; i < W * W; i++)
      if (in[i] && !isfx[i] && jobc++ % JOBS == (u64)JOB) {
        taken++;
        Run r;
        r.n = 1;
        r.c[0] = {i % W - O, i / W - O};
        sweepPoint(r);
        cnt[1][0]++;
      }
  } else {
    Fam F;
    F.n = F.d = 0;
    discharge(F);
  }
  ldrain();
#ifdef TEST_FAR
  printf("families of pairs %lu, pairs %lu, sets %lu, of these with a square beyond 200: %lu; missing %lu; families dropped %lu\n", farUnits, farPairs,
         farSets, farBeyond, farMissing, farDropped);
  return 0;
#endif
  if (df) fclose(df);
  if (cf) fclose(cf);
  printf(NMAX == 3 ? "fixed squares %zu; first two squares %lu, of which this job %lu\n" : "fixed squares %zu; first squares %lu, of which this job %lu\n", FX.size(), jobc, taken);
  for (int n = 0; n <= NMAX; n++)
    printf("extra squares %d: single %lu, one distance %lu, two distances %lu; largest start %d %d\n", n, cnt[n][0], cnt[n][1],
           cnt[n][2], maxP[n][1], maxP[n][2]);
  printf("last square: single %lu, lanes closed %lu, families %lu, largest start %d; one-distance %lu\n", tl.points, lanes_,
         tl.rays, tl.maxk, quick);
  printf("largest period %d; latest certificate %ld; moves %.3g\n", maxM, longest, (double)(steps + lsteps));
  printf("open %lu\n", open_);
}
