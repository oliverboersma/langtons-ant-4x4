// Three black squares at any distance always lead Langton's ant to the period-104 highway, and for every R the longest delay
// with all black squares within R is Qunxing's J(R): the computation. J(R) is at most 730 R + 631910.
// Method, checks and limits: see README.md in this folder. Written with Claude (Anthropic). MIT licence.
//
//   g++ -O3 -march=native -std=c++17 -w -o three_far three_far.cpp
//   ./three_far 3 JOBS JOB 1 16      one of JOBS jobs. Exit code 0 and a last line "largest period ..." mean: all proved.
//   ./three_far 2 1 0 1 16           at most two squares, everything in one job
//   LOWER=22 ./three_far ...         control: step number 22 of J lowered by one move (0 to 39; 40: the tail)
//   SETS=file ./three_far 3          only prints the exact start of the highway for each line "x y x y x y" of the file
//
// Anything the program can't settle stops it with a message and exit code 3. Nothing is skipped silently.
//
// x east, y north; heading 0 N, 1 E, 2 S, 3 W; the ant starts at (0,0) heading north; white: right, black: left.
//
// Reading guide:
//   reference, certify  the highway certificate: the last 64 colours name a phase; then every square the highway will
//                       still read for the first time is compared, until it is clear of everything visited
//   run                 one start, with order of first readings and, for every diagonal cut, a hash of all crossings
//   Fam                 a family of sets: squares c[j] plus multiples n_i >= 0 of steps u_i for the squares in mv[i]
//   chain               looks for a strip whose two edges are crossed in exactly the same way
//   compatible          for two or more distances: the strips must not interfere
//   sweepPoint          all third squares for one fixed pair
//   sweepRay            third squares for a one-distance family of pairs, where the family's strips settle them at once
//   children            the squares that can be read first after all squares of a family have been read
//   discharge           proves a family, and hands the finitely many small distances on as smaller families
//   boundSet, boundFam  the delay: of one set, and of all members of a family at once
//   emit                test mode: lists every covered set within radius RM (environment RM, L1, OUT)
//   test_delay.h, test_far.h   two more tests, compiled in with -DTEST_DELAY or -DTEST_FAR; not part of the proof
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
static u64 hs[2][2 * W + 8]; static vector<int> xing[2][2 * W + 8];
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
        xing[a][i].clear(); tmn[a][i] = 1 << 30;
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
        if (c) {
          r.lastc = t;
          left--;
        }
        r.ord.push_back({x - O, y - O});
        r.ot.push_back(t);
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
      hs[0][s0] ^= hs[0][s0] >> 32; xing[0][s0].push_back(w0 * 4 + h + 1);
      hs[1][s1] = (hs[1][s1] ^ (u64)(w1 * 4 + h + 1)) * 0xD6E8FEB86659FD93ull;
      hs[1][s1] ^= hs[1][s1] >> 32; xing[1][s1].push_back(w1 * 4 + h + 1);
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
          len[a] = (a + st <= u && hs[ax][a] == hs[ax][a + st] && hs[ax][a] && xing[ax][a] == xing[ax][a + st]) ? len[a + st] + 1 : 0;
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
#ifdef TEST_FAR
static int RM = 1, L1 = -1;
static vector<Fam> covered; /* everything settled since the last pair or family of pairs was started */
#else
static int RM = 0, L1 = -1;
#endif
static FILE* df;
static int l1c;
static void emit(const Fam& F) {
#ifdef TEST_FAR
  covered.push_back(F);
  return;
#endif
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
static size_t lgn;  // moves of the last leaf, up to where the highway is clear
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
      lgn = n;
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
/* ---- the delay: the highway starts after at most J(R) moves, R = largest coordinate of a black square ----
   "Start" means the first move from which the turns repeat every 104 moves for ever.
   J is Qunxing's staircase: J(R) is the entry of the last step not beyond R, and 504386 + 33580 floor((R - 399) / 46) from
   R = 1089 on. Every settled case is compared with it. Cases that reach a step at its own R are noted: together they show that
   J(R) is the longest delay for every R, not only a bound. */
enum { NS = 40, TAIL = 1089, PER = 46, RISE = 33580 };
static const int SR[NS] = {0,   1,   2,   3,   4,   5,   6,    7,    8,    9,    10,   12,   16,   17,
                           20,  29,  34,  35,  39,  40,  85,   117,  178,  366,  374,  426,  474,  476,
                           1043, 1068, 1070, 1072, 1074, 1076, 1078, 1080, 1082, 1084, 1086, 1088};
static long SE[NS] = {9978,   41982,  49695,  85742,  117521, 161285, 173538, 185768, 191561, 219366,
                      237885, 271003, 284829, 313588, 357650, 370138, 388532, 394580, 408838, 452471,
                      513453, 522474, 761850, 766069, 852059, 866067, 903435, 970254, 974506, 975178,
                      976010, 976842, 977674, 978506, 979338, 980170, 981002, 981834, 982666, 983498};
static long TC = 504386;
static long Jt[TAIL];
static void makeJ() {
  for (int k = 0; k < NS; k++)
    for (int r = SR[k]; r < TAIL; r++) Jt[r] = SE[k];
}
static long J(long R) { return R < TAIL ? Jt[R] : TC + RISE * ((R - 399) / PER); }
/* min over x >= x0 of q * J(x) - p * (x - x0), for 0 <= p / q <= 730: the ends of the steps are enough, and one in the tail */
static long lowest(long p, long q, long x0) {
  long m = q * J(x0);
  for (int k = 0; k < NS; k++)
    if (SR[k] > x0) m = min(m, q * J(SR[k] - 1) - p * (SR[k] - 1 - x0));
  if (x0 < TAIL) m = min(m, q * J(TAIL - 1) - p * (TAIL - 1 - x0));
  long e = x0 < TAIL ? TAIL + PER - 1 : x0 + PER - 1 - (x0 - TAIL) % PER;
  return min(m, q * J(e) - p * (e - x0));
}
static u64 bsets, bfams, bexact, bsplit;
static bool hit[NS];                  // step k is reached by a set with R = SR[k]
static bool sharp;                    // the family now checked starts exactly at T + sum n_i dT_i
static vector<array<int, 2>> tails;   // k, m: the steps k, k + m, k + 2m, ... of the tail are reached
static vector<int> mp;                 // path of the run in sweepPoint or sweepRay
static int rad(const P* c, int n) {
  int R = 0;
  for (int i = 0; i < n; i++) R = max(R, max(abs(c[i].x), abs(c[i].y)));
  return R;
}
/* exact start, by a separate simple run on its own board */
static long exactStart(const P* c, int n) {
  static vector<u8> b(W * W, 0), turn;
  static vector<int> at_;
  turn.clear();
  at_.clear();
  bexact++;
  Run r;
  r.x0 = r.x1 = r.y0 = r.y1 = O;
  for (int i = 0; i < n; i++) {
    int X = O + c[i].x, Y = O + c[i].y;
    b[Y * W + X] = 1;
    r.x0 = min(r.x0, X), r.x1 = max(r.x1, X), r.y0 = min(r.y0, Y), r.y1 = max(r.y1, Y);
  }
  int x = O, y = O, h = 0, px = 0, py = 0, ph = -1, kk;
  P dr;
  u64 w = 0;
  long t = 0, end = -1;
  for (;; t++) {
    if (t == end) break;
    if (end < 0 && t % 104 == 0) {
      if (t >= 104 && abs(x - px) == 2 && abs(y - py) == 2 && h == ph && certify(x, y, h, w, r, kk, dr, b.data()))
        end = t + 208;
      px = x, py = y, ph = h;
    }
    if (x < 150 || y < 150 || x > W - 150 || y > W - 150 || t > 40000000) die("exactStart: not resolved");
    u8& q = b[y * W + x];
    int k = q;
    at_.push_back(y * W + x);
    turn.push_back(k);
    h = (h + 1 + 2 * k) & 3;
    q = k ^ 1;
    w = w << 1 | k;
    r.x0 = min(r.x0, x), r.x1 = max(r.x1, x), r.y0 = min(r.y0, y), r.y1 = max(r.y1, y);
    x += DX[h];
    y += DY[h];
  }
  for (int p : at_) b[p] = 0;
  for (int i = 0; i < n; i++) b[(O + c[i].y) * W + O + c[i].x] = 0;
  long T = end - 104;
  while (T > 0 && turn[T - 1] == turn[T - 1 + 104]) T--;
  if (T > end - 208) die("exactStart: the certified highway doesn't repeat");
  return T;
}
/* one set, on the highway after at most T moves */
static void boundSet(const P* c, int n, long T) {
  bsets++;
  int R = rad(c, n);
  long lim = J(R);
  if (T < lim) return;
  long e = exactStart(c, n);
  if (e > lim) {
    for (int i = 0; i < n; i++) printf(" (%d,%d)", c[i].x, c[i].y);
    die(" DELAY BOUND FAILS: start %ld, limit %ld at R = %d", e, lim, R);
  }
  if (e < lim) return;
  for (int k = 0; k < NS; k++)
    if (SR[k] == R) hit[k] = true;
  if (R >= TAIL && (R - 399) % PER == 0) tails.push_back({(R - 399) / PER, 0});
}
/* moves in the strip z0 <= S < z0 + st, and the last time there, on the path a[0..na) followed by b[0..nb) */
static long inStrip(const int* a, size_t na, const int* b, size_t nb, int ax, int z0, int st, long& last) {
  auto z = [&](int p) { return (unsigned)((ax == 0 ? p % W + p / W : p % W - p / W + W) - z0); };
  long n = 0;
  for (size_t i = 0; i < na; i++) n += z(a[i]) < (unsigned)st;
  for (size_t i = 0; i < nb; i++) n += z(b[i]) < (unsigned)st;
  long i = (long)nb - 1;
  while (i >= 0 && z(b[i]) >= (unsigned)st) i--;
  if (i >= 0) last = max(last, (long)na + i);
  else {
    i = (long)na - 1;
    while (i >= 0 && z(a[i]) >= (unsigned)st) i--;
    last = max(last, i);
  }
  return n;
}
/* Family F, on the highway after at most T + sum n_i dT_i moves. Is that at most J(R) for all n_i >= 0?
   Let y / D be a coordinate or an average of two or three of them. Then R >= y / D. If y grows in every direction, let p / q be
   the smallest slope with p / q * (growth of y / D) >= dT_i for all i. J stays above a line of this slope that touches it from
   below, and it is enough to compare with that line. */
static bool under(const Fam& F, long T, const long* dT, const long* y, long D) {
  long p = 0, q = 1;
  for (int i = 0; i < F.d; i++) {
    if (dT[i] < 0) return false; if (y[i + 1] < 0 || D * dT[i] > 730 * y[i + 1]) return false;
    if (dT[i] && (__int128)D * dT[i] * q > (__int128)p * y[i + 1]) p = D * dT[i], q = y[i + 1];
  }
  long g = std::gcd(p, q), x0 = y[0] <= 0 ? 0 : (y[0] + D - 1) / D;
  p /= g, q /= g;
  return (__int128)D * lowest(p, q, x0) + (__int128)p * (y[0] - x0 * D) > (__int128)D * q * T; /* ties are looked at one by one */
}
/* The same with one coordinate y >= 1089, exactly: J(x + 46) = J(x) + 33580 there, so finitely many n_i are enough. */
static bool periodic(const Fam& F, long T, const long* dT, const long* y) {
  if (y[0] < TAIL) return false;
  int per[3] = {1, 1, 1};
  for (int i = 0; i < F.d; i++) {
    if (y[i + 1] < 0 || dT[i] > 730 * y[i + 1]) return false;
    if (y[i + 1]) per[i] = PER / std::gcd((long)PER, y[i + 1]);
  }
  long d0 = dT[0], d1 = F.d > 1 ? dT[1] : 0, d2 = F.d > 2 ? dT[2] : 0, y1 = F.d > 1 ? y[2] : 0, y2 = F.d > 2 ? y[3] : 0;
  for (int a = 0; a < per[0]; a++)
    for (int b = 0; b < per[1]; b++)
      for (int c = 0; c < per[2]; c++)
        if (T + a * d0 + b * d1 + c * d2 > J(y[0] + a * y[1] + b * y1 + c * y2)) return false;
  if (sharp && F.d == 1 && T == J(y[0]) && (y[0] - 399) % PER == 0 && y[1] % PER == 0 && d0 == y[1] / PER * RISE &&
      rad(F.c, F.n) == y[0] && max(abs(F.u[0].x), abs(F.u[0].y)) <= y[1])
    tails.push_back({int(y[0] - 399) / PER, int(y[1]) / PER}); /* no coordinate is larger or grows faster: R is y for all n */
  return true;
}
static bool affine(const Fam& F, long T, const long* dT) {
  long v[12][4], y[4];
  int k = 0;
  for (int j = 0; j < F.n; j++)
    for (int e = 0; e < 4; e++, k++) {
      int sg = e & 1 ? -1 : 1;
      v[k][0] = sg * (e < 2 ? F.c[j].x : F.c[j].y);
      for (int i = 0; i < F.d; i++) v[k][i + 1] = F.mv[i] >> j & 1 ? sg * (e < 2 ? F.u[i].x : F.u[i].y) : 0;
    }
  for (int a = 0; a < k; a++)
    if (under(F, T, dT, v[a], 1) || periodic(F, T, dT, v[a])) return true;
  if (F.d < 2) return false; /* averages only help with several distances */
  for (int a = 0; a < k; a++)
    for (int b = a + 1; b < k; b++)
      for (int z = 1; z <= 31; z++) {
        for (int i = 0; i <= F.d; i++) y[i] = z * v[a][i] + (32 - z) * v[b][i];
        if (under(F, T, dT, y, 32)) return true;
      }
  if (F.d < 3) return false;
  /* three squares that each move on their own need an average of three coordinates, weights in eighths */
  for (int a = 0; a < k; a++)
    for (int b = a + 1; b < k; b++)
      for (int c = b + 1; c < k; c++)
        for (int p = 1; p <= 6; p++)
          for (int q = 1; p + q <= 7; q++) {
            for (int i = 0; i <= 3; i++) y[i] = p * v[a][i] + q * v[b][i] + (8 - p - q) * v[c][i];
            if (under(F, T, dT, y, 8)) return true;
          }
  return false;
}
static bool splitBound(const Fam& F, long T, const long* dT, int depth) {
  if (F.d == 0) {
    boundSet(F.c, F.n, T);
    return true;
  }
  if (affine(F, T, dT)) return true;
  if (depth > 1500) return false;
  bsplit++;
  int i = depth % F.d;
  Fam G = F, E = F;
  long dG[3];
  G.d = 0;
  for (int k = 0; k < F.d; k++)
    if (k != i) {
      dG[G.d] = dT[k];
      G.u[G.d] = F.u[k];
      G.mv[G.d++] = F.mv[k];
    }
  if (!splitBound(G, T, dG, depth + 1)) return false;
  for (int j = 0; j < F.n; j++)
    if (F.mv[i] >> j & 1) E.c[j].x += F.u[i].x, E.c[j].y += F.u[i].y;
  return splitBound(E, T + dT[i], dT, depth + 1);
}
static void showB(const Fam& F, long T, const long* dT) {
  for (int j = 0; j < F.n; j++) printf(" (%d,%d)", F.c[j].x, F.c[j].y);
  for (int i = 0; i < F.d; i++) printf(" + n*(%d,%d)[%d]: %ld moves", F.u[i].x, F.u[i].y, F.mv[i], dT[i]);
  printf(" start at most %ld;", T);
}
#ifdef TEST_DELAY
#include "test_delay.h"
#endif
/* F: the family from its smallest member on. run: the member that was run, certified after tc moves, last in a strip at
   time last. back: moves of the strips that were taken out to get to the smallest member. */
static void boundFam(const Fam& F, const P* run, long tc, long last, long back, const long* dT) {
  bfams++;
  long T = max(tc, last + 1) - back;
#ifdef TEST_DELAY
  testDelay(F, run, T, last, back, dT);
#endif
  sharp = false;
  if (affine(F, T, dT)) return;
  T = exactStart(run, F.n);
  sharp = T > last + 1;
  T = max(T, last + 1) - back;
  if (affine(F, T, dT) || splitBound(F, T, dT, 0)) return;
  showB(F, T, dT);
  die(" delay bound not settled for this family");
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
  if (x < 250 || y < 250 || x > W - 250 || y > W - 250 || l.t > 40000000) die("placement not resolved");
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
      boundSet(l.c, l.n, l.t);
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
/* every third square for the fixed set r.c */
static void sweepPoint(Run& r) {
  overflow_ = false;
  int x = O, y = O, h = 0;
  long t = 0, tt = -1;
  u64 w = 0;
  r.x0 = r.x1 = r.y0 = r.y1 = O;
  int left = r.n;
  static vector<int> touched;
  touched.clear();
  mp.clear();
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
          if (left) die("sweep: a square was never read");
          r.tc = t;
          tt = t + 104L * kk;
          boundSet(r.c, r.n, t);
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
    show_:
      die("sweep left the grid");
    }
    int p = y * W + x;
    int c = g[p];
    if (!fr[p]) {
      fr[p] = t + 1;
      touched.push_back(p);
      if (c) {
        left--;
      } else if (!left) {
        Wk s = {p, h, t, w, r.x0, r.x1, r.y0, r.y1};
        P dr;
        s.x0 = min(s.x0, x);
        s.x1 = max(s.x1, x);
        s.y0 = min(s.y0, y);
        s.y1 = max(s.y1, y);
        if (tt < 0 || t < tt) {
          enqueue(s, r);
          tl.points++;
          if (RM) {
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
            boundSet(E.c, E.n, t + leafT);
            /* cuts between the fixed squares and this one; strip of one period */
            int ax = r.drift.x == r.drift.y ? 0 : 1, sg = r.drift.x > 0 ? 1 : -1, sx = S(ax, {x - O, y - O});
            int L = 1, U = 2 * W;
            auto fix = [&](P q) {
              if (sg > 0) L = max(L, S(ax, q) + 1);
              else U = min(U, S(ax, q));
            };
            fix({0, 0});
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
              { /* the delay, for k + m*n, n >= 0: put in copies of the strip at za */
                long last = -1, last2 = -1, dT[1];
                dT[0] = inStrip(mp.data(), mp.size(), lg.data(), lgn, ax, za, 4 * m, last);
                if (q > 1 && dT[0] != inStrip(mp.data(), mp.size(), lg.data(), lgn, ax, za + 4 * m, 4 * m, last2))
                  die("equal strips with different numbers of moves");
                Fam B = E;
                B.d = 1;
                B.mv[0] = 1 << r.n;
                B.u[0] = {m * r.drift.x, m * r.drift.y};
                boundFam(B, E.c, t + leafT, last, 0, dT);
              }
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
                  tl.rays += M;
                  tl.maxk = max(tl.maxk, k - q * m);
                  maxM = max(maxM, M);
                  if (RM) {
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
    mp.push_back(p);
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
}
static int JOBS = 1, JOB = 0;
static u64 cnt[4][4], cells2;
static int maxP[4][4];
static u64 leafpts, leafrays;
static u64 jobc, taken;
static u64 cyc[4], mv[4];
static u64 rd_() { return __builtin_ia32_rdtsc(); }
static bool COUNT3;
static void discharge(const Fam& F);
static bool FORK;
static int BASE = 16;
static int cntdummy;
static u64 quick, slowc;
/* Third squares of a one-distance family, tried on the run with K = at least BASE strips. done[e]=1: the family with
   the e-th new square is certified for all n >= keep strips. */
static void sweepRay(const Fam& F, const Run& r, const Chain& C, int keep, vector<char>& done) {
  done.assign(r.ord.size(), 0);
  mp.clear();
  int x = O, y = O, h = 0;
  u64 w = 0;
  int x0 = O, x1 = O, y0 = O, y1 = O;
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
            { /* the delay, from keep strips on */
              Fam B;
              B.n = F.n + 1;
              B.d = 1;
              B.u[0] = {C.m * F.u[0].x, C.m * F.u[0].y};
              B.mv[0] = F.mv[0] | (mv ? 1 << F.n : 0);
              int bk = C.q - keep;
              P c0[3];
              for (int j = 0; j < F.n; j++) c0[j] = r.c[j];
              c0[F.n] = q;
              for (int j = 0; j <= F.n; j++)
                B.c[j] = B.mv[0] >> j & 1 ? P{c0[j].x - bk * B.u[0].x, c0[j].y - bk * B.u[0].y} : c0[j];
              long last = -1, dT[1];
              long all = inStrip(mp.data(), mp.size(), lg.data(), lgn, ax, za, best * st, last), l2 = -1;
              dT[0] = inStrip(mp.data(), mp.size(), lg.data(), lgn, ax, za, st, l2);
              if (dT[0] * best != all) die("equal strips with different numbers of moves");
              boundFam(B, c0, t + leafT, last, bk * dT[0], dT);
            }
            if (RM) {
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
    mp.push_back(p);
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
}
#ifdef TEST_FAR
#include "test_far.h"
#endif
static void child(const Fam& F) {
  if (F.n == 1 && L1 >= 0 && l1c++ != L1) return;
  if (F.n == 2) {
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
  if (COUNT3 && F.n == 3) {
    cnt[3][F.d]++;
    return;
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
  u64 c0 = rd_(), s0 = steps;
  struct E {
    const Fam& F;
    u64 c0, s0;
    ~E() {
      if (F.n == 3) {
        int k = F.d > 2 ? 2 : F.d;
        cyc[k] += rd_() - c0;
        mv[k] += steps - s0;
      }
    }
  } e_{F, c0, s0};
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
    boundSet(r.c, r.n, r.tc);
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
    long dT[3], last; /* moves in one strip; last time in any strip */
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
        R.last = -1;
        for (int i = 0; i < F.d; i++) {
          int st = M[i] * abs(F.u[i].x) * 2;
          long l2 = -1, all = inStrip(path_.data(), path_.size(), nullptr, 0, R.C[i].ax, R.C[i].a0, R.C[i].q * st, R.last);
          R.dT[i] = inStrip(path_.data(), path_.size(), nullptr, 0, R.C[i].ax, R.C[i].a0, st, l2);
          if (R.dT[i] * R.C[i].q != all) die("equal strips with different numbers of moves");
          for (int k = 0; k < i; k++)
            if (R.C[k].ax != R.C[i].ax) { /* no move may lie in strips of both: then the numbers of moves just add up */
              int sk = M[k] * abs(F.u[k].x) * 2;
              for (int p : path_) {
                P c = {p % W - O, p / W - O};
                int zi = S(R.C[i].ax, c) - R.C[i].a0, zk = S(R.C[k].ax, c) - R.C[k].a0;
                if (zi >= 0 && zi < R.C[i].q * st && zk >= 0 && zk < R.C[k].q * sk) {
                  show(F);
                  die("strips overlap");
                }
              }
            }
        }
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
  Fam B = F;
  for (auto& R : all) {
    cnt[F.n][F.d]++;
    int keep[3];
    for (int i = 0; i < F.d; i++) keep[i] = max(0, (Pm[i] - R.L[i] + M[i] - 1) / M[i]);
    {
      Fam B = F;
      long back = 0;
      for (int j = 0; j < F.n; j++) B.c[j] = R.r.c[j];
      for (int i = 0; i < F.d; i++) {
        int b = R.C[i].q - keep[i];
        back += b * R.dT[i];
        B.u[i] = {M[i] * F.u[i].x, M[i] * F.u[i].y};
        for (int j = 0; j < F.n; j++)
          if (F.mv[i] >> j & 1) B.c[j].x -= b * B.u[i].x, B.c[j].y -= b * B.u[i].y;
      }
      boundFam(B, R.r.c, R.r.tc, R.last, back, R.dT);
    }
    if (RM && F.n == NMAX) {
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
  NMAX = atoi(v[1]);
  if (a > 3) {
    JOBS = atoi(v[2]);
    JOB = atoi(v[3]);
  }
  if (a > 4) FORK = atoi(v[4]);
  if (a > 5) BASE = atoi(v[5]);
  if (getenv("RM")) {
    RM = atoi(getenv("RM"));
    L1 = atoi(getenv("L1"));
    df = fopen(getenv("OUT"), "wb");
  }
  if (getenv("LOWER")) { /* control: step k of J lowered by one move, 40 is the tail */
    int k = atoi(getenv("LOWER"));
    k < NS ? SE[k]-- : TC--;
  }
  makeJ();
  reference();
  for (int i = 0; i < LN; i++) {
    la[i].g = (u8*)aligned_alloc(4096, W * W + 4096 * (i + 1));
    memset(la[i].g, 0, W * W);
    la[i].p = la[i].pp = la[i].g + O * W + O;
  }
  if (getenv("SETS")) { /* exact start of each set in a file, one per line: x y x y x y */
    FILE* f = fopen(getenv("SETS"), "r");
    char l[300];
    while (fgets(l, 300, f)) {
      P c[3];
      int k = sscanf(l, "%d %d %d %d %d %d", &c[0].x, &c[0].y, &c[1].x, &c[1].y, &c[2].x, &c[2].y) / 2;
      printf("%ld\n", exactStart(c, max(k, 0)));
    }
    return 0;
  }
  Fam F;
  F.n = 0;
  F.d = 0;
  discharge(F);
  ldrain();
  printf("runs with an unread square: %lu\n", unread_);
  for (int n = 0; n <= NMAX; n++) {
    printf("squares %d: points %lu, rays %lu, planes %lu, spaces %lu; largest start %d %d %d\n", n, cnt[n][0],
           cnt[n][1], cnt[n][2], cnt[n][3], maxP[n][1], maxP[n][2], maxP[n][3]);
  }
  printf(
      "jobs %lu taken %lu; three squares: seconds points %.2f rays(with their points) %.2f planes(incl) %.2f; moves "
      "%.3g %.3g %.3g\n",
      jobc, taken, cyc[0] / 2.3e9, cyc[1] / 2.3e9, cyc[2] / 2.3e9, (double)mv[0], (double)mv[1], (double)mv[2]);
  printf("fork: points %lu rays %lu largest start %d; branches %lu (%lu with crossings), moves %.3g\n", tl.points,
         tl.rays, tl.maxk, lruns, lhruns, (double)lsteps);
  printf("one-distance families: quick %lu, slow %lu\n", quick, slowc);
  printf("delay at most J(R): sets %lu, families %lu, split %lu, exact runs %lu; steps reached:", bsets, bfams, bsplit, bexact);
  for (int k = 0; k < NS; k++)
    if (hit[k]) printf(" %d", SR[k]);
  sort(tails.begin(), tails.end());
  tails.erase(unique(tails.begin(), tails.end()), tails.end());
  printf("; tail:");
  for (auto& t : tails) printf(" %d+%dn", t[0], t[1]);
  puts("");
#ifdef TEST_FAR
  printf("far test: units %lu, pairs walked %lu, sets looked up %lu (%lu beyond 200), missing %lu, families dropped %lu\n",
         farUnits, farPairs, farSets, farBeyond, farMissing, farDropped);
#endif
#ifdef TEST_DELAY
  printf("delay test: members simulated %ld (%ld with 2 or 3 distances), exactly as predicted %ld\n", dtAll, dtMany, dtExact);
#endif
  printf("largest period %d; runs %lu; moves %.3g\n", maxM, runs, (double)steps);
}
