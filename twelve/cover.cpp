// Do the families in families.txt cover every square that S reads for the first time in lap K0 or later? Written with Claude (Anthropic). MIT licence.
//   g++ -O2 -std=c++17 -o cover cover.cpp && ./cover 200 200 < families.txt          (arguments K0 and K1; ALL=1 lists what is missing)
//
// far.cpp has proved for every line "lap x y type step D order" that S with (x,y), and with the squares further out that belong to the
// family, ends on the highway or comes back to S. Here we only have to count squares.
// 1. Laps K0 .. K1+47 directly: every square that S reads for the first time in one of these laps belongs to a family.
// 2. All later laps from the block of laps K1 .. K1+47. Every later lap is k + 48m with k in the block and m >= 1.
//    A square of lap k is given by the half side e of the spiral, by d = max(|x|,|y|) - 4k, and by s, the smaller of |x| and |y|.
//    Further than 60 from the axes and the corners, the squares of a lap repeat every 4, and the next lap has four more in the middle.
//    We take each e, d and each remainder of s mod 192 for itself. Let lo and hi be the smallest and largest s that belong to a family
//    of type 3 whose step divides 192. In lap k + 48m the squares between lo and hi + 192m belong to these families too. The squares
//    with s < lo keep their distance to the axis, those with s > hi + 192m their distance to the corner: on each such line it is enough
//    to look at the families of type 1 or 2 on it. A family covers every (step/4)-th lap, so this repeats, and finitely many laps decide.
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <map>
#include <array>
#include <algorithm>
using namespace std;
enum { W = 4400, O = 2200, DN = 48, DO = 16 };
typedef long long ll;
static const int S[11][2] = {{-3, -2}, {-4, -2}, {-5, -1}, {-3, 1}, {-9, -6}, {-8, -7}, {-7, -8}, {-6, -7}, {-6, -6}, {4, 1}, {0, 6}};
int main(int n, char** v) {
  int K0 = atoi(v[1]), K1 = atoi(v[2]), L = 48, E = K1 + L - 1, Z = 192, all_ = getenv("ALL") != 0;
  vector<char> b(W * W);
  vector<short> lapof(W * W, -1);
  auto id = [](int x, int y) { return (y + O) * W + x + O; };
  for (auto& q : S) b[id(q[0], q[1])] = 1;
  {
    int x = 0, y = 0, h = 0, k = 0;
    const int DX[4] = {0, 1, 0, -1}, DY[4] = {1, 0, -1, 0};
    for (;;) {
      int p = id(x, y);
      if (x == 10 + 4 * k && y == 8 + 4 * k && lapof[p] == -1) {
        k++;
        if (k > E + 1) break;
      }
      if (lapof[p] == -1) lapof[p] = k ? k - 1 : -2;
      char& c = b[p];
      h = (h + (c ? 3 : 1)) & 3;
      c ^= 1;
      x += DX[h];
      y += DY[h];
    }
  }
  vector<unsigned char> cap(W * W);
  struct Pg {
    int r, p;
  };
  map<array<int, 4>, vector<Pg>> pg;
  int r, X, Y, ty, LA, u1, u2;
  ll nf = 0;
  while (scanf("%d %d %d %d %d %d %d", &r, &X, &Y, &ty, &LA, &u1, &u2) == 7) {
    nf++;
    if ((r <= E && lapof[id(X, Y)] != r) || LA < 4 || LA % 4 || ty < 1 || ty > 3 || (ty == 3 && Z % LA)) {
      printf("FAILED: family %d %d %d %d %d\n", r, X, Y, ty, LA);
      return 1;
    }
    int ax = abs(X), ay = abs(Y), cx = 0, cy = 0, tx = 0, tz = 0;
    if (ay >= ax) {
      cy = Y > 0 ? 1 : -1;
      tx = X >= 0 ? 1 : -1;
    } else {
      cx = X > 0 ? 1 : -1;
      tz = Y >= 0 ? 1 : -1;
    }
    {
      int e = (ay >= ax ? (Y > 0 ? 0 : 2) : (X > 0 ? 1 : 3)) * 2 + ((ay >= ax ? X : Y) < 0), d = max(ax, ay) - 4 * r, s = min(ax, ay);
      if (ty & 1) pg[{1, e, d, s}].push_back({r, LA / 4});
      if (ty & 2) pg[{2, e, d, max(ax, ay) - s}].push_back({r, LA / 4});
    }
    int bits = ty == 3 ? 7 : ty;
    if (4 * L % LA == 0) bits |= 16 * bits;
    for (int m = 0; r + m * LA / 4 <= E; m++)
      for (int i = ty == 2 ? m : 0; i <= (ty == 1 ? 0 : m); i++) {
        int x = X + LA * (m * cx + i * tx), y = Y + LA * (m * cy + i * tz);
        if (lapof[id(x, y)] != r + m * LA / 4) {
          printf("FAILED: (%d,%d) is not read first in lap %d\n", x, y, r + m * LA / 4);
          return 1;
        }
        cap[id(x, y)] |= bits;
      }
  }
  ll op = 0, all = 0;
  int bad = 0;
  // A[k][e][d][s] = 8 if the square is read first in lap k, plus its abilities
  auto at = [&](int k, int e, int d, int s) -> int {
    int c = 4 * k + d - DO, sd = e / 2;
    if (s < 0 || s > c || (s == 0 && (e & 1))) return 0;
    if ((sd & 1) && s == c) return 0;
    int t = e & 1 ? -s : s, x = sd == 0 || sd == 2 ? t : sd == 1 ? c : -c, y = sd == 0 ? c : sd == 2 ? -c : t;
    int p = id(x, y);
    return lapof[p] == k ? 8 | cap[p] : 0;
  };
  // a line: the same place, counted from the axis (or from the corner), in laps k, k+L, k+2L, ... A family of type 1 (or 2) covers
  // every (step/4)-th lap of it. The laps that they cover together repeat, so finitely many laps decide.
  auto line = [&](int k, int e, int d, int s, int c) -> bool {
    if (at(k, e, d, s) & (16 * c)) return true;
    auto& g = pg[{c, e, d - DO, c == 1 ? s : 4 * k + d - DO - s}];
    ll T = 1;
    int R = 0;
    for (auto& q : g) {
      ll a = T, b = q.p;
      while (b) {
        ll u = a % b;
        a = b;
        b = u;
      }
      T = T / a * q.p;
      R = max(R, q.r);
      if (T > 2000000) return false;
    }
    ll P = min(T, (ll)(T <= 240 ? T : 60));
    for (ll t = k; t < R + T * L + L; t += L) {
      bool ok = false;
      for (auto& q : g)
        if (t >= q.r && (t - q.r) % q.p == 0) {
          ok = true;
          break;
        }
      if (!ok) {
        if (all_) printf("line %lld %d %d %d %d %lld\n", t, e, d - DO, s, c, P);
        return false;
      }
    }
    return true;
  };
  for (int k = K0; k <= E; k++) {
    ll cnt = 0;
    for (int e = 0; e < 8; e++)
      for (int d = 0; d < DN; d++)
        for (int s = 0; s <= 4 * k + d - DO; s++) {
          int a = at(k, e, d, s);
          if (a) {
            cnt++;
            if (a == 8) {
              op++;
              if (all_) printf("open %d %d %d %d\n", k, e, d - DO, s);
            }
          }
        }
    all += cnt;
    ll c2 = 0;
    if (k == K0 || k == E) {
      for (int i = 0; i < W * W; i++) c2 += lapof[i] == k;
      if (c2 != cnt) {
        puts("FAILED: depth range");
        return 1;
      }
    }
  }
  const int C = 60;  // away from the axis and the corner by C the first-read squares repeat every 4
  for (int k = K1; k <= E; k++)
    for (int e = 0; e < 8; e++)
      for (int d = 0; d < DN; d++) {
        int top = 4 * k + d - DO;
        // structure: lap k+1 = lap k with four more columns, put in anywhere between C and top-C
        if (k <= E) {
          for (int s = C; s + 4 <= top - C; s++)
            if (!at(k, e, d, s) != !at(k, e, d, s + 4)) {
              puts("FAILED: period");
              return 1;
            }
          if (k < E)
            for (int s = 0; s <= top + 4; s++) {
              int q = s <= top / 2 ? s : s - 4;
              if (!at(k, e, d, q) != !at(k + 1, e, d, s)) {
                puts("FAILED: next lap");
                return 1;
              }
            }
        }
        for (int r = 0; r < Z; r++) {
          int lo = -1, hi = -1;
          bool ok = true;
          for (int s = r; s <= top; s += Z)
            if (at(k, e, d, s) & 64) {
              if (lo < 0) lo = s;
              else if (s - hi > 4 * L + Z) ok = false;
              hi = s;
            }
          // squares of residue r in lap k+Lm: s<lo must be type 1; lo..hi+4Lm is type 3; beyond that type 2, counted from the corner
          if (lo >= 0) {
            if (lo > top - C || hi < C) ok = false;
            for (int s = r; s < lo; s += Z) {
              if (at(k, e, d, s) && !line(k, e, d, s, 1)) ok = false;
            }
            for (int s = hi + Z; s <= top; s += Z) {
              if (at(k, e, d, s) && !line(k, e, d, s, 2)) ok = false;
            }
          } else {
            for (int s = r; s <= top; s += Z) {
              int a = at(k, e, d, s);
              if (!a) continue;
              if (s >= C && s <= top - C) ok = false;
              else if (!line(k, e, d, s, s < C ? 1 : 2)) ok = false;
            }
            for (int s = C; s < C + 4; s++)
              if ((s - r) % 4 == 0 && at(k, e, d, s)) ok = false;
          }
          if (!ok) {
            bad++;
            if (all_) { printf("track %d %d %d %d lo %d hi %d\n", k, e, d - DO, r, lo, hi); }
          }
        }
      }
  printf("%lld families; laps %d-%d: %lld squares, open %lld; block %d-%d: tracks that don't go on for ever %d\n", nf, K0, E, all, op, K1, E, bad);
  puts(op || bad ? "NOT PROVED" : "PROVED: every square that S reads first in lap K0 or later is covered");
  return op || bad;
}
