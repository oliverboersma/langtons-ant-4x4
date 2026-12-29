// Payden Miller's start S with 11 black squares, and one more black square that its ant reads in the first laps.
// Each of these starts is settled for good: the ant ends on the highway, or it comes back to the walk of S and stays on it.
// In the second case it misses (-3,3) or (-2,9). One start, S with (-5,-8), makes a spiral of its own, which is checked like S. Written with Claude (Anthropic). MIT licence.
//   g++ -O3 -march=native -std=c++17 -o settle settle.cpp && ./settle LAPS PART PARTS        (LIST=1 prints the second case)
//
// 1. The spiral of S. Lap k begins when the ant first reads (10+4k, 8+4k). We compare the boards at the beginning of laps LAPS
//    and LAPS+1 (and the squares visited so far) under a map that takes out one strip of four columns on the left and on the
//    right and one strip of four rows below and above. They agree, except in windows around the four crossings of the strips.
//    The ant doesn't come to these windows in the lap, and it crosses the two sides of each strip in the same rows (columns),
//    in the same order and direction. So the next lap is the same with one more copy of each strip, and so on for ever.
//    Every lap therefore keeps away from the centre: if lap LAPS doesn't visit |x|,|y| <= r, lap LAPS+q doesn't visit
//    |x|,|y| <= r+4q.
// 2. Back on S: at the beginning of some lap LAPS+q, q >= 1, the ant stands where the ant of S stands, with the same heading,
//    and the boards differ only in squares with |x|,|y| <= r+4q. The ant of S never visits these again, so both walks agree
//    from there on.
// 3. Highway: from some move c0 on every turn is the one 104 moves before, the last 26 periods lie beyond all squares touched
//    before c0 in one of the four directions, and every period moves two squares in this direction. So only white squares and
//    the highway's own track lie ahead, and it goes on for ever.
#include <algorithm>
#include <climits>
#include <cstdio>
#include <cstdlib>
#include <vector>
using namespace std;
typedef long long ll;
enum { W = 2400, O = W / 2, Q = 8, WIN = 14 };
static const int S[11][2] = {{-3, -2}, {-4, -2}, {-5, -1}, {-3, 1}, {-9, -6}, {-8, -7}, {-7, -8}, {-6, -7}, {-6, -6}, {4, 1}, {0, 6}};
static const int DX[4] = {0, 1, 0, -1}, DY[4] = {1, 0, -1, 0};
static const ll LIMIT = 20000000;
static inline int id(int x, int y) { return (y + O) * W + x + O; }
struct Ant { int x, y, h; };
struct Ext {  // largest x, -x, y, -y
  int a[4] = {INT_MIN, INT_MIN, INT_MIN, INT_MIN};
  void add(int x, int y) { a[0] = max(a[0], x), a[1] = max(a[1], -x), a[2] = max(a[2], y), a[3] = max(a[3], -y); }
};
static inline int step(vector<char>& b, Ant& a) {  // returns the colour read
  int p = id(a.x, a.y), c = b[p];
  b[p] ^= 1;
  a.h = (a.h + (c ? 3 : 1)) & 3;
  a.x += DX[a.h], a.y += DY[a.h];
  return c;
}
[[noreturn]] static void stop(const char* s) { printf("FAILED: %s\n", s); exit(1); }

struct Spiral {
  vector<vector<char>> B;  // the boards at the beginning of laps K, K+1, ...
  ll end;                  // the beginning of lap K+1
  int inner;               // lap K doesn't come to |x|,|y| < inner
};

// Part 1 for any start. Also checks that the ant never visits (-3,3) and (-2,9).
Spiral spiral(vector<char> b, const int K) {
  vector<char> seen(W * W);
  vector<vector<char>> B(Q), V(2);
  Ant a = {0, 0, 0};
  vector<int> lap;  // lap K: square * 4 + direction in which the ant leaves
  ll t = 0, end = 0;
  for (int k = 0;;) {
    int p = id(a.x, a.y);
    if (a.x == 10 + 4 * k && a.y == 8 + 4 * k && !seen[p]) {
      if (k >= K) {
        if (a.h != 0) stop("heading at the beginning of a lap");
        B[k - K] = b;
        if (k - K < 2) V[k - K] = seen;
        if (k == K + 1) end = t;
        if (k == K + Q - 1) break;
      }
      k++;
    }
    if (p == id(-3, 3) || p == id(-2, 9)) stop("S visits one of the two squares");
    seen[p] = 1;
    step(b, a);
    if (max(abs(a.x), abs(a.y)) > O - 20) stop("board too small");
    if (k == K + 1) lap.push_back(p * 4 + a.h);
    t++;
  }
  int inner = W;
  for (int p : lap) inner = min(inner, max(abs((p >> 2) % W - O), abs((p >> 2) / W - O)));
  const int l = -80, r = 67, d = -77, u = 69;  // the strips [l,l+4), [r,r+4), [d,d+4), [u,u+4)
  if (inner <= 100) stop("too few laps");
  auto window = [&](int z, int c) { return z >= c - WIN && z < c + 4 + WIN; };
  for (int y = -O + 6; y < O - 6; y++)
    for (int x = -O + 6; x < O - 6; x++) {
      int gx = x < l ? x + 4 : x >= r + 4 ? x - 4 : x, gy = y < d ? y + 4 : y >= u + 4 ? y - 4 : y;
      if ((B[1][id(x, y)] != B[0][id(gx, gy)] || V[1][id(x, y)] != V[0][id(gx, gy)]) &&
          !((window(gx, l) || window(gx, r)) && (window(gy, d) || window(gy, u))))
        stop("the board of the next lap");
    }  // the windows lie within 100 of the centre, where the lap doesn't go
  auto crossings = [&](bool columns, int c) {
    vector<int> w;
    for (int p : lap) {
      int h = p & 3, x = (p >> 2) % W - O, y = (p >> 2) / W - O;
      if ((h & 1) != (int)columns) continue;
      if ((columns ? (h == 1 ? x + 1 : x) : (h == 0 ? y + 1 : y)) == c) w.push_back((columns ? y : x) * 4 + h);
    }
    return w;
  };
  for (int c : {l, r})
    if (crossings(true, c) != crossings(true, c + 4) || crossings(true, c).empty()) stop("columns");
  for (int c : {d, u})
    if (crossings(false, c) != crossings(false, c + 4) || crossings(false, c).empty()) stop("rows");
  return {B, end, inner};
}

int main(int n, char** v) {
  if (n < 4) return 1;
  const int K = atoi(v[1]), part = atoi(v[2]), parts = atoi(v[3]);
  const bool list = getenv("LIST");
  vector<char> start(W * W), b, seen(W * W);
  for (auto& s : S) start[id(s[0], s[1])] = 1;
  const Spiral sp = spiral(start, K);
  const vector<vector<char>>& B = sp.B;
  const int inner = sp.inner, own = id(-5, -8);
  const ll end = sp.end;
  if (!part) printf("spiral of S: from lap %d on every lap adds a strip on each side; lap %d stays outside |x|,|y| <= %d\n", K, K, inner - 1);

  // every square that the ant of S reads before lap K + 1
  b = start;
  fill(seen.begin(), seen.end(), 0);
  Ext es;
  for (auto& s : S) seen[id(s[0], s[1])] = 1, es.add(s[0], s[1]);
  Ant a = {0, 0, 0};
  ll count = 0, high = 0, back = 0, other = 0, open = 0, latest = 0;
  vector<int> path;
  vector<char> turn;
  vector<Ext> ext;  // squares touched before move 256 i of the new walk
  for (ll t = 0; t < end; t++) {
    int q0 = id(a.x, a.y);
    es.add(a.x, a.y);
    if (!seen[q0]) {
      seen[q0] = 1;
      if (q0 == own) {  // a spiral of its own
        if (count++ % parts == part) {
          vector<char> c = start;
          c[own] = 1;
          spiral(c, K);
          other++;
        }
      } else if (count++ % parts == part) {
        Ant z = a;
        Ext e = es;
        b[q0] = 1;
        path.clear(), turn.clear(), ext.clear();
        ll j = 0, mis = 0;  // turns from mis on repeat
        int result = 0, laps = 0;
        for (; j < LIMIT && !result; j++) {
          if (j % 256 == 0) ext.push_back(e);
          if (j % 128 == 0 && j - mis > 2816) {
            ll c0 = (mis + 104 + 255) / 256 * 256;
            if (j - c0 >= 2704) {
              Ext tail, last;
              for (ll i = j - 2704; i < j; i++) {
                tail.add(path[i] % W - O, path[i] / W - O);
                if (i >= j - 104) last.add(path[i] % W - O, path[i] / W - O);
              }
              int sx = path[j - 1] % W - path[j - 105] % W, sy = path[j - 1] / W - path[j - 105] / W, sh[4] = {sx, -sx, sy, -sy};
              for (int g = 0; g < 4; g++)
                if (-tail.a[g ^ 1] > ext[c0 / 256].a[g] && sh[g] == 2 && last.a[g] + last.a[g ^ 1] <= 40) result = 1;
              if (result) { latest = max(latest, t + mis); break; }
            }
          }
          int q = (z.x - 10) / 4 - K;
          if (z.h == 0 && z.x - 10 == z.y - 8 && (z.x - 10) % 4 == 0 && q >= 1 && q < Q) {
            bool same = true;
            int far = inner - 1 + 4 * q;
            for (int y = -O; y < O && same; y++)
              for (int x = -O; x < O; x++)
                if (b[id(x, y)] != B[q][id(x, y)] && (abs(x) > far || abs(y) > far)) { same = false; break; }
            if (same) { result = 2, laps = q; break; }
          }
          if (max(abs(z.x), abs(z.y)) > O - 8) break;
          int p = id(z.x, z.y);
          e.add(z.x, z.y);
          path.push_back(p);
          turn.push_back(step(b, z));
          if (j < 104 || turn[j] != turn[j - 104]) mis = j + 1 > 104 ? j + 1 - 104 : 0;
        }
        bool one = false, two = false;
        for (int p : path) b[p] ^= 1, one |= p == id(-3, 3), two |= p == id(-2, 9);
        b[q0] = 0;
        if (result == 2 && one && two) result = 0;
        if (result == 1) high++;
        else if (result == 2) {
          back++;
          if (list) printf("back on S: (%d,%d), at lap %d\n", a.x, a.y, K + laps);
        } else open++, printf("OPEN (%d,%d) after %lld moves\n", a.x, a.y, j);
      }
    }
    step(b, a);
  }
  printf("squares %lld: highway %lld (latest start %lld), back on S %lld, own spiral %lld, OPEN %lld\n", high + back + other + open, high, latest,
         back, other, open);
}
