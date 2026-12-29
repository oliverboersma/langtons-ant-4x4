// Payden Miller's start S with 11 black squares doesn't reach the highway, but its ant never visits (-3,3) and (-2,9).
// Can one more black square help? This program tries every square that the ant of S reads in its first T moves.
// It counts the starts that end on the highway (which leaves most squares unvisited), and for the others it looks whether
// one of the two squares is visited within LIMIT moves. LIST=1 prints these others. Plain simulation. Written with Claude (Anthropic). MIT licence.
//   g++ -O3 -std=c++17 -o spiral spiral.cpp && ./spiral 1000000 PART PARTS
#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <vector>
using namespace std;
typedef long long ll;
enum { W = 6001, O = W / 2 };
static const int S[11][2] = {{-3, -2}, {-4, -2}, {-5, -1}, {-3, 1}, {-9, -6}, {-8, -7},
                             {-7, -8}, {-6, -7}, {-6, -6}, {4, 1}, {0, 6}};
static const ll LIMIT = 40000000;
static vector<char> b(W * W), seen(W * W), turn(LIMIT + 1);
static const int DX[4] = {0, 1, 0, -1}, DY[4] = {1, 0, -1, 0};
struct Ant { int x, y, h, R; ll t, last; };
// one move; R: largest coordinate visited
static inline int move(Ant& a) {
  int p = a.y * W + a.x, c = b[p];
  b[p] ^= 1;
  turn[a.t] = c;
  a.h = (a.h + (c ? 3 : 1)) & 3;
  a.R = max({a.R, abs(a.x - O), abs(a.y - O)});
  if (a.t >= 104 && c != turn[a.t - 104]) a.last = a.t - 103;
  a.x += DX[a.h], a.y += DY[a.h];
  a.t++;
  return p;
}
int main(int n, char** v) {
  ll T = atoll(v[1]);
  int A = atoi(v[2]), B = atoi(v[3]), p1 = (O + 3) * W + O - 3, p2 = (O + 9) * W + O - 2;
  for (auto& s : S) b[(O + s[1]) * W + O + s[0]] = 1;
  for (auto& s : S) seen[(O + s[1]) * W + O + s[0]] = 1;
  Ant a = {O, O, 0, 9, 0, 0};
  ll tried = 0, high = 0, count = 0, latest = 0, open = 0, touch = 0;
  vector<int> path;
  while (a.t < T) {
    int q = a.y * W + a.x;
    if (!seen[q]) {
      seen[q] = 1;
      if (q == p1 || q == p2) printf("S visits one of the two squares\n");
      if (count++ % B == A) {
        tried++;
        Ant z = a;
        path.clear();
        b[q] = 1;
        ll k = 0;
        bool h = false, one = false, two = false;
        int R = max({z.R, abs(z.x - O), abs(z.y - O)});  // everything visited before the turns began to repeat, and more
        ll last = z.last;
        while (z.t < LIMIT && z.x > 2 && z.y > 2 && z.x < W - 3 && z.y < W - 3) {
          int p = move(z);
          path.push_back(p);
          one |= p == p1, two |= p == p2;
          if (z.last != last) last = z.last, R = max(R, z.R);
          if (++k > 1040 && z.t - z.last > 1040 && max(abs(z.x - O), abs(z.y - O)) > R + 20) { h = true; break; }
        }
        high += h;
        if (h) latest = max(latest, z.last);
        else {
          open++, touch += one || two;
          if (getenv("LIST") || one || two)
            printf("no highway: (%d,%d), read at move %lld, stopped at move %lld; visits (-3,3) %s, (-2,9) %s\n", q % W - O, q / W - O,
                   a.t, z.t, one ? "yes" : "no", two ? "yes" : "no");
        }
        for (int p : path) b[p] ^= 1;  // back to the board of S
        b[q] = 0;
        // the recorded turns before a.t are untouched
      }
    }
    move(a);
  }
  printf("squares tried %lld, highway %lld, latest start %lld; no highway %lld, of these with a visit to (-3,3) or (-2,9) %lld; the ant of S reached distance %d\n", tried, high, latest, open, touch, a.R);
}
