// Plain simulation of random sets of three squares at large distances, each read by the ant in turn.
// far SEED COUNT. A run counts as done when it has had period 104 for HOLD periods, which takes it clear of all it has visited.
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <random>
using namespace std;
typedef pair<int, int> C;
enum { Z = 10000, HOLD = 1700, RM = 900 };
static char b[Z][Z];
static int f[Z][Z];
static const int DX[4] = {0, 1, 0, -1}, DY[4] = {1, 0, -1, 0};
static long onset;
static int ext;
static vector<C> fresh(const vector<C>& S, long hold) {
  vector<C> tch, out;
  for (C c : S) b[c.second + Z / 2][c.first + Z / 2] = 1;
  int left = S.size(), x = 0, y = 0, h = 0, vx = 0, vy = 0;
  long good = 0, t = 0;
  int hx[104], hy[104], hh[104];
  for (; good < hold; t++) {
    int i = t % 104;
    if (t >= 104 && hh[i] == h && abs(x - hx[i]) == 2 && abs(y - hy[i]) == 2 &&
        (good == 0 || (x - hx[i] == vx && y - hy[i] == vy))) {
      vx = x - hx[i];
      vy = y - hy[i];
      good++;
    } else good = 0;
    hx[i] = x;
    hy[i] = y;
    hh[i] = h;
    char& q = b[y + Z / 2][x + Z / 2];
    int& F = f[y + Z / 2][x + Z / 2];
    if (!F) {
      F = 1;
      tch.push_back({x, y});
      if (q) left--;
      else if (!left && max(abs(x), abs(y)) <= RM) out.push_back({x, y});
    }
    h = (h + (q ? 3 : 1)) & 3;
    q = !q;
    x += DX[h];
    y += DY[h];
    if (abs(x) > Z / 2 - 5 || abs(y) > Z / 2 - 5 || t > 200000000) {
      printf("NOT RESOLVED:");
      for (C c : S) printf(" (%d,%d)", c.first, c.second);
      puts("");
      exit(1);
    }
  }
  if (left) {
    puts("unread");
    exit(1);
  }
  onset = t - good;
  for (C c : tch) {
    b[c.second + Z / 2][c.first + Z / 2] = 0;
    f[c.second + Z / 2][c.first + Z / 2] = 0;
  }
  return out;
}
int main(int a, char** v) {
  mt19937_64 R(atoi(v[1]));
  int N = atoi(v[2]);
  auto A = fresh({}, 104 * HOLD);
  auto pick = [&](const vector<C>& V) { return V[R() % V.size()]; };
  long worst = 0;
  long far = 0;
  vector<C> w;
  int n = 0;
  for (int i = 0; i < N; i++) {
    vector<C> S;
    S.push_back(pick(A));
    auto B = fresh(S, 104 * HOLD);
    if (B.empty()) continue;
    S.push_back(pick(B));
    auto D = fresh(S, 104 * HOLD);
    if (D.empty()) continue;
    S.push_back(pick(D));
    fresh(S, 104 * HOLD);
    n++;
    int m = 0;
    for (C c : S) m = max(m, max(abs(c.first), abs(c.second)));
    far += m > 200;
    if (onset > worst) {
      worst = onset;
      w = S;
    }
  }
  printf("seed %s: %d random sets, all on the highway; %ld with a square more than 200 away; latest onset %ld at", v[1],
         n, far, worst);
  for (C c : w) printf(" (%d,%d)", c.first, c.second);
  puts("");
}
