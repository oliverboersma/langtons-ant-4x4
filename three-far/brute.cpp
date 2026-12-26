// brute force: first square on the L1-th new square of the empty run (or, for far lanes, all of them), then all contact sets within RM
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
#include <set>
#include <array>
#include <algorithm>
using namespace std;
typedef pair<int, int> C;
enum { Z = 3000 };
static char b[Z][Z];
static int f[Z][Z];
static int DX[4] = {0, 1, 0, -1}, DY[4] = {1, 0, -1, 0};
/* squares read for the first time after all of S has been read, within RM; the run stops when it has had period 104 for `hold` moves */
static vector<C> fresh(vector<C> S, int RM, long hold) {
  vector<C> tch, out;
  for (C c : S) b[c.second + Z / 2][c.first + Z / 2] = 1;
  int left = S.size(), x = 0, y = 0, h = 0;
  long good = 0;
  static int hx[104], hy[104], hh[104];
  int vx = 0, vy = 0;
  for (long t = 0; good < hold; t++) {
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
    if (abs(x) > Z / 2 - 5 || abs(y) > Z / 2 - 5) {
      printf("edge\n");
      exit(1);
    }
  }
  if (left) {
    printf("unread\n");
    exit(1);
  }
  for (C c : tch) {
    b[c.second + Z / 2][c.first + Z / 2] = 0;
    f[c.second + Z / 2][c.first + Z / 2] = 0;
  }
  return out;
}
int main(int a, char** v) {
  int RM = atoi(v[1]), L1 = atoi(v[2]), far = atoi(v[3]);
  long hold = 104L * (4 * RM + 40);
  vector<C> A = fresh({}, RM + 200, 104 * 400), A1;
  if (far) { /* lane: every 22nd new square */
    for (size_t i = L1; i < A.size(); i += 22)
      if (max(abs(A[i].first), abs(A[i].second)) <= RM) A1.push_back(A[i]);
  } else A1.push_back(A[L1]);
  set<array<int, 3>> T;
  for (C p : A1)
    for (C q : fresh({p}, RM, hold))
      for (C r : fresh({p, q}, RM, hold)) {
        array<int, 3> k;
        int i = 0;
        for (C c : {p, q, r}) k[i++] = (c.second + 500) * 1000 + c.first + 500;
        sort(k.begin(), k.end());
        T.insert(k);
      }
  FILE* F = fopen(v[4], "rb");
  set<array<int, 3>> G;
  array<int, 3> k;
  while (fread(k.data(), 4, 3, F) == 3) G.insert(k);
  long miss = 0, extra = 0;
  for (auto& t : T)
    if (!G.count(t)) miss++;
  FILE* X = getenv("EX") ? fopen(getenv("EX"), "w") : 0;
  FILE* Y = getenv("MI") ? fopen(getenv("MI"), "w") : 0;
  auto pr = [](FILE* o, const array<int, 3>& t) {
    if (o) {
      for (int z : t) fprintf(o, "%d %d ", z % 1000 - 500, z / 1000 - 500);
      fprintf(o, "\n");
    }
  };
  for (auto& t : G)
    if (!T.count(t)) {
      extra++;
      pr(X, t);
    }
  for (auto& t : T)
    if (!G.count(t)) pr(Y, t);
  if (X) fclose(X);
  if (Y) fclose(Y);
  printf("RM=%d first=%d far=%d: brute force %zu sets, program %zu, missing %ld, extra %ld\n", RM, L1, far, T.size(),
         G.size(), miss, extra);
}
