// Plain test: the nine squares and three more, picked at random. Each of the three is a square that the ant reads for the first time after
// the ones before it. Does the ant reach the highway? Shares no code with two_more.cpp. Written with Claude (Anthropic). MIT licence.
//   g++ -O3 -march=native -std=c++17 -o plain3 plain3.cpp && ./plain3 nine.txt SECONDS SEED
#include <cstdio>
#include <cstdlib>
#include <ctime>
#include <random>
#include <vector>
using namespace std;
enum { W = 6001, O = W / 2 };
static const int DX[4] = {0, 1, 0, -1}, DY[4] = {1, 0, -1, 0};
static vector<unsigned char> b(W * W), seen(W * W);
static vector<int> core;
// runs until the turns have repeated every 104 moves for 60 periods and the ant is 40 squares outside of everything visited before that.
// first: the squares read for the first time after all of x were read
static bool run(const vector<int>& x, vector<int>& first, long& start) {
  vector<int> touched;
  vector<unsigned char> turn;
  for (int p : core) b[p] = 1;
  for (int p : x) b[p] = 1;
  size_t left = x.size();
  int X = O, Y = O, h = 0;
  long same = 0;
  bool ok = false;
  first.clear();
  int lo[2] = {O, O}, hi[2] = {O, O};
  vector<int> box;  // extent every 104 moves
  while (turn.size() < 30000000 && X > 3 && Y > 3 && X < W - 3 && Y < W - 3) {
    int p = Y * W + X, c = b[p];
    if (turn.size() % 104 == 0) box.insert(box.end(), {lo[0], hi[0], lo[1], hi[1]});
    lo[0] = min(lo[0], X), hi[0] = max(hi[0], X), lo[1] = min(lo[1], Y), hi[1] = max(hi[1], Y);
    if (!seen[p]) {
      seen[p] = 1, touched.push_back(p);
      bool mine = false;
      for (int q : x) mine |= q == p;
      if (mine) left--;
      else if (!left && !c) first.push_back(p);
    }
    h = (h + (c ? 3 : 1)) & 3, b[p] = c ^ 1, turn.push_back(c), X += DX[h], Y += DY[h];
    size_t t = turn.size();
    same = t > 104 && c == turn[t - 105] ? same + 1 : 0;
    if (same > 104 * 60 && t % 104 == 0) {
      size_t k = (t - same) / 104 + 1;
      int* e = &box[4 * k];
      if (X < e[0] - 40 || X > e[1] + 40 || Y < e[2] - 40 || Y > e[3] + 40) { ok = true, start = t - same; break; }
    }
  }
  for (int p : touched) b[p] = seen[p] = 0;
  for (int p : x) b[p] = 0;
  for (int p : core) b[p] = 0;
  return ok;
}
int main(int, char** v) {
  FILE* f = fopen(v[1], "r");
  int x, y;
  while (fscanf(f, "%d %d", &x, &y) == 2) core.push_back((y + O) * W + x + O);
  double lim = atof(v[2]);
  mt19937 r(atoi(v[3]));
  long n = 0, none = 0, far = 0, best = 0, start = 0;
  time_t t0 = time(0);
  vector<int> F, G, H, I;
  run({}, F, start);
  while (time(0) - t0 < lim) {
    int a = F[r() % F.size()];
    if (!run({a}, G, start)) continue;
    for (int i = 0; i < 5; i++) {
      int c = G[r() % G.size()];
      if (!run({a, c}, H, start)) { printf("no highway for the pair (%d,%d) (%d,%d)\n", a % W - O, a / W - O, c % W - O, c / W - O); continue; }
      for (int j = 0; j < 20; j++) {
        int d = H[r() % H.size()];
        n++;
        int m = 0;
        for (int p : {a, c, d}) m = max(m, max(abs(p % W - O), abs(p / W - O)));
        far += m > 200;
        if (!run({a, c, d}, I, start)) none++, printf("no highway: (%d,%d) (%d,%d) (%d,%d)\n", a % W - O, a / W - O, c % W - O, c / W - O, d % W - O, d / W - O);
        else best = max(best, start);
      }
    }
  }
  printf("%ld random sets of three, %ld with a square beyond 200, %ld without a highway; latest start %ld\n", n, far, none, best);
}
