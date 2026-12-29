// A test of far.cpp by plain simulation, without its argument. Reads the lines "P ..." that far prints with PREDICT=1: a square, the step
// of its family, and where the final highway of the next members should lie. It runs the ant for the first few members and compares the
// direction and the exact lane of the highway. With HALF=1 the steps are halved on purpose, and many predictions should fail.
// Written with Claude (Anthropic). MIT licence.
//   g++ -O3 -march=native -std=c++17 -o predict predict.cpp && ./predict PART PARTS < lines       (MEMBERS=n: the next n members, default 2)
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <algorithm>
using namespace std;
typedef long long ll;
enum { W = 5000, O = 2500 };
static const int S[11][2] = {{-3, -2}, {-4, -2}, {-5, -1}, {-3, 1}, {-9, -6}, {-8, -7}, {-7, -8}, {-6, -7}, {-6, -6}, {4, 1}, {0, 6}};
static const int DX[4] = {0, 1, 0, -1}, DY[4] = {1, 0, -1, 0};
struct Highway {
  bool ok;
  int dx, dy, lane;
};
// runs S with (X,Y) until the ant comes to the edge of the board, and reads the highway from its last 104 moves
static Highway run(int X, int Y) {
  static vector<char> b;
  b.assign(W * W, 0);
  for (auto& s : S) b[(s[1] + O) * W + s[0] + O] = 1;
  b[(Y + O) * W + X + O] ^= 1;
  int x = 0, y = 0, h = 0;
  vector<int> px, py;
  vector<char> t;
  for (ll j = 0; j < 60000000; j++) {
    if (abs(x) > O - 4 || abs(y) > O - 4) {
      size_t q = px.size();
      Highway r = {true, px[q - 1] - px[q - 105], py[q - 1] - py[q - 105], -99999};
      for (size_t k = q - 104; k < q; k++) {
        r.lane = max(r.lane, r.dx * r.dy > 0 ? px[k] - py[k] : px[k] + py[k]);
        if (t[k] != t[k - 104]) r.ok = false;
      }
      return r;
    }
    char& c = b[(y + O) * W + x + O];
    t.push_back(c), px.push_back(x), py.push_back(y);
    h = (h + (c ? 3 : 1)) & 3;
    c ^= 1;
    x += DX[h], y += DY[h];
  }
  return {false, 0, 0, 0};
}
int main(int, char** v) {
  int part = atoi(v[1]), parts = atoi(v[2]), line = 0, wrong = 0, tests = 0, members = getenv("MEMBERS") ? atoi(getenv("MEMBERS")) : 2;
  int X, Y, step, type, a[8];
  while (scanf(" P %d %d %d %d %d %d %d %d %d %d %d %d", &X, &Y, &step, &type, a, a + 1, a + 2, a + 3, a + 4, a + 5, a + 6, a + 7) == 12) {
    if (line++ % parts != part) continue;
    if (getenv("HALF")) {
      if (step < 8) continue;
      for (int& q : a) q /= 2;
    }
    Highway r = run(X, Y);
    for (int m = 1; m <= members; m++) {  // a[0..3]: move of the square and of the highway for a step of type 1, a[4..7]: of type 2
      int j = type == 1 ? m : type == 2 ? 0 : m - 1, i = type == 1 ? 0 : type == 2 ? m : 1;
      int x = X + j * a[0] + i * a[4], y = Y + j * a[1] + i * a[5], ex = j * a[2] + i * a[6], ey = j * a[3] + i * a[7];
      if (max(abs(x), abs(y)) > 1500) continue;
      Highway q = run(x, y);
      tests++;
      if (!r.ok || !q.ok || q.dx != r.dx || q.dy != r.dy || q.lane != r.lane + (r.dx * r.dy > 0 ? ex - ey : ex + ey)) {
        wrong++;
        if (!getenv("HALF")) printf("WRONG (%d,%d) -> (%d,%d)\n", X, Y, x, y);
      }
    }
  }
  printf("part %d: %d predictions tested, %d wrong\n", part, tests, wrong);
}
