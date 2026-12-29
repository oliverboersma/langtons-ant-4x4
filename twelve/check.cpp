// Tests of two_more.cpp with a plain simulator that shares no code with it. Written with Claude (Anthropic). MIT licence.
//   g++ -O3 -std=c++17 -o check check.cpp
//   ./check core.txt cover.bin box R PART PARTS     every pair within R: is it settled? And does it reach the highway?
//   ./check core.txt cover.bin far COUNT SEED DROP  random first squares, far ones too, and every second square after it
// cover.bin: the files that two_more writes with COVER=file, all jobs together. DROP = 50 forgets about one in 50 of the
// settled families on purpose, as a control. DROP = 0 forgets none.
#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <random>
#include <unordered_set>
#include <vector>
using namespace std;
typedef long long ll;
enum { W = 9001, O = W / 2 };
struct Q { int x, y; };
static vector<Q> core;
static vector<unsigned char> b(W * W);
static vector<char> seen(W * W);
static ll edge; /* runs that left the board: no answer */
struct Out { ll start; vector<int> order; vector<ll> when; bool ok; };
// Run until the turns have repeated every 104 moves at least ten times and the ant is 20 squares outside everything visited
// before that.
// more: go on for so many further repetitions, to list more squares.
static Out sim(const vector<Q>& extra, int more) {
  Out o;
  o.ok = false;
  vector<char> turn;
  vector<int> black;
  for (auto& v : {core, extra}) for (Q q : v) black.push_back((O + q.y) * W + O + q.x);
  for (int p : black) b[p] = 1;
  int x = O, y = O, dx = 0, dy = 1, R = 0, Rs = 0;
  for (auto& v : {core, extra}) for (Q q : v) R = max({R, abs(q.x), abs(q.y)});
  ll last = 0;
  for (ll n = 0; n < 5000000; n++) {
    if (x < 2 || y < 2 || x > W - 3 || y > W - 3) { edge++; break; }
    int p = y * W + x, c = b[p];
    if (!seen[p]) seen[p] = 1, o.order.push_back(p), o.when.push_back(n);
    b[p] ^= 1;
    int a = dx;
    dx = c ? -dy : dy;
    dy = c ? a : -a;
    turn.push_back(c);
    Rs = max({Rs, abs(x - O), abs(y - O)});
    if (n >= 104 && turn[n] != turn[n - 104]) last = n - 103, R = max(R, Rs);
    x += dx, y += dy;
    if (n - last > 104LL * (10 + more) && max(abs(x - O), abs(y - O)) > R + 20) { o.ok = true; break; }
  }
  o.start = last;
  for (int p : o.order) b[p] = 0, seen[p] = 0;
  for (int p : black) b[p] = 0;
  return o;
}
struct F { short z[10]; };
static ll key(int x1, int y1, int x2, int y2) {
  ll a = (ll)(y1 + 9000) * 20000 + x1 + 9000, c = (ll)(y2 + 9000) * 20000 + x2 + 9000;
  return a < c ? a * 400000000 + c : c * 400000000 + a;
}
static unordered_set<ll> one;
static vector<F> fam;
static bool in(const F& f, Q a, Q c) {
  const short* z = f.z;
  int d1 = z[6], d2 = z[9];
  for (int s = 0; s < 2; s++, swap(a, c)) {
    int r[4] = {a.x - z[0], a.y - z[1], c.x - z[2], c.y - z[3]};
    int u[4] = {d1 & 1 ? z[4] : 0, d1 & 1 ? z[5] : 0, d1 & 2 ? z[4] : 0, d1 & 2 ? z[5] : 0};
    int v[4] = {d2 & 1 ? z[7] : 0, d2 & 1 ? z[8] : 0, d2 & 2 ? z[7] : 0, d2 & 2 ? z[8] : 0};
    // r = n u + m v with whole n, m >= 0
    auto rest = [&](int m) {
      int n = -1;
      for (int i = 0; i < 4; i++) if (u[i]) { n = (r[i] - m * v[i]) / u[i]; break; }
      if (n < 0) return false;
      for (int i = 0; i < 4; i++) if (r[i] != n * u[i] + m * v[i]) return false;
      return true;
    };
    if (!d2) { if (rest(0)) return true; continue; }
    for (int m = 0; m <= 2000; m++) if (rest(m)) return true;
  }
  return false;
}
int main(int n, char** v) {
  FILE* f = fopen(v[1], "r");
  Q q;
  while (fscanf(f, "%d %d", &q.x, &q.y) == 2) core.push_back(q);
  fclose(f);
  bool box = !strcmp(v[3], "box");
  int R = atoi(v[4]), A = atoi(v[5]), B = atoi(v[6]), drop = box ? 0 : B;
  mt19937_64 g(box ? 1 : A), gd(99);
  f = fopen(v[2], "rb");
  F r;
  while (fread(&r, sizeof r, 1, f) == 1) {
    if (!r.z[6]) one.insert(key(r.z[0], r.z[1], r.z[2], r.z[3]));
    else if (!drop || gd() % drop) fam.push_back(r);
  }
  fclose(f);
  printf("settled: %zu single pairs, %zu families\n", one.size(), fam.size());
  auto isCore = [&](Q q) { for (Q c : core) if (c.x == q.x && c.y == q.y) return true; return false; };
  if (box) {
    for (auto& e : fam)
      for (int i = 0; i <= 2 * R + 2000; i++) {
        bool any = false;
        for (int j = 0; j <= (e.z[9] ? 2 * R + 2000 : 0); j++) {
          int p[4], big = 0;
          for (int k = 0; k < 4; k++) {
            p[k] = e.z[k] + (e.z[6] >> (k / 2) & 1 ? i * e.z[4 + k % 2] : 0) + (e.z[9] >> (k / 2) & 1 ? j * e.z[7 + k % 2] : 0);
            big = max(big, abs(p[k]));
          }
          if (big <= R) one.insert(key(p[0], p[1], p[2], p[3])), any = true;
          else if (j > 3 * R) break;
        }
        if (!any && i > 3 * R) break;
      }
    vector<Q> s;
    for (int y = -R; y <= R; y++) for (int x = -R; x <= R; x++) if (!isCore({x, y})) s.push_back({x, y});
    ll all = 0, both = 0, miss = 0, bad = 0, late = 0, c = 0;
    for (size_t i = 0; i < s.size(); i++)
      for (size_t j = i + 1; j < s.size(); j++) {
        if (c++ % B != A) continue;
        Out o = sim({s[i], s[j]}, 0);
        all++;
        bad += !o.ok;
        late = max(late, o.start);
        int a = (O + s[i].y) * W + O + s[i].x, d = (O + s[j].y) * W + O + s[j].x, k = 0;
        for (int p : o.order) k += p == a || p == d;
        if (k == 2) both++, miss += !one.count(key(s[i].x, s[i].y, s[j].x, s[j].y));
      }
    printf("box %d: pairs %lld, no highway %lld, latest start %lld; both squares read %lld, of these not settled %lld; left the board %lld\n", R, all, bad, late, both, miss, edge);
    return bad || miss;
  }
  Out base = sim({}, 300);
  ll look = 0, far = 0, miss = 0, bad = 0, firsts = 0;
  for (int i = 0; i < R; i++) {
    size_t e = i % 2 ? g() % base.order.size() : base.order.size() - 1 - g() % 6600;
    Q a = {base.order[e] % W - O, base.order[e] / W - O};
    if (isCore(a)) continue;
    Out o = sim({a}, 200);
    bad += !o.ok;
    firsts++;
    size_t k = 0;
    int pa = base.order[e];
    while (k < o.order.size() && o.order[k] != pa) k++;
    if (k == o.order.size()) { printf("first square not read\n"); return 1; }
    for (int t = 0; t < 400 && k + 1 < o.order.size(); t++) {
      size_t m = k + 1 + g() % (o.order.size() - k - 1);
      Q c = {o.order[m] % W - O, o.order[m] / W - O};
      if (isCore(c)) continue;
      look++;
      bool w = max({abs(a.x), abs(a.y), abs(c.x), abs(c.y)}) > 200;
      far += w;
      bool ok = one.count(key(a.x, a.y, c.x, c.y));
      for (size_t h = 0; h < fam.size() && !ok; h++) ok = in(fam[h], a, c);
      miss += !ok;
      if (t < 5) bad += !sim({a, c}, 0).ok;
    }
  }
  printf("far: first squares %lld, pairs looked up %lld (%lld beyond 200), not settled %lld, no highway %lld; left the board %lld\n", firsts, look, far, miss, bad, edge);
  return drop ? 0 : bad || miss;
}
