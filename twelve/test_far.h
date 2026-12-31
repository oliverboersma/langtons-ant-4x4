// Test of the coverage at large distances, for three extra squares, compiled into two_more.cpp with -DTEST_FAR. It is the test of ../three-far.
// Environment: DD (0, 1 or 2: pairs, or families of pairs with one or two free distances), LIM (stop after about this
// many seconds), DROP (a control: forget about one in DROP families; then sets must be missing).
// For each family of pairs: let the program settle all third squares. Then walk six random pairs of the family with a plain
// simulation. Every square read for the first time after both black squares is a possible third square; look each of these
// sets up among the families that the program settled.
#include <ctime>
#include <unordered_set>
static void discharge(const Fam& F);
static u64 farUnits, farPairs, farSets, farBeyond, farMissing, farDropped, farSeed;
static u64 farRnd() {
  farSeed ^= farSeed << 13;
  farSeed ^= farSeed >> 7;
  farSeed ^= farSeed << 17;
  return farSeed;
}
static int size_(P a) { return max(abs(a.x), abs(a.y)); }
/* all third squares that the settled families have for the pair a, c: single squares, and rays p + k * u, k >= 0 */
static void thirds(P a, P c, unordered_set<u64>& single, vector<pair<P, P>>& rays) {
  for (auto& E : covered) {
    int m[3] = {0, 0, 0};
    auto rec = [&](auto&& self, int i) -> void {
      if (i == E.d) {
        P p = at(E, 0, m), q = at(E, 1, m);
        if (p.x != a.x || p.y != a.y || q.x != c.x || q.y != c.y) return;
        int fr = -1;
        for (int k = 0; k < E.d; k++)
          if (!(E.mv[k] & 3)) {
            if (fr >= 0) die("two distances for the third square alone");
            fr = k;
          }
        P z = at(E, 2, m);
        if (fr < 0) single.insert((u64)(unsigned)z.x << 32 | (unsigned)z.y);
        else rays.push_back({z, E.u[fr]});
        return;
      }
      m[i] = 0;
      if (!(E.mv[i] & 3)) return self(self, i + 1);
      /* distance i moves square j of the pair along one diagonal: solve for m[i], or try all values if a later distance
         moves the same square along the same diagonal */
      int j = E.mv[i] & 1 ? 0 : 1, ax = E.u[i].x == E.u[i].y ? 1 : -1;
      P g = j ? c : a;
      int D = g.x + ax * g.y - E.c[j].x - ax * E.c[j].y, U = E.u[i].x + ax * E.u[i].y;
      bool last = true;
      for (int k = 0; k < E.d; k++)
        if (k != i && (E.mv[k] >> j & 1) && (E.u[k].x == E.u[k].y) == (ax == 1)) {
          if (k < i) D -= m[k] * (E.u[k].x + ax * E.u[k].y);
          else last = false;
        }
      if (last) {
        if (D % U || D / U < 0) return;
        m[i] = D / U;
        self(self, i + 1);
      } else
        for (; m[i] <= 1200 && (long)m[i] * abs(U) <= abs(D); m[i]++) self(self, i + 1);
      m[i] = 0;
    };
    rec(rec, 0);
  }
}
/* plain simulation until the turns have repeated every 104 moves for 200 periods, or the board ends */
static vector<P> newSquares(P a, P c) {
  static vector<u8> b(isfx, isfx + W * W), seen(W * W, 0);
  vector<P> res;
  vector<int> touched;
  vector<u8> turn;
  int x = O, y = O, h = 0, left = 2;
  long same = 0;
  int pa = (O + a.y) * W + O + a.x, pc = (O + c.y) * W + O + c.x;
  b[pa] = b[pc] = 1;
  while (same < 104 * 200 && x >= 5 && y >= 5 && x <= W - 5 && y <= W - 5) {
    int p = y * W + x, k = b[p];
    if (!seen[p]) {
      seen[p] = 1;
      touched.push_back(p);
      if (p == pa || p == pc) left--;
      else if (!left && !k) res.push_back({x - O, y - O});
    }
    h = (h + 1 + 2 * k) & 3;
    b[p] = k ^ 1;
    turn.push_back(k);
    size_t t = turn.size();
    same = !left && t > 104 && turn[t - 1] == turn[t - 105] ? same + 1 : 0;
    x += DX[h];
    y += DY[h];
  }
  for (int p : touched) b[p] = isfx[p], seen[p] = 0;
  b[pa] = b[pc] = 0;
  return res;
}
static void testFar(const Fam& F) {
  static time_t t0 = time(0);
  static int LIM = getenv("LIM") ? atoi(getenv("LIM")) : 60, DD = getenv("DD") ? atoi(getenv("DD")) : 1,
             DROP = getenv("DROP") ? atoi(getenv("DROP")) : 0;
  if (F.d != DD || time(0) - t0 > LIM) return;
  if (!farSeed) farSeed = 88172645463325252ull + JOB * 977;
  farUnits++;
  covered.clear();
  discharge(F);
  if (DROP) {
    vector<Fam> k;
    for (auto& E : covered)
      if (E.d && farRnd() % DROP == 0) farDropped++;
      else k.push_back(E);
    covered.swap(k);
  }
  for (int rep = 0; rep < (F.d ? 6 : 1); rep++) {
    int n[3] = {0, 0, 0}, tries = 0;
    P a, c;
    do {
      for (int i = 0; i < F.d; i++) n[i] = farRnd() % (farRnd() % 3 ? 500 : 40);
      a = at(F, 0, n);
      c = at(F, 1, n);
      if (++tries > 1000) return;
    } while (max(size_(a), size_(c)) > 1100);
    unordered_set<u64> single;
    vector<pair<P, P>> rays;
    thirds(a, c, single, rays);
    farPairs++;
    int shown = 0;
    for (P q : newSquares(a, c)) {
      farSets++;
      farBeyond += max(max(size_(a), size_(c)), size_(q)) > 200;
      bool ok = single.count((u64)(unsigned)q.x << 32 | (unsigned)q.y);
      for (size_t i = 0; i < rays.size() && !ok; i++) {
        P e = rays[i].first, u = rays[i].second;
        int k = (q.x - e.x) / u.x;
        ok = k >= 0 && k * u.x == q.x - e.x && k * u.y == q.y - e.y;
      }
      if (ok) continue;
      farMissing++;
      if (!shown++ && !DROP) printf("MISSING (%d,%d) (%d,%d) (%d,%d)\n", a.x, a.y, c.x, c.y, q.x, q.y);
    }
  }
}
