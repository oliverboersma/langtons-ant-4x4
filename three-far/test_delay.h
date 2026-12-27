// Test of the predicted delay, compiled into three_far.cpp with -DTEST_DELAY. Environment: SEED (a number).
// For a random part of the families, take a random member, simulate it alone, and compare its exact start with the
// prediction. A later start than predicted stops the program.
static u64 dtSeed;
static long dtAll, dtMany, dtExact;
static u64 dtRnd() {
  dtSeed = dtSeed * 6364136223846793005ull + 1442695040888963407ull;
  return dtSeed >> 40;
}
static void testDelay(const Fam& F, const P* run, long T, long last, long back, const long* dT) {
  if (!dtSeed) dtSeed = 12345 + (getenv("SEED") ? atoi(getenv("SEED")) : 0);
  if (F.d == 1 && dtRnd() % 6) return;
  long sharp = max(exactStart(run, F.n), last + 1) - back; /* with the exact start of the member that was run */
  int n[3] = {0, 0, 0};
  for (int i = 0; i < F.d; i++) {
    n[i] = dtRnd() % (F.d > 1 ? 25 : 80);
    T += n[i] * dT[i];
    sharp += n[i] * dT[i];
  }
  P c[3];
  for (int j = 0; j < F.n; j++) {
    c[j] = at(F, j, n);
    if (max(abs(c[j].x), abs(c[j].y)) > O - 900) return; /* too close to the edge of the board */
  }
  long e = exactStart(c, F.n);
  dtAll++;
  dtMany += F.d > 1;
  dtExact += e == sharp;
  if (e > sharp || e > T) {
    for (int j = 0; j < F.n; j++) printf(" (%d,%d)", c[j].x, c[j].y);
    die(" starts after %ld moves, predicted at most %ld", e, min(sharp, T));
  }
}
