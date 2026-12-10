/* Exhaustive sweep: every configuration in which the ant and all black cells
 * lie in one 4x4 square (ant heading north; the other headings follow by
 * rotation symmetry).  For each of the 16 ant positions in the square and each
 * of the 2^16 colourings, simulate until the period-104 highway certificate of
 * PROOF.md section 2 holds, and record the certificate time.
 *
 * Coordinates here: x right, y UP, heading 0=N(0,+1) 1=E 2=S 3=W, right = d+1.
 * Certificate attempts happen at T = 0, 104, 208, ... on the real trajectory:
 * after simulating [T, T+104) we know the visited cells and the flip parity of
 * every cell, which is all (C1)/(C2) need.
 *
 * Usage: ./sweep <ant_index 0..15> [maxsteps]   -> one line per mask on stdout:
 *        mask T vx vy blackAtT minx maxx miny maxy wordShift onset
 * onset = least n0 with S_(n+104) = S_n + v (position and heading) for all n >= n0.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>

#define W 4096
#define OFF (W / 2)
#define P 104
static uint8_t grid[W * W], par[W * W], touchedMark[W * W];
static int32_t *touched; static int ntouched, captouched;
static const int DX[4] = {0, 1, 0, -1}, DY[4] = {1, 0, -1, 0};
static uint8_t stdWord[P]; static int haveStd = 0;
#define HMAX 2200000
static int32_t hx[HMAX], hy[HMAX]; static uint8_t hd[HMAX];
static long lastOnset;

static inline int idx(int x, int y) { return (y + OFF) * W + (x + OFF); }
static inline void touch(int i) {
    if (!touchedMark[i]) {
        touchedMark[i] = 1;
        if (ntouched == captouched) { captouched = captouched ? 2 * captouched : 4096;
            touched = realloc(touched, captouched * sizeof *touched); }
        touched[ntouched++] = i;
    }
}
static void reset(void) {
    for (int k = 0; k < ntouched; k++) { grid[touched[k]] = 0; touchedMark[touched[k]] = 0; }
    ntouched = 0;
}

/* returns certificate time T or -1; fills outputs */
static long runcase(int ax, int ay, unsigned mask, long maxsteps, int *vx, int *vy,
                    int *blackT, int bbox[4], int *shift) {
    int x = 0, y = 0, d = 0, black = 0;
    for (int j = 0; j < 4; j++) for (int i = 0; i < 4; i++)
        if (mask >> (j * 4 + i) & 1) { int c = idx(i - ax, j - ay); grid[c] = 1; touch(c); black++; }
    bbox[0] = bbox[1] = bbox[2] = bbox[3] = 0;
    int vis[P], visx[P], visy[P]; uint8_t reads[P];
    hx[0] = 0; hy[0] = 0; hd[0] = 0;
    for (long T = 0; T + P <= maxsteps; T += P) {
        int x0 = x, y0 = y, d0 = d, blackAtT = black;
        for (int k = 0; k < P; k++) {
            int c = idx(x, y);
            vis[k] = c; visx[k] = x; visy[k] = y; reads[k] = grid[c];
            par[c] ^= 1;
            if (grid[c]) { d = (d + 3) & 3; grid[c] = 0; black--; }
            else { d = (d + 1) & 3; grid[c] = 1; black++; touch(c); }
            x += DX[d]; y += DY[d];
            hx[T + k + 1] = x; hy[T + k + 1] = y; hd[T + k + 1] = d;
            if (x < bbox[0]) bbox[0] = x; if (x > bbox[1]) bbox[1] = x;
            if (y < bbox[2]) bbox[2] = y; if (y > bbox[3]) bbox[3] = y;
            if (x <= -OFF + 2 || x >= OFF - 3 || y <= -OFF + 2 || y >= OFF - 3) {
                fprintf(stderr, "out of grid: ant %d mask %u\n", ax, mask); exit(2); }
        }
        int ok = 0;
        int v1 = x - x0, v2 = y - y0;
        if (d == d0 && (v1 || v2)) {
            long L = 1L << 60;
            for (int k = 0; k < P; k++) { long f = (long)visx[k] * v1 + (long)visy[k] * v2; if (f < L) L = f; }
            long fv = (long)v1 * v1 + (long)v2 * v2;
            ok = 1;
            /* (C2): for all cells q with f(q) >= L + fv:  after(q) == before(q - v).
               before(c) = after(c) ^ par(c).  Only touched cells can be black. */
            for (int k = 0; k < ntouched && ok; k++) {
                int c = touched[k];
                int cx = c % W - OFF, cy = c / W - OFF;
                long f = (long)cx * v1 + (long)cy * v2;
                int before_c = grid[c] ^ par[c];
                /* q = c (after side) */
                if (f >= L + fv) {
                    int p = idx(cx - v1, cy - v2);
                    int before_p = grid[p] ^ par[p];
                    if (grid[c] != before_p) ok = 0;
                }
                /* p = c (before side): q = c + v */
                if (ok && f >= L && before_c) {
                    int q = idx(cx + v1, cy + v2);
                    if (!grid[q]) ok = 0;
                }
            }
        }
        for (int k = 0; k < P; k++) par[vis[k]] = 0;
        if (ok) {
            *vx = v1; *vy = v2; *blackT = blackAtT;
            long n0 = T;
            while (n0 > 0 && hx[n0 - 1 + P] == hx[n0 - 1] + v1 && hy[n0 - 1 + P] == hy[n0 - 1] + v2
                   && hd[n0 - 1 + P] == hd[n0 - 1]) n0--;
            lastOnset = n0;
            if (!haveStd) { memcpy(stdWord, reads, P); haveStd = 1; }
            *shift = -1;
            for (int s = 0; s < P && *shift < 0; s++) {
                int eq = 1;
                for (int k = 0; k < P && eq; k++) if (reads[k] != stdWord[(k + s) % P]) eq = 0;
                if (eq) *shift = s;
            }
            return T;
        }
    }
    return -1;
}

int main(int argc, char **argv) {
    int a = atoi(argv[1]);
    long maxsteps = argc > 2 ? atol(argv[2]) : 2000000;
    int ax = a % 4, ay = a / 4;
    /* reference word: the blank grid, with the same ant position (any works) */
    { int vx, vy, b, bb[4], s; if (runcase(ax, ay, 0, maxsteps, &vx, &vy, &b, bb, &s) < 0) return 3; reset(); }
    for (unsigned mask = 0; mask < 65536; mask++) {
        int vx = 0, vy = 0, b = 0, bb[4], s = -1;
        long T = runcase(ax, ay, mask, maxsteps, &vx, &vy, &b, bb, &s);
        printf("%u %ld %d %d %d %d %d %d %d %d %ld\n", mask, T, vx, vy, b, bb[0], bb[1], bb[2], bb[3], s, lastOnset);
        reset();
    }
    return 0;
}
