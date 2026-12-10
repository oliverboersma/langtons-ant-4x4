/* Independent re-implementation of the blank-grid computation in highway_proof.py:
 * flat array instead of a hash set, written separately. It reproduces the states,
 * black-cell counts and the certificate check (C1)+(C2) at T = 10414, P = 104.
 * Build: gcc -O2 -o crosscheck crosscheck.c && ./crosscheck
 */
#include <stdio.h>
#include <string.h>

#define W 400                       /* grid is W x W, origin at the centre */
#define OFF (W / 2)
static unsigned char g[W][W], g0[W][W];
static const int DX[4] = {0, 1, 0, -1}, DY[4] = {-1, 0, 1, 0};

static int x, y, d;                 /* ant state; y grows downward, 0 = up */

static void step(void) {
    unsigned char *c = &g[y + OFF][x + OFF];
    d = *c ? (d + 3) % 4 : (d + 1) % 4;
    *c ^= 1;
    x += DX[d]; y += DY[d];
}
static int count(unsigned char a[W][W]) {
    int n = 0;
    for (int i = 0; i < W; i++) for (int j = 0; j < W; j++) n += a[i][j];
    return n;
}

int main(void) {
    const int T = 10414, P = 104;
    long n = 0;
    for (; n < 9976; n++) step();
    printf("after %ld moves: ant (%d,%d) d=%d black=%d\n", n, x, y, d, count(g));
    step(); n++;
    printf("after %ld moves: ant (%d,%d) d=%d black=%d\n", n, x, y, d, count(g));
    for (; n < T; n++) step();
    printf("after %ld moves: ant (%d,%d) d=%d black=%d\n", n, x, y, d, count(g));

    /* certificate at T */
    memcpy(g0, g, sizeof g);
    int x0 = x, y0 = y, d0 = d, L = 1 << 30;
    for (int k = 0; k < P; k++) { step(); n++; }   /* v is known only afterwards */
    int vx = x - x0, vy = y - y0;
    printf("after %ld moves: ant (%d,%d) d=%d black=%d  v=(%d,%d) heading same: %s\n",
           n, x, y, d, count(g), vx, vy, d == d0 ? "yes" : "NO");

    /* replay the period on a scratch copy to get L = min <c,v> over visited cells */
    {
        static unsigned char s[W][W];
        memcpy(s, g0, sizeof s);
        int sx = x0, sy = y0, sd = d0;
        for (int k = 0; k < P; k++) {
            int f = sx * vx + sy * vy;
            if (f < L) L = f;
            unsigned char *c = &s[sy + OFF][sx + OFF];
            sd = *c ? (sd + 3) % 4 : (sd + 1) % 4;
            *c ^= 1; sx += DX[sd]; sy += DY[sd];
        }
    }
    int fv = vx * vx + vy * vy, mismatches = 0, inH0 = 0;
    /* (C2): for every cell c with <c,v> >= L+fv:  black_after(c) == black_before(c - v) */
    for (int i = 0; i < W; i++) for (int j = 0; j < W; j++) {
        int cx = j - OFF, cy = i - OFF;
        if (cx * vx + cy * vy < L + fv) continue;
        int px = cx - vx, py = cy - vy;
        int before = (px + OFF >= 0 && px + OFF < W && py + OFF >= 0 && py + OFF < W)
                     ? g0[py + OFF][px + OFF] : 0;
        if (before != g[i][j]) mismatches++;
        inH0 += before;
    }
    printf("L=%d fv=%d black cells in H0 at T: %d, (C2) mismatches: %d\n", L, fv, inH0, mismatches);
    /* the grid must be big enough that nothing fell off the edge */
    printf("ant stayed inside the array: %s\n",
           (x + OFF > 2 && x + OFF < W - 3 && y + OFF > 2 && y + OFF < W - 3) ? "yes" : "NO");
    return 0;
}
