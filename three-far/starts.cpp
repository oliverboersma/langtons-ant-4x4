// The record sets of Qunxing's formula J(R), run by a plain simulator that shares no code with three_far.cpp.
// For each step of J it takes one set of three black squares and works out the exact start of the highway: the first move
// from which the turns repeat every 104 moves. It stops when they have repeated for 104 (R + 200) moves.
// Then the same for nine members of the endless family. Written with Claude (Anthropic). MIT licence.
//   g++ -O2 -std=c++17 -o starts starts.cpp && ./starts
#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <vector>
using namespace std;
static const int SR[39] = {1,   2,   3,   4,    5,    6,    7,    8,    9,    10,   12,   16,   17,
                           20,  29,  34,  35,   39,   40,   85,   117,  178,  366,  374,  426,  474,
                           476, 1043, 1068, 1070, 1072, 1074, 1076, 1078, 1080, 1082, 1084, 1086, 1088};
static const long SE[39] = {41982,  49695,  85742,  117521, 161285, 173538, 185768, 191561, 219366, 237885,
                            271003, 284829, 313588, 357650, 370138, 388532, 394580, 408838, 452471, 513453,
                            522474, 761850, 766069, 852059, 866067, 903435, 970254, 974506, 975178, 976010,
                            976842, 977674, 978506, 979338, 980170, 981002, 981834, 982666, 983498};
static const int SETS[39][6] = { /* x y x y x y, x east, y north, the ant at (0,0) heading north */
    {1, 0, -1, 0, 1, -1},
    {0, 1, -2, -1, 2, 2},
    {-2, -1, 3, 2, -1, 3},
    {-1, 4, 2, -3, 3, -4},
    {4, -3, 5, 2, -5, 5},
    {1, -1, 6, 6, 6, -5},
    {7, 1, 6, 1, -7, 0},
    {-3, -2, -3, 0, 1, 8},
    {8, 9, -9, -5, -7, -4},
    {0, 8, -5, 8, -10, 9},
    {9, 10, 8, 12, -6, 10},
    {-11, 2, -6, -10, -11, -16},
    {9, 10, 13, -5, -9, 17},
    {16, 8, -13, 4, -7, -20},
    {-1, 2, 13, 5, -2, 29},
    {-10, 14, 8, 30, -34, 28},
    {7, 7, 18, -35, 28, 35},
    {7, 7, 14, -39, -39, -1},
    {-29, -9, -38, 14, -40, 21},
    {-61, -42, -46, -36, -85, -14},
    {-105, -77, -97, -67, -117, -89},
    {-149, -130, -151, -141, -178, -119},
    {-223, -198, -366, -42, -201, 114},
    {-231, -206, -374, -50, -201, 114},
    {-283, -258, -426, -102, -206, 102},
    {-297, -272, -474, -82, -241, 142},
    {-299, -274, -476, -84, -243, 140},
    {-1043, -1024, -1022, -1033, -21, 38},
    {-925, -900, -1068, -744, -206, 102},
    {-927, -902, -1070, -746, -206, 102},
    {-929, -904, -1072, -748, -206, 102},
    {-931, -906, -1074, -750, -206, 102},
    {-933, -908, -1076, -752, -206, 102},
    {-935, -910, -1078, -754, -206, 102},
    {-937, -912, -1080, -756, -206, 102},
    {-939, -914, -1082, -758, -206, 102},
    {-941, -916, -1084, -760, -206, 102},
    {-943, -918, -1086, -762, -206, 102},
    {-945, -920, -1088, -764, -206, 102}};
static int bad;
static void test(const int* c) {
  enum { W = 16001, O = W / 2 };
  static vector<char> b((size_t)W * W);
  fill(b.begin(), b.end(), 0);
  int R = 0;
  for (int i = 0; i < 6; i += 2) {
    b[(size_t)(O + c[i + 1]) * W + O + c[i]] = 1;
    R = max(R, max(abs(c[i]), abs(c[i + 1])));
  }
  vector<char> turn;
  int x = O, y = O, dx = 0, dy = 1;
  long start = 0;
  for (long n = 0; n - start <= 104L * (R + 200); n++) {
    if (x < 1 || y < 1 || x >= W - 1 || y >= W - 1) { puts("board too small"); exit(1); }
    char& q = b[(size_t)y * W + x];
    int left = q, a = dx;
    q ^= 1;
    dx = left ? -dy : dy;
    dy = left ? a : -a;
    turn.push_back(left);
    if (n >= 104 && turn[n] != turn[n - 104]) start = n - 103;
    x += dx;
    y += dy;
  }
  long J = R >= 1089 ? 504386 + 33580L * ((R - 399) / 46) : SE[upper_bound(SR, SR + 39, R) - SR - 1];
  bad += start != J;
  printf("R %4d  start %7ld  J(R) %7ld%s\n", R, start, J, start == J ? "" : "  DIFFERENT");
}
int main() {
  for (auto& c : SETS) test(c);
  puts("endless family");
  for (int n : {-1, 0, 1, 2, 3, 8, 15, 31, 45}) {
    int s = -46 * n, c[6] = {s - 1089, s - 1070, s - 1068, s - 1079, -21, 38};
    test(c);
  }
  printf("different: %d\n", bad);
  return bad != 0;
}
