"""Write the two small check programs that box5/README.md and near/README.md describe.

  python3 make_extra_checks.py

near/one.c         near/near.c with larger tables, for single starts at any distance.
                   Reads lines "n x1 y1 ... xn yn", prints the exact onset T of each start.
box5/sweep_box5.c  sweep/sweep.c with a 5x5 box instead of 4x4.
                   Reads lines "ax ay mask", prints ax ay mask certificate_time exact_onset word_shift.

They are made from the checked-in sources, so the only differences are the ones below.
"""
import os

os.chdir(os.path.dirname(os.path.abspath(__file__)))


def edit(path, changes, main):
    with open(path) as f:
        s = f.read()
    for old, new in changes:
        assert s.count(old) == 1, (path, old)
        s = s.replace(old, new)
    return s[:s.index("int main(")] + main


one = edit("near/near.c",
           [("#define NPER 1100", "#define NPER 3400"), ("#define MAXC 40000", "#define MAXC 90000"),
            ("enum{Z=5200}", "enum{Z=9000}"), ("#define BW 4096", "#define BW 9216")],
           r'''/* stdin: "n x1 y1 ... xn yn" per line; prints the exact onset T of each start */
int main(void){reference();int c[16],n;while(scanf("%d",&n)==1){
  if(n<0||n>8)return 1;
  int r=0;for(int i=0;i<2*n;i++){if(scanf("%d",&c[i])!=1)return 1;if(abs(c[i])>r)r=abs(c[i]);}
  R=r;printf("%ld\n",exact(c,n));}}
''')
with open("near/one.c", "w") as f:
    f.write(one)

box5 = edit("sweep/sweep.c",
            [("for (int j = 0; j < 4; j++) for (int i = 0; i < 4; i++)\n        if (mask >> (j * 4 + i) & 1)",
              "for (int j = 0; j < 5; j++) for (int i = 0; i < 5; i++)\n        if (mask >> (j * 5 + i) & 1)")],
            r'''/* stdin: "ax ay mask" per line; prints ax ay mask certificate_time exact_onset word_shift */
int main(void) {
    int ax, ay; unsigned mask;
    while (scanf("%d %d %u", &ax, &ay, &mask) == 3) {
        int vx, vy, b, bb[4], s;
        long T = runcase(ax, ay, mask, 3000000, &vx, &vy, &b, bb, &s);
        printf("%d %d %u %ld %ld %d\n", ax, ay, mask, T, lastOnset, s);
        reset();
    }
    return 0;
}
''')
with open("box5/sweep_box5.c", "w") as f:
    f.write(box5)
print("wrote near/one.c and box5/sweep_box5.c")
