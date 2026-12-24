"""Check the output of near.c: coverage, slowest starts, and (optionally) published maxima.

  python3 check.py - out/*.txt             coverage and slowest starts only
  python3 check.py entry.txt out/*.txt     also compare with a table "radius maximum ..."
"""
import sys,re
from math import comb
def load(fs):
    w=runs=steps=0;best={};K=R=None;js=set()
    for f in fs:
        for l in open(f):
            if l[0]=='R':
                d=dict(re.findall(r'(\w+)=(\S+)',l));K,R=int(d['K']),int(d['R']);js.add((int(d['jobs']),int(d['job'])));w+=int(d['hi'])*2**64+int(d['lo']);runs+=int(d['runs']);steps+=int(d['steps'])
            elif l[0]=='M':
                a=list(map(int,l[1:].split()));
                if a[1]>best.get(a[0],(-1,))[0]:best[a[0]]=(a[1],a[2:])
            else: print('!!',l)
    N=(2*R+1)**2;want=sum(comb(N,i) for i in range(K+1))
    print(f'K={K} R={R}: jobs {len(js)}/{next(iter(js))[0]}, runs {runs:,}, steps {steps:.3e}, sets covered {w:,} of {want:,} ->',w==want)
    return K,R,best
if __name__=='__main__':
    K,R,best=load(sys.argv[2:]); m=-1; table=[]
    for r in range(R+1):
        if best[r][0]>m: m=best[r][0]; table.append((r,m,best[r][1]))
    if sys.argv[1]!='-':
        ref={}
        for l in open(sys.argv[1]):
            a=l.split()
            if a: ref[int(a[0])]=int(a[1])
        cur=None;ok=bad=0;mm=-1;c=None
        for r in range(1,R+1):
            c=ref.get(r,c);mm=max(mm,best[r][0],best[0][0]);ok+=c==mm;bad+=c!=mm
            if c!=mm:print('radius',r,'published',c,'found',mm)
        print(f'published maxima matched at {ok} of {R} radii')
    for t in table:print(*t)
