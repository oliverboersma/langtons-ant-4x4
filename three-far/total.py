import re,sys,glob,os
J=int(sys.argv[2]);d=sys.argv[1];tot=[0]*4;fk=[0]*3;mx=[0]*3;mb=per=unread=runs=0;jobc=set();taken=0;fixed=set();miss=[];mv=0.0;two=[0]*3
for j in range(J):
    f=f"{d}/{j}.txt"
    t=open(f).read() if os.path.exists(f) else ""
    if "largest period" not in t: miss.append(j);continue
    a=re.search(r"jobs (\d+) taken (\d+)",t);jobc.add(int(a[1]));taken+=int(a[2])
    fixed.add(tuple(re.findall(r"squares [01]: .*",t)));two=[x+int(y) for x,y in zip(two,re.search(r"squares 2: points (\d+), rays (\d+), planes (\d+)",t).groups())]
    m=re.search(r"squares 3: points (\d+), rays (\d+), planes (\d+), spaces (\d+); largest start (\d+) (\d+) (\d+)",t)
    tot=[x+int(y) for x,y in zip(tot,m.groups()[:4])];mx=[max(x,int(y)) for x,y in zip(mx,m.groups()[4:])]
    m=re.search(r"fork: points (\d+) rays (\d+) largest start (\d+)",t);fk[0]+=int(m[1]);fk[1]+=int(m[2]);mb=max(mb,int(m[3]))
    m=re.search(r"quick (\d+), slow (\d+)",t);fk[2]+=int(m[1]);per=max(per,int(re.search(r"largest period (\d+)",t)[1]))
    m=re.search(r"unread square: (\d+)",t);unread+=int(m[1]) if m else 0
    mv+=float(re.search(r"with crossings\), moves (\S+)",t)[1])+float(re.search(r"runs \d+; moves (\S+)",t)[1])
print("jobs present",J-len(miss),"missing",miss[:10]);print("units: total",jobc,"handled",taken,"-> each unit exactly once:",len(jobc)==1 and taken==next(iter(jobc)))
print("empty and one-square levels identical in all jobs:",len(fixed)==1);[print("  ",x) for x in (fixed.pop() if fixed else [])]
print("two squares: single sets, one-distance, two-distance",two)
print("three squares: single sets",tot[0]+fk[0],"one-distance",tot[1]+fk[1]+fk[2],"two-distance",tot[2],"three-distance",tot[3]);print("largest start",mx,mb,"largest period",per,"unread",unread,"moves %.3g"%mv)
