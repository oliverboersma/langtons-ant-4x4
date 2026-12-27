import re,sys,glob,os
J=int(sys.argv[2]);d=sys.argv[1];tot=[0]*4;fk=[0]*3;mx=[0]*3;mb=per=unread=runs=0;jobc=set();taken=0;fixed=set();miss=[];mv=0.0;two=[0]*3;bound=set();dl=[0]*4;close=[]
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
    m=re.search(r"delay at most (\d+) R \+ (\d+): sets (\d+), families (\d+), split (\d+), exact runs (\d+); closest: (-?\d+) at R = (\d+), that is -?\d+:(.*)",t)
    if m:
        bound.add((int(m[1]),int(m[2])));dl=[x+int(y) for x,y in zip(dl,m.groups()[2:6])]
        if int(m[6]): close.append((int(m[7])-int(m[1])*int(m[8])-int(m[2]),int(m[7]),int(m[8]),m[9].strip()))
    else: bound.add("job %d didn't check the delay"%j)
    mv+=float(re.search(r"with crossings\), moves (\S+)",t)[1])+float(re.search(r"runs \d+; moves (\S+)",t)[1])
print("jobs present",J-len(miss),"missing",miss[:10]);print("units: total",jobc,"handled",taken,"-> each unit exactly once:",len(jobc)==1 and taken==next(iter(jobc)))
print("empty and one-square levels identical in all jobs:",len(fixed)==1);[print("  ",x) for x in (fixed.pop() if fixed else [])]
print("two squares: single sets, one-distance, two-distance",two)
print("three squares: single sets",tot[0]+fk[0],"one-distance",tot[1]+fk[1]+fk[2],"two-distance",tot[2],"three-distance",tot[3]);print("largest start",mx,mb,"largest period",per,"unread",unread,"moves %.3g"%mv)
print("delay at most, slope and constant, the same in all jobs:",len(bound)==1,sorted(map(str,bound))[:3]);print("delay checked for: sets %d, families %d (split %d); exact runs %d"%tuple(dl))
for x in sorted(close)[-3:]: print("   closest: start %d at R = %d, that is %d from the bound: %s"%(x[1],x[2],x[0],x[3]))
