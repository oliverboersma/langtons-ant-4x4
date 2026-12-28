import re,sys,glob,os
J=int(sys.argv[2]);d=sys.argv[1];tot=[0]*4;fk=[0]*3;mx=[0]*3;mb=per=unread=runs=0;jobc=set();taken=0;fixed=set();miss=[];mv=0.0;two=[0]*3;unchecked=[];dl=[0]*4;hit=set();tail=set();small=[0]*2
for j in range(J):
    f=f"{d}/{j}.txt"
    t=open(f).read() if os.path.exists(f) else ""
    if "largest period" not in t: miss.append(j);continue
    a=re.search(r"jobs (\d+) taken (\d+)",t);jobc.add(int(a[1]));taken+=int(a[2])
    fixed.add(tuple(re.findall(r"squares [01]: .*",t)));small=[x+y for x,y in zip(small,map(sum,zip(*[(int(p),int(q)) for p,q in re.findall(r"squares [01]: points (\d+), rays (\d+)",t)])))];two=[x+int(y) for x,y in zip(two,re.search(r"squares 2: points (\d+), rays (\d+), planes (\d+)",t).groups())]
    m=re.search(r"squares 3: points (\d+), rays (\d+), planes (\d+), spaces (\d+); largest start (\d+) (\d+) (\d+)",t)
    tot=[x+int(y) for x,y in zip(tot,m.groups()[:4])];mx=[max(x,int(y)) for x,y in zip(mx,m.groups()[4:])]
    m=re.search(r"fork: points (\d+) rays (\d+) largest start (\d+)",t);fk[0]+=int(m[1]);fk[1]+=int(m[2]);mb=max(mb,int(m[3]))
    m=re.search(r"quick (\d+), slow (\d+)",t);fk[2]+=int(m[1]);per=max(per,int(re.search(r"largest period (\d+)",t)[1]))
    m=re.search(r"unread square: (\d+)",t);unread+=int(m[1]) if m else 0
    m=re.search(r"delay at most J\(R\): sets (\d+), families (\d+), split (\d+), exact runs (\d+); steps reached:([ \d]*); tail:(.*)",t)
    if m: dl=[x+int(y) for x,y in zip(dl,m.groups()[:4])];hit|=set(map(int,m[5].split()));tail|=set(m[6].split())
    else: unchecked.append(j)
    mv+=float(re.search(r"with crossings\), moves (\S+)",t)[1])+float(re.search(r"runs \d+; moves (\S+)",t)[1])
print("jobs present",J-len(miss),"missing",miss[:10]);print("units: total",jobc,"handled",taken,"-> each unit exactly once:",len(jobc)==1 and taken==next(iter(jobc)))
print("empty and one-square levels identical in all jobs:",len(fixed)==1);[print("  ",x) for x in (fixed.pop() if fixed else [])]
print("two squares: single sets, one-distance, two-distance",two)
print("three squares: single sets",tot[0]+fk[0],"one-distance",tot[1]+fk[1]+fk[2],"two-distance",tot[2],"three-distance",tot[3]);print("largest start",mx,mb,"largest period",per,"unread",unread,"moves %.3g"%mv)
print("jobs that did not check the delay:",unchecked);print("delay compared with J(R): sets %d, families %d (split %d); exact runs %d"%tuple(dl))
# each time a member is split off a family, that adds at most one set check. So equality means that none is missing
print("every settled set and family had its delay checked:",dl[0]==tot[0]+fk[0]+two[0]+small[0]+dl[2] and dl[1]==tot[1]+fk[1]+fk[2]+tot[2]+tot[3]+two[1]+two[2]+small[1])
steps=[0,1,2,3,4,5,6,7,8,9,10,12,16,17,20,29,34,35,39,40,85,117,178,366,374,426,474,476,1043]+list(range(1068,1089,2))
print("steps of J below R = 1089 reached: %d of %d, not reached:"%(len(hit),len(steps)),sorted(set(steps)-hit));print("tail, k + m n means R = 399 + 46 (k + m n) for all n:",*sorted(tail),"-> all steps from R = 1089 on:","15+1n" in tail)
