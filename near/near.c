/* Every start with at most K black squares, all within R of the ant (max norm),
 * ant at the origin facing north: proves that each one reaches the period-104
 * highway, and finds the exact slowest start for each radius.
 *
 * TREE OF FIRST CONTACTS. Unread squares of the box count as undecided. When the
 * ant reads one for the first time, it is white (go on) or black (a "contact",
 * a new node with one more black square). After K contacts the rest is white.
 * COVERAGE. A run with j < K contacts that ends with u unread box squares stands
 * for all sets that add at most K-j of those u squares. The weights must add up
 * to the number of subsets of the box with at most K squares.
 * CERTIFICATE. As in box5/sweep_exit.c: the state agrees with a phase of the
 * proved blank-grid highway on every square the ant will still read.
 *
 * Usage: near K R jobs job
 * Coordinates: x east, y north; heading 0 N, 1 E, 2 S, 3 W; white: right. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
typedef uint64_t u64; typedef uint8_t u8;
#define W 512
#define BW 4096
#define L 4
#define BL 104
static const int DX[4]={0,1,0,-1},DY[4]={1,0,-1,0};
static int K,R; static u64 jobs,job,node2;
/* ---------- the reference highway ---------- */
#define NPER 1100
#define MAXC 40000
static short rx[104][MAXC],ry[104][MAXC];static u8 rc[104][MAXC];static int rend[104][NPER+1];
static u64 rword[104];static int rdx[104],rdy[104],reach;static short htab[4096];
static inline unsigned H(u64 w){return (unsigned)((w*0x9E3779B97F4A7C15ull)>>52);}
static void rot(int h,int a,int b,int*x,int*y){switch(h){case 0:*x=a;*y=b;break;case 1:*x=-b;*y=a;break;case 2:*x=-a;*y=-b;break;default:*x=b;*y=-a;}}
static void reference(void){
  enum{Z=5200};u8*b=calloc(Z*Z,1),*b2=malloc(Z*Z),*seen=malloc(Z*Z);int x=Z-1500,y=Z-1500,h=0;u64 w=0;
  for(int t=0;t<10400;t++){int c=b[y*Z+x];h=(h+1+2*c)&3;b[y*Z+x]=c^1;w=w<<1|c;x+=DX[h];y+=DY[h];}
  memset(htab,-1,sizeof htab);
  for(int j=0;j<104;j++){memcpy(b2,b,Z*Z);memset(seen,0,Z*Z);int X=x,Y=y,D=h,n=0;rword[j]=w;
    for(int k=0;k<NPER;k++){int X1=X,Y1=Y;
      for(int s=0;s<104;s++){u8*q=b2+Y*Z+X;
        if(!seen[Y*Z+X]){seen[Y*Z+X]=1;int a,c;rot(h,X-x,Y-y,&a,&c);if(n>=MAXC)abort();rx[j][n]=a;ry[j][n]=c;rc[j][n++]=*q;if(k>20&&*q)abort();}
        int c=*q;D=(D+1+2*c)&3;*q=c^1;X+=DX[D];Y+=DY[D];int r=abs(X-X1)>abs(Y-Y1)?abs(X-X1):abs(Y-Y1);if(r>reach)reach=r;}
      rend[j][k+1]=n;if(abs(X-X1)!=2||abs(Y-Y1)!=2||D!=h)abort();
      if(!k)rot(h,X-X1,Y-Y1,&rdx[j],&rdy[j]);}
    unsigned q=H(w);while(htab[q]>=0)q=(q+1)&4095;htab[q]=j;
    int c=b[y*Z+x];h=(h+1+2*c)&3;b[y*Z+x]=c^1;w=w<<1|c;x+=DX[h];y+=DY[h];}
  free(b);free(b2);free(seen);}
/* x0..y1 bound every touched square. strict=0: squares marked 2 are known to be white */
static int certify(const u8*g,int w,int x,int y,int h,u64 hist,int x0,int x1,int y0,int y1,int strict){
  unsigned q=H(hist);int j;for(;;q=(q+1)&4095){j=htab[q];if(j<0)return 0;if(rword[j]==hist)break;}
  int ex,ey,fx,fy;switch(h){case 0:ex=1;ey=0;fx=0;fy=1;break;case 1:ex=0;ey=-1;fx=1;fy=0;break;case 2:ex=-1;ey=0;fx=0;fy=-1;break;default:ex=0;ey=1;fx=-1;fy=0;}
  int px=ex+ey*w,py=fx+fy*w,vx=ex*rdx[j]+fx*rdy[j],vy=ey*rdx[j]+fy*rdy[j];
  int ax=vx>0?x1-x:x-x0,ay=vy>0?y1-y:y-y0,m=ax<ay?ax:ay,k=(m>0?m:0)/2+reach/2+3;if(k>NPER)abort();
  int n=rend[j][k];const u8*o=g+y*w+x;u8 mask=strict?255:1;
  for(int i=0;i<n;i++)if((o[rx[j][i]*px+ry[j][i]*py]&mask)!=rc[j][i])return 0;return 1;}
/* ---------- results ---------- */
static u64 leaves,steps,slow; static unsigned __int128 weight; static long best[256]; static int bestc[256][16],bestn[256];
static u8*big;
/* exact onset from scratch on a large grid; also certifies */
static long exact(const int*c,int n){static int*tr;static u8*hd;static long cap;if(!big)big=calloc((size_t)BW*BW,1);
  int O=BW/2;for(int i=0;i<n;i++)big[(size_t)(O+c[2*i+1])*BW+O+c[2*i]]=1;
  int x=O,y=O,h=0,x0=O-R,x1=O+R,y0=O-R,y1=O+R;u64 w=0;long t=0,done=-1;
  for(;;t++){if(t+1>=cap){cap=cap?cap*2:1<<20;tr=realloc(tr,cap*8);hd=realloc(hd,cap);}
    tr[2*t]=x;tr[2*t+1]=y;hd[t]=h;if(done>=0&&t==done+104)break;
    if(done<0&&t%104==0&&t>=104&&certify(big,BW,x,y,h,w,x0,x1,y0,y1,1))done=t;
    u8*q=big+(size_t)y*BW+x;int d=*q;h=(h+1+2*d)&3;*q=d^1;w=w<<1|d;
    if(x<x0)x0=x;if(x>x1)x1=x;if(y<y0)y0=y;if(y>y1)y1=y;x+=DX[h];y+=DY[h];
    if(x<100||y<100||x>BW-100||y>BW-100||t>50000000){printf("UNRESOLVED\n");exit(5);}}
  for(int Y=y0;Y<=y1+1;Y++)memset(big+(size_t)Y*BW+x0,0,x1-x0+2);
  int vx=tr[2*t]-tr[2*done],vy=tr[2*t+1]-tr[2*done+1];long n0=done;
  while(n0>0&&tr[2*(n0+103)]-tr[2*(n0-1)]==vx&&tr[2*(n0+103)+1]-tr[2*(n0-1)+1]==vy&&hd[n0+103]==hd[n0-1])n0--;return n0;}
static void result(const int*c,int n,long t){int r=0;for(int i=0;i<2*n;i++)if(abs(c[i])>r)r=abs(c[i]);leaves++;
  if(t>best[r]){long e=exact(c,n);if(e>best[r]){best[r]=e;bestn[r]=n;memcpy(bestc[r],c,8*n);}}}
/* ---------- leaves: L boards advanced together ---------- */
typedef struct{u8*g,*p,*pp;int h,ph,on;long t;int x0,x1,y0,y1;int c[16],n;}Lane; static Lane la[L]; static const int ST[4]={W,1,-W,-1};
static int nfree=L;
static void clear(Lane*l){for(int Y=l->y0;Y<=l->y1;Y++)memset(l->g+Y*W+l->x0,0,l->x1-l->x0+1);l->on=0;nfree++;}
static inline void grow(Lane*l,int m){int o=l->p-l->g,x=o%W,y=o/W;if(x-m<l->x0)l->x0=x-m;if(x+m>l->x1)l->x1=x+m;if(y-m<l->y0)l->y0=y-m;if(y+m>l->y1)l->y1=y+m;}
static inline int edge(Lane*l){int o=l->p-l->g,x=o%W,y=o/W;return x<BL+4||y<BL+4||x>W-BL-5||y>W-BL-5;}
static void after(Lane*l){long d=l->p-l->pp;l->t+=BL;grow(l,BL/2);
  if(edge(l)){slow++;clear(l);result(l->c,l->n,1L<<60);return;}
  if((d==2*W+2||d==2*W-2||d==-2*W+2||d==-2*W-2)&&l->h==l->ph){u64 w=0;u8*p=l->p;int h=l->h;
    for(int i=0;i<64;i++){int c=*p&1;h=(h+1+2*c)&3;*p=c^1;w=w<<1|c;p+=ST[h];}l->p=p;l->h=h;l->t+=64;steps+=64;grow(l,BL/2);
    int o=p-l->g;if(certify(l->g,W,o%W,o/W,h,w,l->x0,l->x1,l->y0,l->y1,0)){clear(l);result(l->c,l->n,l->t);return;}
    if(edge(l)){slow++;clear(l);result(l->c,l->n,1L<<60);return;}}
  l->pp=l->p;l->ph=l->h;}
static void pump(void){
#define V(i) u8*p##i=la[i].p;int h##i=la[i].h;
#define S(i) {int c=*p##i&1;h##i=(h##i+1+2*c)&3;*p##i=c^1;p##i+=ST[h##i];}
#define E(i) la[i].p=p##i;la[i].h=h##i;
  V(0)V(1)V(2)V(3) for(int s=0;s<BL;s++){S(0)S(1)S(2)S(3)} E(0)E(1)E(2)E(3) steps+=L*BL;
  for(int i=0;i<L;i++)after(&la[i]);}
static void drain(void){for(int i=0;i<L;i++)while(la[i].on){Lane*l=&la[i];for(int s=0;s<BL;s++){int c=*l->p&1;l->h=(l->h+1+2*c)&3;*l->p=c^1;l->p+=ST[l->h];}steps+=BL;after(l);}}
/* ---------- inner nodes ---------- */
static u8*G[16]; 
static unsigned __int128 choose_upto(int u,int m){unsigned __int128 s=0,b=1;for(int i=0;i<=m;i++){s+=b;b=b*(u-i)/(i+1);}return s;}
typedef struct{int x,y,h;long t;u64 w;int x0,x1,y0,y1,un;int c[16],n;}Node;
static void copy(u8*d,const u8*s,int x0,int x1,int y0,int y1){for(int Y=y0;Y<=y1;Y++)memcpy(d+Y*W+x0,s+Y*W+x0,x1-x0+1);}
static void node(Node s){int lv=s.n;u8*g=G[lv];const int O=W/2;
  for(;;){u8*q=g+s.y*W+s.x;
    if(s.t%104==0&&s.t>=104&&certify(g,W,s.x,s.y,s.h,s.w,s.x0,s.x1,s.y0,s.y1,1)){
      if(jobs==1||lv>=2||job==0){weight+=choose_upto(s.un,K-lv);result(s.c,s.n,s.t);}break;}
    if(*q==2){s.un--;Node a=s;a.c[2*a.n]=s.x-O;a.c[2*a.n+1]=s.y-O;a.n++;
      a.h=(s.h+3)&3;a.w=s.w<<1|1;a.t++;int X=s.x,Y=s.y;a.x+=DX[a.h];a.y+=DY[a.h];
      if(X<a.x0)a.x0=X;if(X>a.x1)a.x1=X;if(Y<a.y0)a.y0=Y;if(Y>a.y1)a.y1=Y;
      int mine=1;if(a.n==2)mine=(node2++%jobs)==job;else if(a.n==1&&K==1)mine=job==0;
      if(!mine);
      else if(a.n<K){copy(G[a.n],g,a.x0,a.x1,a.y0,a.y1);G[a.n][Y*W+X]=0;node(a);}
      else{weight++;while(!nfree)pump();int i=0;while(la[i].on)i++;Lane*l=&la[i];
        l->x0=a.x0;l->x1=a.x1;l->y0=a.y0;l->y1=a.y1;copy(l->g,g,a.x0,a.x1,a.y0,a.y1);l->g[Y*W+X]=0;
        l->p=l->pp=l->g+a.y*W+a.x;l->h=l->ph=a.h;l->t=a.t;l->n=a.n;memcpy(l->c,a.c,sizeof a.c);l->on=1;nfree--;grow(l,0);}
      *q=0;}
    int c=*q;s.h=(s.h+1+2*c)&3;*q=c^1;s.w=s.w<<1|c;s.t++;steps++;
    if(s.x<s.x0)s.x0=s.x;if(s.x>s.x1)s.x1=s.x;if(s.y<s.y0)s.y0=s.y;if(s.y>s.y1)s.y1=s.y;s.x+=DX[s.h];s.y+=DY[s.h];
    if(s.x<4||s.y<4||s.x>W-5||s.y>W-5){printf("inner node left the grid\n");exit(6);}}
  for(int Y=s.y0;Y<=s.y1;Y++)memset(g+Y*W+s.x0,0,s.x1-s.x0+1);}
int main(int a,char**v){K=atoi(v[1]);R=atoi(v[2]);jobs=atoll(v[3]);job=atoll(v[4]);reference();memset(best,-1,sizeof best);
  for(int i=0;i<=K;i++)G[i]=calloc(W*W,1);for(int i=0;i<L;i++){la[i].g=aligned_alloc(4096,W*W+4096*(i+1));memset(la[i].g,0,W*W);}
  int O=W/2;Node s;memset(&s,0,sizeof s);s.x=s.y=O;s.x0=s.y0=O-R;s.x1=s.y1=O+R;s.un=(2*R+1)*(2*R+1);
  for(int y=-R;y<=R;y++)for(int x=-R;x<=R;x++)G[0][(O+y)*W+O+x]=2;
  if(K==0)return 1;node(s);drain();
  printf("R K=%d R=%d jobs=%lu job=%lu runs=%lu weight=%.0Lf hi=%lu lo=%lu steps=%lu slow=%lu\n",K,R,jobs,job,leaves,(long double)weight,(u64)(weight>>64),(u64)weight,steps,slow);
  for(int r=0;r<=R;r++){printf("M %d %ld",r,best[r]);for(int i=0;i<bestn[r];i++)printf(" %d %d",bestc[r][2*i],bestc[r][2*i+1]);puts("");}}
