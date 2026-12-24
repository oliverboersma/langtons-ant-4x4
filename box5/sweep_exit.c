/* Exhaustive check: every start in which the ant and all black cells fit in one
 * N x N box (any ant cell, any heading) reaches the period-104 highway.
 *
 * REDUCTION.  While the ant is inside the box, one step turns a start of the
 * family into another start of the family. The ant's path is unbounded, so it
 * leaves the box; at the FIRST exit all black cells are still in the box and,
 * after a rotation, the ant stands just above column i of the top row, facing
 * north. So it is enough to treat N exit columns x 2^(N*N) colourings.
 *
 * LAZY COLOURS.  Box cells start UNKNOWN and are split into white/black only
 * when the ant first reads them. A leaf with r cells read stands for
 * 2^(N*N-r) colourings; the weights must add up to N * 2^(N*N).
 *
 * CERTIFICATE.  The blank-grid highway is proved in PROOF.md. For each of its 104
 * phases we list every cell the ant will ever read again, with its colour. If
 * a state agrees with that list (up to translation and rotation), its future is
 * the highway's future. Cells never touched are white, so only the part of the
 * list inside the touched region has to be looked up.
 *
 * Coordinates: x east, y north; heading 0 N, 1 E, 2 S, 3 W; white: right.
 * Usage: sweep_exit N column prefixbits prefix [keep]
 * prefix fixes the first colours read, to split the work; leaves certified at
 * step keep or later are printed as "C" lines for slowest.c.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
typedef uint64_t u64; typedef uint8_t u8;
#define W 1088
#define C0 (544*W+544)
#define BL 32
static u8 g[W*W]; static const int ST[4]={W,1,-W,-1};
static const int DX[4]={0,1,0,-1},DY[4]={1,0,-1,0};
static int N,col,pbits; static unsigned prefix;

/* ---- reference highway ---- */
#define NPER 260
#define MAXC 9000
static int rn[104]; static short rx[104][MAXC],ry[104][MAXC]; static u8 rc[104][MAXC];
static int rend[104][NPER+1]; static u64 rword[104]; static int rdx[104],rdy[104]; static int reach;
static short htab[4096];
static inline unsigned H(u64 w){return (unsigned)((w*0x9E3779B97F4A7C15ull)>>52);}
static void reference(void){
  static u8 b[2400][2400], seen[2400][2400]; int x=1200,y=1200,h=0; u64 w=0;
  long T0=10400;                      /* blank grid: highway from 9977 on */
  for(long t=0;t<T0;t++){int c=b[y][x];h=(h+1+2*c)&3;b[y][x]=c^1;w=w<<1|c;x+=DX[h];y+=DY[h];}
  memset(htab,-1,sizeof htab);
  static u8 b2[2400][2400];
  for(int j=0;j<104;j++){
    memcpy(b2,b,sizeof b); memset(seen,0,sizeof seen);
    int X=x,Y=y,D=h,n=0; rword[j]=w;
    for(int k=0;k<NPER;k++){ int X1=X,Y1=Y;
      for(int s=0;s<104;s++){
        if(!seen[Y][X]){ seen[Y][X]=1; if(n>=MAXC)abort();
          int ax=X-x,ay=Y-y,rxx,ryy;         /* rotate so heading h becomes N */
          switch(h){case 0:rxx=ax;ryy=ay;break;case 1:rxx=-ay;ryy=ax;break;
                    case 2:rxx=-ax;ryy=-ay;break;default:rxx=ay;ryy=-ax;}
          rx[j][n]=rxx;ry[j][n]=ryy;rc[j][n]=b2[Y][X];n++;
          if(k>20&&b2[Y][X])abort();         /* far cells of the list are white */
        }
        int c=b2[Y][X];D=(D+1+2*c)&3;b2[Y][X]=c^1;X+=DX[D];Y+=DY[D];
        int r=abs(X-X1)>abs(Y-Y1)?abs(X-X1):abs(Y-Y1); if(r>reach)reach=r; }
      rend[j][k+1]=n;
      if(abs(X-X1)!=2||abs(Y-Y1)!=2||D!=h)abort();
      if(k==0){int ax=X-X1,ay=Y-Y1; switch(h){case 0:rdx[j]=ax;rdy[j]=ay;break;case 1:rdx[j]=-ay;rdy[j]=ax;break;
               case 2:rdx[j]=-ax;rdy[j]=-ay;break;default:rdx[j]=ay;rdy[j]=-ax;}}
    }
    rn[j]=n;
    unsigned q=H(w); while(htab[q]>=0)q=(q+1)&4095; htab[q]=j;
    int c=b[y][x];h=(h+1+2*c)&3;b[y][x]=c^1;w=w<<1|c;x+=DX[h];y+=DY[h];
  }
}
typedef struct{int p,h;u64 w;long t;int x0,x1,y0,y1;}S;
static inline void grow(S*s){int x=s->p%W,y=s->p/W; if(x<s->x0)s->x0=x;if(x>s->x1)s->x1=x;if(y<s->y0)s->y0=y;if(y>s->y1)s->y1=y;
  if(x<120||x>W-120||y<120||y>W-120){fprintf(stderr,"edge\n");exit(3);} }
static int certify(const S*s){
  unsigned q=H(s->w); int j;
  for(;;q=(q+1)&4095){ j=htab[q]; if(j<0)return 0; if(rword[j]==s->w)break; }
  /* offsets (a,b) heading N -> heading h */
  int ex,ey,fx,fy; switch(s->h){case 0:ex=1;ey=0;fx=0;fy=1;break;case 1:ex=0;ey=-1;fx=1;fy=0;break;
     case 2:ex=-1;ey=0;fx=0;fy=-1;break;default:ex=0;ey=1;fx=-1;fy=0;}
  int px=ex+ey*W,py=fx+fy*W; int vx=ex*rdx[j]+fx*rdy[j],vy=ey*rdx[j]+fy*rdy[j];
  int x=s->p%W,y=s->p/W;
  int ax=vx>0?s->x1+BL/2-x:x-(s->x0-BL/2), ay=vy>0?s->y1+BL/2-y:y-(s->y0-BL/2);
  int m=ax<ay?ax:ay; int k=(m>0?m:0)/2+reach/2+3; if(k>NPER){fprintf(stderr,"nper\n");exit(4);}
  int n=rend[j][k]; for(int i=0;i<n;i++) if(g[s->p+rx[j][i]*px+ry[j][i]*py]!=rc[j][i])return 0;
  return 1;
}
/* ---- results ---- */
static u64 leaves,weight,steps; static long maxT; static int nread; static u8 val[64]; static int cell[64];
static long KEEP; static FILE*fo;
static void leaf(const S*s){
  leaves++; weight+=1ull<<(N*N-nread); if(s->t>maxT)maxT=s->t;
  if(s->t>=KEEP){ fprintf(fo,"C %d %ld",col,s->t); for(int i=0;i<nread;i++)fprintf(fo," %d:%d",cell[i],val[i]); fputc('\n',fo);} }
static u8 *buf[64]; static size_t cap[64];
static void run(S s,int depth){
  for(;;){
    int k=0,p=s.p,h=s.h;u64 w=s.w; u8 c=0;
    for(;k<BL;k++){ c=g[p]; if(__builtin_expect(c>1,0))break; h=(h+1+2*c)&3; g[p]=c^1; w=w<<1|c; p+=ST[h]; }
    s.p=p;s.h=h;s.w=w;s.t+=k; steps+=k; grow(&s);
    if(k<BL){                               /* unread box cell */
      int x=p%W-544,y=p/W-544, id=y*N+x, d=nread;
      int lo=0,hi=1; if(d<pbits){lo=hi=(prefix>>d)&1;}
      cell[d]=id;nread=d+1;
      int X0=s.x0-BL/2,X1=s.x1+BL/2,Y0=s.y0-BL/2,Y1=s.y1+BL/2,w_=X1-X0+1; size_t need=(size_t)w_*(Y1-Y0+1);
      if(lo!=hi){ if(cap[d]<need){cap[d]=need*2;buf[d]=realloc(buf[d],cap[d]);}
        u8*q=buf[d]; for(int Y=Y0;Y<=Y1;Y++,q+=w_)memcpy(q,g+Y*W+X0,w_);
        val[d]=0;g[p]=0; 
        S a=s; run(a,depth+1);              /* the leaf clears what it touched; then restore */
        q=buf[d]; for(int Y=Y0;Y<=Y1;Y++,q+=w_)memcpy(g+Y*W+X0,q,w_);
        nread=d+1;cell[d]=id; }
      val[d]=hi;g[p]=hi;
      if(lo!=hi){ S a=s; run(a,depth+1); nread=d; return; }
      continue;
    }
    if(certify(&s)){ leaf(&s);
      for(int Y=s.y0-BL/2;Y<=s.y1+BL/2;Y++)memset(g+Y*W+s.x0-BL/2,0,s.x1-s.x0+1+BL);
      return; }
    if(s.t>20000000){printf("UNRESOLVED col %d t %ld\n",col,s.t);exit(5);}
  }
}
int main(int ac,char**av){
  N=atoi(av[1]);col=atoi(av[2]);pbits=atoi(av[3]);prefix=strtoul(av[4],0,0);KEEP=ac>5?atol(av[5]):1L<<60;fo=stdout;
  reference();
  for(int y=0;y<N;y++)for(int x=0;x<N;x++)g[C0+y*W+x]=2;
  S s;memset(&s,0,sizeof s);s.p=C0+N*W+col;s.h=0;s.w=0;s.t=0;
  s.x0=544<544+col?544:544+col;s.x1=544+N-1;s.y0=544;s.y1=544+N;
  run(s,0);
  printf("R N=%d col=%d pbits=%d prefix=%u leaves=%lu weight=%lu steps=%lu maxcert=%ld\n",N,col,pbits,prefix,leaves,weight,steps,maxT);
}
