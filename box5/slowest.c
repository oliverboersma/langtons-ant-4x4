/* Exact slowest start per ant position, from the "C" lines of sweep_exit.
 * For every kept exit state (all completions of unread cells): exact onset n_e
 * by simulation + backward scan, then walk the ant BACKWARD while it stays in
 * the box. The state k steps earlier is a start of the family, onset n_e + k.
 * "slowest N stay" prints the longest possible stay in the box (all states).
 * usage: slowest N stay | slowest N < Clines */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#define W 2048
static uint8_t g[W*W]; static const int DX[4]={0,1,0,-1},DY[4]={1,0,-1,0};
static int *tr; static uint8_t *hd; static int N;
#define O 1024
#define G(x,y) g[((y)+O)*W+(x)+O]
/* reverse step: state (x,y,h) before reading (x,y); previous cell = (x,y)-dir h, flip it, undo turn */
static inline int back(int*x,int*y,int*h){int px=*x-DX[*h],py=*y-DY[*h]; if(px<0||py<0||px>=N||py>=N)return 0;
  uint8_t c=G(px,py)^=1; *h=c?(*h+1)&3:(*h+3)&3; *x=px;*y=py; return 1;}
static void put(uint32_t m){for(int i=0;i<N*N;i++)G(i%N,i/N)=m>>i&1;}
static long onset(uint32_t m,int col,long T){ /* T: a time from which the highway is certified */
  put(m); int x=col,y=N,h=0; long L=T+104; static uint32_t *cl; static long cc; if(cc<L+1){cc=L*2;tr=realloc(tr,cc*8);hd=realloc(hd,cc);}
  for(long t=0;t<=L;t++){tr[2*t]=x;tr[2*t+1]=y;hd[t]=h; int c=G(x,y);h=(h+1+2*c)&3;G(x,y)=c^1;x+=DX[h];y+=DY[h];}
  for(long t=0;t<=L;t++)G(tr[2*t],tr[2*t+1])=0; put(0);
  int vx=tr[2*L]-tr[2*T],vy=tr[2*L+1]-tr[2*T+1]; if(abs(vx)!=2||abs(vy)!=2||hd[L]!=hd[T]){printf("BAD\n");exit(1);}
  long n=T; while(n>0&&tr[2*(n-1+104)]-tr[2*(n-1)]==vx&&tr[2*(n-1+104)+1]-tr[2*(n-1)+1]==vy&&hd[n-1+104]==hd[n-1])n--; return n;}
int main(int a,char**v){N=atoi(v[1]);
  if(a>2){int M=0;for(int c=0;c<N;c++)for(uint64_t m=0;m<1ull<<(N*N);m++){put(m);int x=c,y=N,h=0,k=0;while(back(&x,&y,&h))k++;if(k>M)M=k;}printf("longest stay %d\n",M);return 0;}
  long best[8][8]={0};uint32_t bm[8][8];char line[4096];long n=0;
  while(fgets(line,sizeof line,stdin)){int col,off;long T;if(sscanf(line,"C %d %ld%n",&col,&T,&off)!=2)continue;
    uint32_t m=0,seen=0;char*p=line+off;int id,b,o;while(sscanf(p," %d:%d%n",&id,&b,&o)==2){seen|=1u<<id;m|=(uint32_t)b<<id;p+=o;}
    long ne=onset(m,col,T); uint32_t un=((1u<<N*N)-1)&~seen,s=0; n++;
    if(ne>0)do{ put(m|s);int x=col,y=N,h=0;long k=0;
      while(back(&x,&y,&h)){k++; /* rotate box so heading h -> N : apply (x,y)->(N-1-y,x) h times (CCW) */
        int X=x,Y=y;for(int r=0;r<h;r++){int t=X;X=N-1-Y;Y=t;}
        if(ne+k>best[X][Y]){best[X][Y]=ne+k;uint32_t q=0;for(int i=0;i<N*N;i++)if(G(i%N,i/N)){int A=i%N,B=i/N;for(int r=0;r<h;r++){int t=A;A=N-1-B;B=t;}q|=1u<<(B*N+A);}bm[X][Y]=q;}}
      s=(s-un)&un;}while(s);
  }
  printf("records %ld; slowest onset by ant cell (x right, y up; ant facing north):\n",n);
  for(int y=N-1;y>=0;y--){for(int x=0;x<N;x++)printf("%8ld",best[x][y]);puts("");}
  for(int y=0;y<N;y++)for(int x=0;x<N;x++)printf("P %d %d %ld %u\n",x,y,best[x][y],best[x][y]?bm[x][y]:0);
}
