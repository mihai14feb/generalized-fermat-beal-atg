/* Independent brute-force check: primitive solutions of 2x^5 + 3y^5 = 5z^5
   with 0 < z < 2^20 (z odd) and |y| < 9*2^17. Uses only y = z (mod 10)
   and residue filters mod small primes p (each filter is exact: it keeps
   every (y, z) for which 5z^5 - 3y^5 = 2 * (fifth power) mod p).
   Build: gcc -O2 -o search235 search235.c -lm
   Run:   ./search235 1 1048576      (checks the odd z in [1, 2^20))
   Result (27 Dec 2026): 5,730,425 candidates, the only solution is (1, 1, 1). */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
typedef __int128 i128;
static const int P[] = {11, 31, 41, 61, 71, 101, 131, 151};
#define NP 8
static unsigned char *ok[NP]; /* ok[k][zr*p+yr] */
static i128 pw5(long long a){ i128 b=a; return b*b*b*b*b; }
static int is_two_fifth(i128 n, long long *xo){
  if (n & 1) return 0;
  i128 m = n/2; int neg = 0; if (m < 0){neg=1; m=-m;}
  long double r = powl((long double)m, 0.2L);
  long long x = llroundl(r);
  for (long long c = x-2; c <= x+2; c++) if (c >= 0 && pw5(c) == m){ *xo = neg ? -c : c; return 1; }
  return 0;
}
static long long gcdll(long long a, long long b){ if(a<0)a=-a; if(b<0)b=-b; while(b){long long t=a%b;a=b;b=t;} return a; }
int main(int argc, char **argv){
  long long zlo = argc>1 ? atoll(argv[1]) : 1, zhi = argc>2 ? atoll(argv[2]) : (1LL<<20);
  for (int k=0;k<NP;k++){
    int p=P[k]; unsigned char *f5=calloc(p,1); ok[k]=calloc((size_t)p*p,1);
    for (int a=0;a<p;a++){ long long v=1; for(int e=0;e<5;e++) v=v*a%p; f5[(2*v)%p]=1; }
    for (int zr=0;zr<p;zr++){ long long z5=1; for(int e=0;e<5;e++) z5=z5*zr%p;
      for (int yr=0;yr<p;yr++){ long long y5=1; for(int e=0;e<5;e++) y5=y5*yr%p;
        long long n=((5*z5-3*y5)%p+p)%p; ok[k][zr*p+yr]=f5[n]; } }
    free(f5);
  }
  const long long YB = 9LL<<17; long long sols=0, cand=0;
  for (long long z = zlo|1; z < zhi; z += 2){
    int zr[NP]; for(int k=0;k<NP;k++) zr[k]=(int)(z%P[k]);
    /* y = z mod 10, |y| < YB; split into the 11 classes mod 110 */
    for (int c = 0; c < 11; c++){
      long long y0 = -(YB-1); long long r = ((z + 10*c - y0)%110+110)%110; y0 += r;
      int yr[NP]; for(int k=0;k<NP;k++) yr[k]=(int)(((y0%P[k])+P[k])%P[k]);
      if (!ok[0][zr[0]*P[0]+yr[0]]) continue; /* mod 11 is constant on the class */
      int st[NP]; for(int k=0;k<NP;k++) st[k]=(int)(110%P[k]);
      for (long long y = y0; y < YB; y += 110){
        int pass=1;
        for (int k=1;k<NP;k++){ if(!ok[k][zr[k]*P[k]+yr[k]]){pass=0;break;} }
        if (pass){
          cand++;
          long long x;
          if (y != 0 && is_two_fifth(5*pw5(z) - 3*pw5(y), &x) && x != 0 && gcdll(gcdll(x,y),z)==1){
            printf("SOLUTION x=%lld y=%lld z=%lld\n", x, y, z); fflush(stdout); sols++; }
        }
        for (int k=1;k<NP;k++){ yr[k]+=st[k]; if(yr[k]>=P[k]) yr[k]-=P[k]; }
      }
    }
  }
  printf("range [%lld,%lld): candidates %lld, solutions %lld\n", zlo, zhi, cand, sols);
  return 0;
}
