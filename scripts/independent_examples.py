"""Independent exact arithmetic checks for the frozen November 24 manuscript.
No numerical result here is a geometric or modularity certificate.
Only Python's standard library is used.
"""
from collections import Counter
from fractions import Fraction
from math import comb
import json, sys

def n9():
    p=17
    def add(x,y): return ((x[0]+y[0])%p,(x[1]+y[1])%p)
    def neg(x): return ((-x[0])%p,(-x[1])%p)
    def mul(x,y): return ((x[0]*y[0]+3*x[1]*y[1])%p,(x[0]*y[1]+x[1]*y[0])%p)
    def power(x,n):
        r=(1,0)
        while n:
            if n%2: r=mul(r,x)
            x=mul(x,x); n//=2
        return r
    g=(1,2); one=(1,0); zero=(0,0)
    assert pow(3,8,17)==16 and power(g,144)==(16,0) and power(g,96)==(8,2)
    logs={}; x=one
    for j in range(288):
        assert x not in logs
        logs[x]=j; x=mul(x,g)
    assert x==one and len(logs)==288
    c=Counter()
    for a in range(p):
        for b in range(p):
            x=(a,b); d=add(one,neg(x)); n=mul(x,add(one,neg(mul((15,0),x))))
            if n!=zero and d!=zero: c[logs[mul(n,power(d,287))]%9]+=1
    v=[c[j] for j in range(9)]
    assert v==[40,36,31,36,20,20,36,31,36]
    # Reduce the signed character sum in Z[z]/(z^6+z^3+1).
    def red(a):
        a=list(a)+[0]*max(0,6-len(a))
        for i in range(len(a)-1,5,-1):
            a[i-3]-=a[i]; a[i-6]-=a[i]
        return a[:6]
    def pmul(a,b):
        r=[0]*(len(a)+len(b)-1)
        for i,x in enumerate(a):
            for j,y in enumerate(b): r[i+j]+=x*y
        return red(r)
    w=red([0,1,0,0,0,0,0,0,1]); w2=pmul(w,w)
    rhs=[(18 if i==0 else 0)-16*w[i]-11*w2[i] for i in range(6)]
    assert red([-x for x in v])==rhs
    counts={}
    for n in (3,9):
        for q in (17,289):
            squares=zeros=0
            for a in range(p):
                for b in range(1 if q==17 else p):
                    z=(a,b); d0=(2,0); d1=z
                    for _ in range(1,n): d0,d1=d1,add(mul(z,d1),neg(d0))
                    f=mul(add(z,(-2%p,0)),add(d1,((2-4*15)%p,0)))
                    if f==zero: zeros+=1
                    elif power(f,(q-1)//2)==one: squares+=1
            counts[f"{n},{q}"]=[zeros,squares,2+zeros+2*squares]
    assert counts=={"3,17":[1,6,15],"3,289":[1,156,315],"9,17":[1,12,27],"9,289":[1,162,327]}
    return {"multiplicities":v,"trace_in_w":[18,-16,-11],"zeros_squares_points":counts}

def dickson(n):
    a,b=[2],[0,1]
    if n==0: return a
    for _ in range(1,n):
        c=[0]+b
        for j,x in enumerate(a): c[j]-=x
        a,b=b,c
    return b

def vp(n,p=5):
    assert n
    v=0
    while n%p==0: v+=1; n//=p
    return v

def hull(points):
    h=[]
    for x,y in points:
        while len(h)>1:
            a,b=h[-2:]
            if (b[0]-a[0])*(y-b[1])>(b[1]-a[1])*(x-b[0]): break
            h.pop()
        h.append((x,y))
    return h

def det_bareiss(a):
    a=[row[:] for row in a]; n=len(a); prev=1; sign=1
    for k in range(n-1):
        if a[k][k]==0:
            i=next((i for i in range(k+1,n) if a[i][k]),None)
            if i is None: return 0
            a[k],a[i]=a[i],a[k]; sign=-sign
        pivot=a[k][k]
        for i in range(k+1,n):
            for j in range(k+1,n):
                val=a[i][j]*pivot-a[i][k]*a[k][j]
                assert val%prev==0
                a[i][j]=val//prev
            a[i][k]=0
        prev=pivot
    return sign*a[-1][-1]

def discriminant(f):
    n=len(f)-1; g=[i*f[i] for i in range(1,n+1)]; m=len(g)-1
    rows=[[0]*i+f[::-1]+[0]*(m-1-i) for i in range(m)]
    rows += [[0]*i+g[::-1]+[0]*(n-1-i) for i in range(n)]
    return (-1)**(n*(n-1)//2)*det_bareiss(rows)

def n25():
    d=dickson(25)
    assert d==[0,25,0,-650,0,5005,0,-17875,0,35750,0,-44200,0,35700,0,-19380,0,7125,0,-1750,0,275,0,-25,0,1]
    expected=[4,4,4,3,3,2,4,4,3,3,2,4,4,2,2,1,3,3,2,2,1,3,3,2,2,0]
    report={}
    for k,vertices in [(4,[(0,4),(5,2),(25,0)]),(5,[(0,5),(1,4),(5,2),(25,0)])]:
        q=d[:]; q[0]+=2-4*5**k
        c=[sum(q[j]*comb(j,i)*(-2)**(j-i) for j in range(i,26)) for i in range(26)]
        vals=[vp(x) for x in c]
        assert vals==[k]+expected[1:] and hull(enumerate(vals))==vertices
        s=4*5**k-2
        disc=discriminant(q)
        assert disc==25**25*(s*s-4)**12
        if k==5: assert disc==2**72*5**110*11**12*71**12
        report[str(k)]={"valuations":vals,"vertices":vertices,"disc_v5":vp(disc)}
        if k==4: depth4=c
    # Independent exact expansion in Z[pi]/(pi^20-5)[W].
    def mulpoly(a,b):
        out=Counter()
        for (i,j),x in a.items():
            for (k,l),y in b.items():
                r=i+k
                out[(r%20,j+l)]+=x*y*5**(r//20)
        return {key:v for key,v in out.items() if v}
    for parts,order,res in [
      ({(2,1):1},50,{5:1,15:2,25:1}),
      ({(2,0):2,(4,1):1},70,{0:3,5:3,10:2}),
      ({(2,0):3,(4,1):1},70,{0:2,5:2,10:3}),
      ({(2,0):2,(4,0):3,(5,1):1},80,{0:1,10:2}),
      ({(2,0):3,(4,0):3,(5,1):1},80,{0:1,10:3})]:
        out=Counter(); power={(0,0):1}
        for coeff in depth4:
            for key,val in power.items(): out[key]+=coeff*val
            power=mulpoly(power,parts)
        v=min(20*vp(val)+r for (r,j),val in out.items() if val)
        actual={j:(val//5**vp(val))%5 for (r,j),val in out.items() if val and 20*vp(val)+r==v}
        # Expand the displayed (W+2)^10 independently modulo five.
        if order==70:
            factor=2 if parts[(2,0)]==2 else 3
            res={j:(factor*comb(10,j)*2**(10-j))%5 for j in range(11) if (factor*comb(10,j)*2**(10-j))%5}
        assert v==order and actual==res,(parts,v,actual,res)
        report.setdefault("rescalings",[]).append({"order":v,"residue":actual})
    return report

def boundary():
    # Check the arithmetic inequality, not the universal root geometry.
    e=[Fraction(1,10),Fraction(1,2)]
    distances=Counter((Fraction(1,4) if (j-k)%5==0 else Fraction(1,20))+
                      (Fraction(1,4) if (j+k)%5==0 else Fraction(1,20))
                      for j in range(1,13) for k in range(j+1,13))
    assert distances=={Fraction(1,10):45,Fraction(3,10):20,Fraction(1,2):1}
    assert all((1+x)/2>Fraction(1,2) for x in e)
    # At p=3, k=2a+1 the general bound alone is insufficient.
    e3=Fraction(1,3)
    assert (1+e3)/2<1 and (2+e3)/2>1
    return {"centre_distances":{str(k):v for k,v in distances.items()},"ternary":"depth 2a+2 yields s>1 for e>0; 2a+1 is not justified by this uniform bound"}
if __name__=="__main__":
    fn={"n9":n9,"n25":n25,"boundary":boundary}
    print(json.dumps(fn[sys.argv[1]](),indent=2))
