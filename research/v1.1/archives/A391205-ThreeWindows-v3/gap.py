"""Small exponent gap m-D. Direct joint conditions, exact integers."""
from upper1v3 import K
from math import comb
from fractions import Fraction as R
L=R(25,91)-R(1,10**7)
def visit(S,w,B):
    # w = prefix*B + unknown low digits
    if w*B*10**6>=167*S or (w+1)**2*B**2<L*S:return 0
    for k in K:
        a=k*w;b=k*(w+1)-1
        while a:
            if a==b and a%10==7:return 0
            a//=10;b//=10
    for k in K:
        G=comb(k,2)
        u=w*B;v=(w+1)*B-1
        a=4*G*u+G*u*u//S
        b=4*G*v+(G*v*v*10**7+G*S)//(S*10**7)
        while a:
            if a==b and a%10==7:return 0
            a//=10;b//=10
    if B>1:return sum(visit(S,10*w+i,B//10) for i in range(10))
    if w==0:return 0
    # floor of G((w+1/10^D)^2/S+delta) lies in a tight interval
    for k in K:
        g=comb(k,2)
        lo=g*w*w//S;hi=(g*w*w*10**7+g*S)//(S*10**7)
        if all('7' in str(4*g*w+v) for v in range(lo,hi+1)):return 0
    # first 12 digits: n=1+10^D(2S+w)+10T²
    # k-multiple of (2S+w) must be clean. D may equal 10 or 11.
    if any('7' in str(k*(2*S+w)) for k in K):return 0
    W=2*S+w
    for D in range(max(10,26-len(str(S))+1),len(str(S))+2):
        T=S*10**D;n=10*T*T+1+10**D*W
        assert any("7" in str(n**k) for k in K)
    if any("7" in str((comb(k,2)*W*W+10*k*S*S)%10**(len(str(S))+2)) for k in K):return 0
    print('survivor',S,w,flush=True)
    return 1
if __name__=='__main__':
    for e in range(7,51):
        S=10**e
        count=visit(S,0,10**(e-3))
        print(e,count,flush=True)
        assert not count
    print("PASS")
