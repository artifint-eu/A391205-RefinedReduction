"""Finite lifting of a congruence, h=1, near x=2."""
from math import comb
from upper1v3 import K
table={k:[sum(1<<i for i in range(10) if (k*i+t)%10!=7) for t in range(10)] for k in K}
def force(D,cap=100000,depth=120):
    B=10**D
    A=[0];peak=1;checked=0
    for j in range(depth):
        m=10**j
        def ok(a):
            if D==0:
                if j>=2 and a%1000==999:return False
                if j>=4 and a%100000==1:return False
                return all((k*a+k*(k-1)//5)//m%10!=7 and a**k//m%10!=7 for k in K)
            if not all(k*a//m%10!=7 for k in K):return False
            if j<D:return True
            return all((1+B*a)**k//(B*m)%10!=7 for k in K)
        if D==0:
            A=[a for r in A for i in range(int(j==0),10) for a in [r+i*m] if ok(a)]
        else:
            out=[]
            for r in A:
                mask=1023 if j else 1022
                n=1+B*r
                for k in K:
                    mask &= table[k][k*r//m%10]
                    if not mask:break
                    if j>=D:
                        mask &= table[k][(n**k//(B*m))%10]
                        if not mask:break
                while mask:
                    bit=mask&-mask
                    out.append(r+(bit.bit_length()-1)*m)
                    mask-=bit
            A=out
        # For a true r of exactly m+1 digits, terminate here if m=D+j.
        if D and D+j>=26:
            T=10**(D+j)
            for w in A:
                r=1+B*w
                if 2*T<r and 10**6*r<2000167*T:
                    checked+=1
                    assert any('7' in str((10*T*T+r)**k) for k in K)
        peak=max(peak,len(A))
        if not A or len(A)>cap:break
    print(D,j+1,peak,len(A),checked,flush=True)
    return not A
if __name__=='__main__':
    assert __debug__
    for D in [0,*range(5,12)]:
        assert force(D)
    print("PASS")
