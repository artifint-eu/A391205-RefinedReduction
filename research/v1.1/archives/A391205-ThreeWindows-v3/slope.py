"""Common linear forms after removing an arbitrary initial string of zeroes in a-1."""
from math import comb
from fractions import Fraction as R
from upper1v3 import K
G=[comb(k,2) for k in K]
M=list(K)+[4*g for g in G]
def accept(v):
    S=[(tuple([0]*14+v),0,1)]
    seen=set()
    for s,a,B in S:
        if a and all('7' not in str(z) for z in s):return a,len(S)
        for i in range(int(B==1),10):
            if all((t+i*f)%10!=7 for t,f in zip(s,M)):
                w=tuple((t+i*f)//10 for t,f in zip(s,M))
                if w not in seen:
                    S.append((w,a+i*B,B*10))
                    seen.add(w)
    return 0,len(S)
if __name__=='__main__':
    assert __debug__
    v=[0]*14
    assert accept(v)[0]==0
    count=1;peak=0
    for t,k in sorted((R(i,g),-k) for k,g in enumerate(G) if g for i in range(1,g+1)):
        v[-k]+=1
        a,size=accept(v)
        if a:
            print('first feasible relaxation',t,1-k,a)
            assert t==R(1,9) and a==166
            break
        count+=1;peak=max(peak,size)
    assert count>1 and t==R(1,9)
    print('excluded vectors',count,'peak',peak)
    print('PASS')
