"""Leading digits 3..9 with h>=0."""
from upper1v3 import K
def cut(u):
    for g in range(1,12):
        C=10**g
        for k in K:
            a=u**k;b=(u*C+10)**k
            place=1
            while place<=a:
                if a//place%10==7 and b<=(a//place+1)*place*C**k:
                    return g,k,place
                place*=10
    raise ArithmeticError(u)
def visit(v,B,remaining):
    # n in [vB,(v+1)B), B power of 10
    if B==1:
        assert any('7' in str(v**k) for k in K),v
        return 1
    for k in K:
        a=v**k;b=(v+1)**k-1
        while a:
            if a==b and a%10==7:return 0
            a//=10;b//=10
    return sum(visit(10*v+i,B//10,remaining-1) for i in range(10))
if __name__=='__main__':
    assert __debug__
    for u in range(3,10):
        G,k,P=cut(u);count=0
        for g in range(1,G):
            for m in range(g+1):
                for i in range(1,10):
                    count+=visit(u*10**g+i,10**m,m)
        print(u,G,k,P,count,flush=True)
    print('PASS')
