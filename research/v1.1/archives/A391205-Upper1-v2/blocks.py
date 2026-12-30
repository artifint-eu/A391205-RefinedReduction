from math import comb
def clean(x,m):return x//m%10!=7
K=range(1,15)
F=[k*2**(k-1) for k in K]
G=[comb(k,2) for k in K]
H=[g*2**max(k-2,0) for k,g in zip(K,G)]
M=list(K)+F
# Reachable carry states after any number of digits.
zero=(0,)*28
states={zero}
pending=[zero]
while pending:
    t=pending.pop()
    for d in range(10):
        w=[x+d*y for x,y in zip(t,M)]
        if all(clean(x,1) for x in w):
            u=tuple(x//10 for x in w)
            if u not in states:
                states.add(u)
                pending.append(u)
print('states',len(states))
# Enumerate first block prefixes separately, then test second block.
A=[0]
for j in range(10):
    m=10**j
    A=[a for p in A for i in range(int(j==0),10) for a in [p+i*m]
       if all(clean(f*a,m) for f in M)]
    if j==5:
        print('six',A)
        if any(a<10**5 for a in A):raise ArithmeticError(A)
print('ten',len(A))
for a in A:
    for t in states:
        C=[0]
        for j in range(10):
            m=10**j
            C=[c for p in C for d in range(10) for c in [p+d*m]
               if all(clean(k*c+t[k-1],m) and clean(f*c+h*a*a+t[k+13],m)
                      for k,f,h in zip(K,F,H))]
            if not C:break
        if C:raise ArithmeticError((a,t,C))
print('PASS')
