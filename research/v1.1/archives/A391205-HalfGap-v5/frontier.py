K=range(1,15);G=[k*(k-1)//2 for k in K]
def hit(a,b):
 while a:
  if a==b and a%10==7:return True
  a//=10;b//=10
 return False
