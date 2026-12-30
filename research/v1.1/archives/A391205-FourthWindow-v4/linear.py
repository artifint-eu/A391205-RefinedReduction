from census import *
from math import comb
from fractions import Fraction as R
from functools import lru_cache
M=list(K)+[4*g for g in G]
@lru_cache(None)
def steps(s):
 return [(i,tuple((t+i*f)//10 for t,f in zip(s,M))) for i in range(10) if all((t+i*f)%10!=7 for t,f in zip(s,M))]
