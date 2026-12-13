"""Independent rational integration and an exhaustive one-edge check.

The evaluator uses exact quadrature of clipped line sections; it neither
uses nor assumes the truncated-power formula when evaluating a volume.
"""
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from json import dumps
from model import cdf, reduction, score
if not __debug__:
    raise SystemExit('enable assertions')
Z,O = Q(0),Q(1)
c=Counter()

def split(t,d):
    pts = sorted({Z, O} | {t-i for i in range(d) if 0<t-i<1})
    return zip(pts,pts[1:])

@lru_cache(None)
def square(t):
    def length(x):
        return min(O,max(Z,t-x))
    return sum((b-a)*(length(a)+length(b))/2 for a,b in split(t,2))

@lru_cache(None)
def cube(t):
    # The section within each interval is quadratic. Simpson is exact.
    return sum((b-a)*(square(t-a)+4*square(t-(a+b)/2)+square(t-b))/6
               for a,b in split(t,3))

knots = {Q(j,d) for d in range(1,25) for j in range(-1,3*d+2)}
knots |= {Q(i)+Q(sign,2**79) for i in range(4) for sign in (-1,1)}
for r in sorted(knots):
    assert cube(r)==cdf(3,r)
    assert min(O,max(Z,r))==cdf(1,r)
    assert cube(r)+cube(3-r)==1
    c['cdf_points']+=1

s, agents = reduction(2, [(0,1)])
assert s == 4
g = [Q(j,12) for j in range(13)]
for x,y,a,b in product(g,repeat=4):
    # Extract the actual one-step rewards under a and b at the two anchors.
    B=score(agents,(x,y,a,b))
    first,second = 1+x-y,1+y-x
    C=cube(first+a)+1-a+cube(second+b)+1-b
    assert B==C
    for u,z in ((first,a),(second,b)):
        assert 0 <= cube(u+z)-cube(u) <= 3*z/4
    frozen=2+cube(first)+cube(second)
    t=abs(x-y)
    assert frozen==Q(7,3)+t*t-t**3/2
    assert Q(7,3)+t/2-frozen==t*(1-t)**2/2
    P=x+y-2*x*y
    assert B+(a+b)/4 <= Q(7,3)+P/2
    assert (B==Q(7,3)+P/2)==(a==b==0 and x in (0,1) and y in (0,1))
    c['four_coordinate_policies']+=1
    c['exact_touches']+=int(B==Q(7,3)+P/2)
print(dumps(dict(c),sort_keys=True,indent=2))
