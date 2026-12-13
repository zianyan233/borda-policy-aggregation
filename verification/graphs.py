"""Exact reduction tests on every nonempty simple graph through five vertices."""
from fractions import Fraction as Q
from itertools import combinations, product
from json import dumps
from collections import Counter
from model import cdf, cut, reduction, score, round_policy
if not __debug__:
    raise SystemExit('enable assertions')
c = Counter()

def enumerate_cuts(E,n):
    return max(sum(((a>>i)^(a>>j))&1 for i,j in E) for a in range(2**n))

def verify(y,raw=False):
    z=score(A,y)
    if raw:
        d = {(i,j):Q((x if j else 1-x),s) for i,x in enumerate(y) for j in (0,1)}
        assert sum(d.values())==1
        assert all(d[i,0]+d[i,1]==Q(1,s) for i in range(s))
        assert all(q>=0 for q in d.values())
        # The right-hand side of flow balance is P^T d = uniform.
        # With uniform initialization it is also uniform in the discounted model.
        for g in (Q(1,7),Q(9,11)):
            for i in range(s):
                assert (1-g)/s+g*sum(d.values())/s==d[i,0]+d[i,1]
        raw_score=sum(cdf(len(row),s*sum(d[key] for key in row)) for row in A)
        assert raw_score==z
        c['occupancy_checks']+=1
    q = sum(y[i]+y[j]-2*y[i]*y[j] for i,j in E)
    a=round_policy(n,E,y)
    v=cut(E,a)
    assert z<=Q(7*m,3)+Q(q,2)-Q(sum(y[n:]),4)
    assert q <= v <= opt
    assert opt-v <= 2*(star-z)
    c['roundings'] += 1
    if star == z:
        assert v==opt and all(t==0 for t in y[n:])
        assert all(y[i] in (0,1) for e in E for i in e)
        c['optimal_policies']+=1

for n in range(2,6):
    pairs=list(combinations(range(n),2))
    for mask in range(1,2**len(pairs)):
        E=[e for i,e in enumerate(pairs) if mask>>i & 1]
        m=len(E)
        s,A=reduction(n,E)
        assert s==n+2*m and len(A)==4*m
        assert len(set(map(frozenset,A)))==4*m
        opt=enumerate_cuts(E,n)
        star=Q(7*m,3)+Q(opt,2)
        assert 2*opt>=m and 6*star<=31*opt
        best=0
        for b in product((0,1),repeat=n):
            val=score(A,b+(0,)*(2*m))
            assert val==Q(7*m,3)+Q(cut(E,b),2)
            best=max(best,val)
            c['frozen_vertex_policies']+=1
        assert best==star
        if n<=3:
            for y in product((0,Q(1,2),1),repeat=s):
                verify(y)
                c['full_ternary_grid']+=1
        if n==4 and m<=3:
            for y in product((0,1),repeat=s):
                verify(y)
                c['all_four_vertex_binary']+=1
        for seed in range(3):
            y=tuple(Q((i*i+7*mask+seed*i+1)%(11+i),10+i) for i in range(s))
            verify(y,seed==2)
        c['graphs']+=1
print(dumps(dict(c),sort_keys=True,indent=2))
