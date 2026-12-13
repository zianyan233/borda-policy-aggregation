"""Binary-reward instances and exact volumetric evaluation by clipping.
Every state transitions uniformly to all states, independently of the action.
A literal (s,a) pays 1 on that state-action pair and 0 elsewhere.
"""
from fractions import Fraction as Q
from functools import lru_cache

def reduction(n, edges):
    """Build a fully connected MOMDP: number of states and sparse reward table."""
    assert n >= 2 and edges and len(edges) == len(set(edges))
    agents = []
    for e, (i,j) in enumerate(edges):
        assert 0 <= i < j < n
        for k, (u,v) in enumerate(((i,j),(j,i))):
            a = n + 2*e + k
            agents.append(((u,1), (v,0), (a,1)))
            agents.append(((a,0),))
    return n+2*len(edges), tuple(agents)

@lru_cache(None)
def cdf(d, t):
    """Normalize by the state count first. Inputs are exact rationals."""
    if t <= 0:
        return Q(0)
    if t >= d:
        return Q(1)
    if d == 1:
        return t
    if d != 3:
        raise ValueError('only one or three distinct literals per reward')
    return sum((-1)**i*c*max(Q(0), t-i)**3
               for i,c in enumerate([1,3,3,1]))/6

def score(agents, policy):
    """Compute the total rank directly from the reward table."""
    assert all(type(a) in (int,Q) and 0 <= a <= 1 for a in policy)
    s = Q()
    for row in agents:
        assert len({i for i,_ in row}) == len(row)
        scaled_return = sum((policy[i] if v else 1-policy[i]) for i,v in row)
        s += cdf(len(row), Q(scaled_return))
    return s

def cut(edges, assignment):
    return sum(assignment[i] != assignment[j] for i,j in edges)

def round_policy(n, edges, policy):
    """Coordinate ascent for the multilinear cut polynomial."""
    x = list(policy[:n])
    neighbors = [[] for _ in range(n)]
    for i, j in edges:
        neighbors[i].append(j)
        neighbors[j].append(i)
    for i in range(n):
        # The gain on replacing 0 by 1 at i is sum(1-2*x_j).
        x[i] = int(sum(1 - 2*x[j] for j in neighbors[i]) > 0)
    return tuple(x)
