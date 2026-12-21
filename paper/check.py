"""Small finite checks for the rectangle walk. Uses only the standard library."""
from fractions import Fraction
from itertools import combinations, product
from math import comb, cos, pi
from collections import Counter

def tables(k, n):
    rows = [r for r in product(range(n+1), repeat=k) if sum(r)==n]
    for a in product(rows, repeat=k-1):
        last = tuple(n-sum(c) for c in zip(*a))
        if min(last) >= 0:
            yield sum(a+(last,), ())

def rectangles(k):
    for (i,j),(l,m) in product(combinations(range(k), 2),repeat=2):
        g = [0]*(k*k)
        g[i*k+l]=g[j*k+m]=1
        g[i*k+m]=g[j*k+l]=-1
        yield tuple(g)

def check_product(kernel, start, D):
    """Compare the first three product marginals using integer path weights."""
    base = Counter({start: 1})
    lifted = Counter({(start, 0): 1})
    heights = Counter({0: 1})
    L = ((-1, 1), (0, 2), (1, 1))
    for m in range(1, 4):
        walk, joint, line = Counter(), Counter(), Counter()
        for x, mass in base.items():
            for y,w in kernel[x].items():
                walk[y] += mass*w
        for i,mass in heights.items():
            for step,p in L:
                line[i+step] += mass*p
        for (x,i),mass in lifted.items():
            for y,w in kernel[x].items():
                for step,p in L:
                    joint[y,i+step] += mass*w*p
        assert sum(joint.values()) == (4*D)**m
        assert joint == Counter({(y,i): a*b for y,a in walk.items()
                                 for i,b in line.items()})
        assert all(sum(joint[y,i] for i in line) == 4**m*a for y,a in walk.items())
        base, lifted, heights = walk, joint, line

def test(k,n):
    g = list(rectangles(k))
    D = 4*comb(k,2)**2
    d = (k-1)**2
    for i,j in product(range(k*k),repeat=2):
        projection = Fraction((k*(i//k==j//k)-1)*(k*(i%k==j%k)-1),k*k)
        assert Fraction(sum(h[i]*h[j] for h in g),D)==projection/d
    states=set(tables(k,n))
    kernel={}
    for x in states:
        weights=Counter({x:D//2})
        for h,sign in product(g,(-1,1)):
            y=tuple(a+sign*b for a,b in zip(x,h))
            weights[y if min(y)>=0 else x]+=1
        assert sum(weights.values())==D and weights[x]>=D//2
        kernel[x]=weights
    for x,row in kernel.items():
        for y,w in row.items():
            assert kernel[y][x]==w
        if k==2:
            for j in range(n+1):
                theta=pi*j/(n+1)
                lhs=sum(w*cos(theta*(y[0]+.5)) for y,w in row.items())/D
                assert abs(lhs-cos(theta/2)**2*cos(theta*(x[0]+.5)))<1e-12
    start=tuple(n*int(i==j) for i,j in product(range(k),repeat=2))
    assert Fraction(D-kernel[start][start],D)==Fraction(1,2*k*(k-1))
    check_product(kernel, start, D)
    seen={start}
    queue=[start]
    while queue:
        x=queue.pop()
        for y in kernel[x]:
            if y not in seen:
                seen.add(y)
                queue.append(y)
    assert seen==states
    print(f"k={k}, n={n}, states={len(seen)}, OK")

if __name__=="__main__":
    for k,n in [(2,1),(2,4),(2,16),(3,1),(3,3),(3,5),(4,2)]:
        test(k,n)

