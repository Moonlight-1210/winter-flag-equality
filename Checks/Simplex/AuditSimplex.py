"""Finite sanity checks of the simplex-facet obstruction classification.
Plain Python 3.12, no external packages. All incidences are integer bitsets.
Run python AuditSimplex.py. See SimplexObstructions.md for scope.
"""
from itertools import combinations, combinations_with_replacement, permutations
from collections import Counter

def marked_graphs(n):
    # Unordered columns, row permutations removed. Color classes distinguished.
    for p in range(1, n//2+1):
        q=n-p
        for cols in combinations_with_replacement(range(1,1<<p), q):
            if any(not any(c>>i & 1 for c in cols) for i in range(p)):
                continue
            if any(tuple(sorted(sum((c>>i & 1)<<r[i] for i in range(p))
                           for c in cols))<cols for r in permutations(range(p))):
                continue
            yield tuple((1<<i)|(1<<(p+j)) for j,c in enumerate(cols)
                        for i in range(p) if c>>i & 1)

def predicted(n,edges):
    N=[sum(e^(1<<i) for e in edges if e>>i&1) for i in range(n)]
    return all((a==b and a.bit_count()==2) or a&b==0 for a,b in combinations(N,2)
               if min(a.bit_count(),b.bit_count())>=2)

def facets(n,edges):
    # All extreme nonnegative slacks from the bipartite edge relaxation.
    f=(1<<n)-1
    yield f
    for a in range(1,1<<n):
        if any(a&e==e for e in edges):
            continue
        yield (f^a)|sum(1<<(n+i) for i,e in enumerate(edges) if a&e)

def audit_covers(n,edges,extra=()):
    # Test condition (I) on covers below every proper face.
    alls=(1<<(len(edges)+n))-1
    facets0=tuple(facets(n,edges))+tuple(extra)
    pairs=[(a|b,a&b) for a,b in combinations(facets0,2)]
    seen=set()
    def visit(q):
        if q in seen or q.bit_count()<=5:
            # Two-level polytopes of dimension <=3 are sharp.
            # With <=5 vertices the only additional case is a simplex.
            return True
        seen.add(q)
        traces={q&a for a in facets0 if q&a and q&a!=q}
        covers=[]
        for t in sorted(traces,key=int.bit_count,reverse=True):
            if any(t&h==t for h in covers):
                continue
            covers.append(t)
            if t.bit_count()<4:
                continue
            off=q^t
            if any(t&ab==t and off&ab!=off and off&both for ab,both in pairs):
                return False
        return all(visit(t) for t in covers)
    result=all(visit(q) for q in facets0)
    # Independent test at the distinguished simplex.
    f=(1<<n)-1
    off=alls^f
    blocked=any(f&ab==f and off&ab!=off and off&both for ab,both in pairs)
    assert blocked==any(not (a&b) for a,b in combinations(edges,2))
    return result,blocked

def triple_systems(n):
    # Distinguished disjoint triples 012 and 345, all other triples tried.
    a,b=7,56
    def compatible(x,y):
        return (x&y).bit_count() in (0,2)
    choices=[sum(1<<i for i in t) for t in combinations(range(n),3)]
    choices=[e for e in choices if compatible(a,e) and compatible(b,e)]
    def rec(chosen,candidates,covered):
        if covered==(1<<n)-1:
            yield chosen
        for i,e in enumerate(candidates):
            rest=[f for f in candidates[i+1:] if compatible(e,f)]
            yield from rec(chosen+[e],rest,covered|e)
    yield from rec([a,b],choices,a|b)

def triple_audit(n):
    # Test each component for a common two-element core or a fractional vertex.
    count=Counter()
    for edges in triple_systems(n):
        edges=set(edges)
        integral=True
        while edges:
            e=next(iter(edges))
            component={u for u in edges if u&e}
            assert all(a&b for a,b in combinations(component,2))
            edges-=component
            assert all(not a&b for a in edges for b in component)
            common=e
            union=e
            for f in component:
                common&=f
                union|=f
            if common.bit_count()>=2:
                continue
            omitted=[union^u for u in component]
            t=len(omitted)
            assert union.bit_count()==4 and t>=3
            assert all(x.bit_count()==1 for x in omitted)
            # Positive coordinates at the omitted sites all equal 1/(t-1).
            # The t tight equations on them have matrix 11' - I, determinant ±(t-1).
            assert all(sum(bool(x&u) for x in omitted)==t-1 for u in component)
            integral=False
        count['stars' if integral else 'fractional']+=1
    return count

if __name__=='__main__':
    for n in range(4,9):
        count=Counter()
        for edges in marked_graphs(n):
            sharp_proper,blocked=audit_covers(n,edges)
            assert sharp_proper==predicted(n,edges), (n,edges)
            count['minimal' if sharp_proper and blocked else 'sharp' if sharp_proper else 'lower']+=1
        print('graph',n,dict(count),flush=True)
    for n in range(6,10):
        print('triple',n,dict(triple_audit(n)),flush=True)
