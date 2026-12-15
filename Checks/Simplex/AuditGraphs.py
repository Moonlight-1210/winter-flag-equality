"""An uncolored check of cost two, including nonbipartite edge graphs."""
from AuditSimplex import audit_covers
from collections import Counter
from itertools import combinations, permutations,product,chain, groupby

def canonical(n, edges):
    adj=[sum(e^(1<<i) for e in edges if e>>i&1) for i in range(n)]
    classes=[tuple(g) for _,g in groupby(sorted(range(n),key=lambda i:adj[i].bit_count()),
                                         key=lambda i:adj[i].bit_count())]
    return min(tuple(sorted((1<<p.index(i))|(1<<p.index(j))
                            for i,j in combinations(range(n),2) if adj[i]>>j&1))
               for order in product(*(permutations(g) for g in classes))
               for p in [tuple(chain.from_iterable(order))])

def all_graphs(n):
    graphs={()}
    for k in range(1,n+1):
        graphs={canonical(k+1, edges+tuple((1<<k)|(1<<i) for i in range(k) if nb>>i&1))
                for edges in graphs for nb in range(1<<k)}
        if k>=3:
            yield k+1,graphs

def colorable(mask,E):
    return any(not any(e&mask==e and (e&red in (0,e)) for e in E)
               for red in range(mask+1) if red&mask==red)

def extra_rows(n,E,adj):
    allv=(1<<n)-1
    out=[]
    # Fractional coordinates of an extreme point are 1/2 and each tight
    # component on them is nonbipartite. Test the actual rescaled slacks.
    for h in range(1,allv+1):
        if h.bit_count()<3:
            continue
        rest=h
        while rest:
            comp=rest&-rest
            last=0
            while last!=comp:
                last=comp
                for i in range(n):
                    if comp>>i&1:
                        comp|=adj[i]&rest
            if colorable(comp,E):
                break
            rest^=comp
        if rest:
            continue
        if any(not h&e for e in E):
            return None
        out.append((allv^h)|sum(1<<(n+j) for j,e in enumerate(E) if h&e==e))
    return out

def rule(n,E,adj):
    for i,j in combinations(range(n),2):
        a,b=adj[i],adj[j]
        if (a>>j&1) or not a&b or min(a.bit_count(),b.bit_count())<2:
            continue
        if a!=b or a.bit_count()!=2:
            return False
    for i,j,k in combinations(range(n),3):
        if (adj[i]>>j)&(adj[j]>>k)&(adj[k]>>i)&1:
            triangle=(1<<i)|(1<<j)|(1<<k)
            if any(not e&triangle for e in E):
                return False
    return True

if __name__=='__main__':
    for n,graphs in all_graphs(6):
        count=Counter()
        for edges in graphs:
            adj=[sum(e^(1<<i) for e in edges if e>>i&1) for i in range(n)]
            if not all(adj) or not any(not a&b for a,b in combinations(edges,2)):
                continue
            predicted=rule(n,edges,adj)
            rows=extra_rows(n,edges,adj)
            if rows is None:
                assert not predicted,(n,edges)
                count['not two-level']+=1
                continue
            sharp,blocked=audit_covers(n,edges,rows)
            assert blocked and predicted==sharp,(n,edges,rows,sharp,predicted)
            count['nonbip minimal' if sharp and rows else 'bip minimal' if sharp else 'lower']+=1
        print(n,len(graphs),dict(count),flush=True)
