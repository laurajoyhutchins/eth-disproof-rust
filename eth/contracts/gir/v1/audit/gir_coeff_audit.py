"""Independent toy translation of GirGeographicCount/GirLinear at PR #536.
Not a Lean replay. Checks all eta for d=0; selected eta for d=1.
"""
from itertools import product, combinations
from collections import Counter
import random, json

def words(n): return product((0,1),repeat=n)
def add(a,b):
    c=Counter(a); c.update(b); return {e:v for e,v in c.items() if v}
def scale(a,v): return {e:c*v for e,c in a.items() if c*v}
def mul(a,b):
    c=Counter()
    for e,v in a.items():
        for f,w in b.items(): c[tuple(x+y for x,y in zip(e,f))]+=v*w
    return {e:v for e,v in c.items() if v}
def prod(ps,z):
    a={z:1}
    for p in ps: a=mul(a,p)
    return a

def swap(s,l,r): return tuple(y if b else x for b,x,y in zip(s,l,r)),tuple(x if b else y for b,x,y in zip(s,l,r))
def disj(s,t): return not any(a and b for a,b in zip(s,t))
def signed(s,f): return sum((-1)**sum(w)*f(w) for w in words(len(s)) if all(a<=b for a,b in zip(w,s)))
def coeff(s,t,d): return signed(s,lambda w: int(sum(w)>d and disj(w,t) and sum(a and not b for a,b in zip(s,t))>d))

def audit(xs,ys,edges,blocks,k,d,cap,eta_limit=None):
    # edge tuple (row,var,sign,block,mask); block labels are derived from endpoints
    u=2*k; z=(0,)*u; n=len(xs); g=2; keys=[w for w in words(u) if sum(w)<=d]
    assert all(len(set(e[1] for e in edges if e[0]==r))==sum(e[0]==r for e in edges)<=3 for r in range(len(ys)))
    assert all(sum(e[1]==v for e in edges)<=3 for v in range(n))
    bs=[[e for e in edges if e[3]==b] for b in range(blocks)]
    labels=[swap(b[0][4],xs[b[0][1]],ys[b[0][0]]) for b in bs]
    assert all(len(set(e[4] for e in b))==len(b) and all(sum(e[4])==k and swap(e[4],xs[e[1]],ys[e[0]])==labels[i] for e in b) for i,b in enumerate(bs))
    terms=[[(t[1],coeff(e[4],t[4],d),tuple(int(a!=b) for a,b in zip(ys[e[0]],xs[t[1]]))) for t in bs[e[3]] if coeff(e[4],t[4],d)] for e in edges]
    assert all(all(xs[v][a] in (ys[e[0]][a],xs[e[1]][a]) for a in range(u)) for e,ts in zip(edges,terms) for v,c,deg in ts)
    assert sum(max([sum(deg) for v,c,deg in ts]+[0]) for ts in terms)<=u*cap
    def hints(b,x,side=lambda e:True): return tuple(sum(side(e) and disj(key,e[4]) and x[e[1]] for e in b) for key in keys)
    def fullhint(x):return tuple(hints(b,x) for b in bs)
    def part(i,eta,axis,remote,x):
        e=edges[i]; s=e[4]; h=dict(zip(keys,eta[e[3]])); c=0 if remote else signed(s,lambda w:h.get(w,0) if sum(w)<=d else 0)
        a={z:c} if c else {}
        for v,c,deg in terms[i]:
            if x[v] and (axis is None or bool(deg[axis])==remote): a=add(a,{deg:c})
        return a
    def direct(eta):
        out={}
        for x in words(n):
            if fullhint(x)!=eta:continue
            ps=[]
            for r in range(len(ys)):
                fs=[]
                for i,e in enumerate(edges):
                    if e[0]!=r:continue
                    a=part(i,eta,None,False,x)
                    fs.append(add({z:1},scale(a,-1)) if e[2] else a)
                ps.append(add({z:1},scale(prod(fs,z),-1)))
            out=add(out,prod(ps,z))
        return out
    domains=[range(len(b)+1) for b in bs for _ in keys]
    def unpack(flat):return tuple(tuple(flat[i*len(keys):(i+1)*len(keys)]) for i in range(blocks))
    all_eta=list(map(unpack,product(*domains)))
    if eta_limit is not None:
        # all attainable eta plus sample of impossible advice values
        actual=set(fullhint(x) for x in words(n)); other=[a for a in all_eta if a not in actual];all_eta=sorted(actual)+other[:eta_limit]
    # gamma enumeration restricted to componentwise feasible split of eta;
    # all other gamma are rejected by localChecks (including coincident labels).
    def gammas(eta):return map(unpack,product(*(range(v+1) for b in eta for v in b)))
    def axis_poly(eta,axis):
        acc={}; mask_count=0; nonzero_mask=0
        for gamma in gammas(eta):
            locals_by_color=[]
            for color in range(g):
                vs=[i for i in range(n) if xs[i][axis]==color]; candidates=[]
                for bits in words(len(vs)):
                    x=[0]*n
                    for v,b in zip(vs,bits):x[v]=b
                    good=True
                    for b,(l,r),ga,et in zip(bs,labels,gamma,eta):
                        if color==l[axis] and hints(b,x,lambda e:not e[4][axis])!=ga:good=False
                        if color==r[axis] and tuple(a+b for a,b in zip(ga,hints(b,x,lambda e:e[4][axis])))!=et:good=False
                    if good:candidates.append(x)
                locals_by_color.append(candidates)
            if not all(locals_by_color):continue
            for size in range(min(cap,len(edges))+1):
                for inds in combinations(range(len(edges)),size):
                    mask_count+=1; selected=set(inds); cluster_ps=[]
                    for color,candidates in enumerate(locals_by_color):
                        cp={}
                        for x in candidates:
                            ps=[]
                            for row in range(len(ys)):
                                if ys[row][axis]!=color:continue
                                fs=[]; any_sel=False
                                for i,e in enumerate(edges):
                                    if e[0]!=row:continue
                                    if i in selected:fs.append({z:-1 if e[2] else 1});any_sel=True
                                    else:
                                        a=part(i,eta,axis,False,x);fs.append(add({z:1},scale(a,-1)) if e[2] else a)
                                a=scale(prod(fs,z),-1);ps.append(a if any_sel else add({z:1},a))
                            for i in selected:
                                if xs[edges[i][1]][axis]==color:ps.append(part(i,eta,axis,True,x))
                            cp=add(cp,prod(ps,z))
                        cluster_ps.append(cp)
                    p=prod(cluster_ps,z)
                    assert all(e[axis]==size for e in p),('degree',axis,size,p)
                    nonzero_mask+=bool(p and size);acc=add(acc,p)
        return acc,mask_count,nonzero_mask
    metrics=Counter(etas=len(all_eta),copies=blocks,remote_terms=sum(sum(deg)>0 for ts in terms for v,c,deg in ts),axes_with_two_clusters=sum(len({x[a] for x in xs})==2 for a in range(u)))
    total=0
    for eta in all_eta:
        ref=direct(eta);owned={}; metrics['reference_nonzero_coefficients']+=len(ref);metrics['negative_coefficients']+=sum(v<0 for v in ref.values())
        for a in range(u):
            got,m,r=axis_poly(eta,a);want={e:v for e,v in ref.items() if e[a]<=cap}; assert got==want,('axis',eta,a,got,want)
            metrics['axis_comparisons']+=1;metrics['masks']+=m;metrics['nonzero_remote_masks']+=r
            own={e:v for e,v in got.items() if next((j for j,v in enumerate(e) if v<=cap),None)==a}; owned=add(owned,own)
            if own:metrics['nonempty_owned_axes']+=1;metrics['nonfirst_owned_axes']+=int(a>0)
        assert owned==ref,('owned',eta,owned,ref);metrics['owned_comparisons']+=1
        total+=sum(owned.values())
    oracle=sum(all(any(x[e[1]]==e[2] for e in edges if e[0]==r) for r in range(len(ys))) for x in words(n))
    # selected d=1 eta includes all attainable eta; impossible omitted contribute zero by construction
    assert total==oracle,(total,oracle)
    metrics['count']=total;return dict(metrics)

def planted(rng,k,d,copies):
    # Each copy has two distinct masks, both endpoint labels differing in all axes.
    # Each occupied slot supplies a distinct unit clause with random sign.
    xs=[];ys=[];edges=[]
    for b in range(copies):
        l=tuple(rng.randrange(2) for _ in range(2*k));r=tuple(1-x for x in l)
        masks=[w for w in words(2*k) if sum(w)==k];s,t=rng.sample(masks,2)
        for mask in [s,t]:
            x,y=swap(mask,l,r);v=len(xs);xs.append(x);row=len(ys);ys.append(y);edges.append((row,v,rng.randrange(2),b,mask))
    return xs,ys,edges

def cyclic(rng,n,k):
    xs=[tuple((i//(2**a))%2 for a in range(2*k)) for i in range(n)]
    counts=Counter();ys=[];rows=[];occ=Counter()
    for _ in range(rng.randint(1,3)):
        pool=[j for j in range(n) if occ[j]<3];row=rng.sample(pool,rng.randint(1,min(3,len(pool))))
        for j in row:occ[j]+=1
        ty=tuple(sorted(xs[j] for j in row));i=counts[ty];counts[ty]+=1;ys.append(tuple((i//(2**a))%2 for a in range(2*k)));rows.append(row)
    es=[];bmap={};rank=Counter();masks=[w for w in words(2*k) if sum(w)==k]
    for row,vs in enumerate(rows):
        for v in vs:
            pair=(xs[v],ys[row]);i=rank[pair];rank[pair]+=1;s=masks[i%len(masks)];key=(i//len(masks),swap(s,*pair));b=bmap.setdefault(key,len(bmap));es.append((row,v,rng.randrange(2),b,s))
    return xs,ys,es,len(bmap)

if __name__=='__main__':
    rng=random.Random(347);agg=Counter();cases=[]
    for t in range(20):
        k=2;d=0;c=1 if t<12 else 2;xs,ys,es=planted(rng,k,d,c)
        # Compute the actual support gate cap rather than a loose edge count.
        cap=(sum(max([sum(a!=b for a,b in zip(ys[row],xs[tv])) for tr,tv,ts,tb,tm in es if tb==block and coeff(mask,tm,d)]+[0]) for row,v,sign,block,mask in es)+2*k-1)//(2*k)
        m=audit(xs,ys,es,c,k,d,cap);agg.update(m);cases.append({'kind':'planted','k':k,'d':d,**m})
    for t in range(16):
        k=1 if t<8 else 2;d=0;n=rng.randint(2,4);xs,ys,es,c=cyclic(rng,n,k);cap=len(es)
        m=audit(xs,ys,es,c,k,d,cap);agg.update(m);cases.append({'kind':'cyclic','k':k,'d':d,**m})
    for t in range(4):
        k=3;d=1;c=1;xs,ys,es=planted(rng,k,d,c);cap=len(es)
        m=audit(xs,ys,es,c,k,d,cap,eta_limit=4);agg.update(m);cases.append({'kind':'planted','k':k,'d':d,**m})
    assert all(agg[key]>0 for key in ('remote_terms','axes_with_two_clusters','negative_coefficients','nonzero_remote_masks','nonfirst_owned_axes'))
    assert any(c['copies']>1 for c in cases)
    print(json.dumps({'seed':347,'cases':len(cases),'totals':dict(agg),'cases_detail':cases},indent=2))
