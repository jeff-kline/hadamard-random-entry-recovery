from itertools import combinations, product
from collections import Counter
from math import log
def example(n):
    if n!=12:
        return [[(-1)**(bin(i&j).count("1")) for j in range(n)] for i in range(n)]
    squares={x*x%11 for x in range(1,11)}
    return [[1]*12]+[[1]+[1 if (j-i)%11 in squares else -1 for j in range(11)] for i in range(11)]
def valid(H):
    return all(sum(x*y for x,y in zip(a,b))==0 for a,b in combinations(H,2))
def pack(H):
    return sum((v<0)<<j for j,v in enumerate(sum(map(list,H),[])))
for n in (2,4,8,12,16):
    H=example(n)
    assert valid(H)
    targets=set()
    for r in range(1,n+1):
        if n%r:continue
        for rows in combinations(range(n),r):
            classes={}
            for j in range(n):
                key=tuple(H[i][j]*H[rows[0]][j] for i in rows)
                classes.setdefault(key,[]).append(j)
            for cols in classes.values():
                if len(cols)*r!=n:continue
                Y=[row[:] for row in H]
                for i,j in product(rows,cols):Y[i][j]*=-1
                assert valid(Y)
                targets.add(pack(Y))
    print(n,1+len(targets),log(1+len(targets))*log(n)/n)
    if n>4:continue
    V=list(product((1,-1),repeat=n))
    F=[pack(A) for A in product(V,repeat=n) if valid(A)]
    freq=Counter(bin(z^pack(H)).count("1") for z in F)
    assert targets<={z for z in F if bin(z^pack(H)).count("1")<=n}-{pack(H)}
    print('hist',sorted(freq.items()))
    maximum=0
    for M in combinations(range(n*n),n*n//4):
        mask=sum(1<<i for i in M)
        assert len({z&mask for z in F})<len(F)
    for center in range(1<<(n*n)):
        hist=Counter(bin(z^center).count("1") for z in F)
        k=0
        for d in range(n*n+1):
            k+=hist[d]
            if d>=n:maximum=max(maximum,log(max(k,1))*log(n)/d)
    print('max',maximum)
