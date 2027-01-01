# An explicit dg resolution of the graded chain category

Let $K$ be a field, let $n\ge 1$ be an integer, and let $C_n$ be the graded chain category over $K$ with generating arrows $\alpha_{k,k+1}:k\to k+1$ of integer degrees $a_k$ for $1\le k<n$. Take the free graded $K$-linear path category $B_n$ with objects $1,\ldots,n$ and one arrow $\beta_{ij}:i\to j$ for each $1\le i<j\le n$. Morphisms are $K$-linear combinations of paths, including the empty path at each object. Write $xy$ for the composite that traverses $y$ first. Give each arrow degree $|\beta_{ij}|=1+\sum_{i\le k<j}(a_k-1)$, and give each path the sum of its arrow degrees. The differential is zero on identity paths, satisfies $d\beta_{ij}=\sum_{i<k<j}(-1)^{|\beta_{kj}|}\beta_{kj}\beta_{ik}$ on the arrows, and extends by $d(xy)=d(x)y+(-1)^{|x|}x\,d(y)$ for homogeneous $x$. The dg functor $B_n\to C_n$ that fixes the objects, sends $\beta_{i,i+1}$ to $\alpha_{i,i+1}$ for $1\le i<n$, and sends $\beta_{ij}$ to zero for $j>i+1$ is a quasi-equivalence: it induces an isomorphism on cohomology of each morphism complex and is the identity on objects.

## Depends on

- [The graded chain category with zero length-two products](radical-square-zero-graded-chain.md)

## Proof depends on

None.

## Sources

- F. Haiden, L. Katzarkov, and M. Kontsevich, "Flat surfaces and stability structures", Publ. Math. Inst. Hautes Études Sci. 126 (2017), 247–318, doi:10.1007/s10240-017-0095-y, §3.6, proof of Proposition 3.7, equations (3.35)–(3.37).
