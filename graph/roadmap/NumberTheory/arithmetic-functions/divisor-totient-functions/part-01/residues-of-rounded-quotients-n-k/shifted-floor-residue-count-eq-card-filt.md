# Shifted residue counts by natural division

Let $n,u,a,b$ be natural numbers with $b>0$,
let $\nu$ be real with $n-\nu=u/b$, and let $r$ be an integer and $m$ a natural number.
Write $\mathcal N_{n,\alpha,\nu,r,m}$ for the number of integers $k$ with $1\le k\le n$ and
$\lfloor(n-\nu)/k+\alpha\rfloor\equiv r\pmod m$, where congruence modulo zero means equality.
At shift $\alpha=a/b$, the count is

$$\mathcal N_{n,a/b,\nu,r,m} = \#\{1\le k\le n :
  \lfloor(u+ak)/(bk)\rfloor\equiv r\pmod m\}.$$

The quotient inside the congruence is computed by natural-number division.
