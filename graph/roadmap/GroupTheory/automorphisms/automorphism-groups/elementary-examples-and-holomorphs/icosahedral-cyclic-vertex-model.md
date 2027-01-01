# A cyclic vertex model of the regular icosahedron

Let $\varphi=(1+\sqrt5)/2$ and $q=1+\varphi^2$. Use the regular icosahedron with vertices $(\pm1,\pm\varphi,0)$, $(0,\pm1,\pm\varphi)$, and $(\pm\varphi,0,\pm1)$ in $\mathbb R^3$, with the signs chosen independently. Every vertex has squared norm $q$.

For any vertex $p$, there are five vertices $u_i$ indexed by $i\in\mathbb Z/5\mathbb Z$ such that $p,-p$ and all $u_i,-u_i$ are the twelve distinct vertices. With $\cdot$ denoting the Euclidean inner product, $p\cdot u_i=\varphi$ for every $i$, and for distinct indices $i,j$ one has $u_i\cdot u_j=\varphi$ when $j-i=\pm1$ and $u_i\cdot u_j=-\varphi$ when $j-i=\pm2$. Distinct vertices share an edge exactly when their inner product is $\varphi$. Three distinct vertices form a face exactly when all three pairwise inner products are $\varphi$.

## Proof

Cyclic coordinate permutations and independent coordinate sign changes preserve the vertex set and act transitively on it. It is therefore enough to take $p=(0,1,\varphi)$. Take the following list in index order from $0$ to $4$:

$$
(0,-1,\varphi),\quad (\varphi,0,1),\quad (1,\varphi,0),\quad (-1,\varphi,0),\quad (-\varphi,0,1).
$$

The list, its negatives, and $p,-p$ exhaust the vertex set without repetition. Substitution using $\varphi^2=\varphi+1$ gives the stated inner products. In particular, the inner product of any two distinct vertices is at most $\varphi$, and each vertex has exactly five partners attaining $\varphi$.

If distinct vertices $a,b$ have inner product $\varphi$, the linear functional with vector $a+b$ takes the value $q+\varphi$ at both and at most $2\varphi$ at every other vertex. Since $q>\varphi$, the segment joining them is an exposed edge. There are $12\cdot5/2=30$ such edges, exhausting the $20\cdot3/2=30$ edges of the icosahedron. Likewise, if three distinct vertices $a,b,c$ have all three pairwise inner products equal to $\varphi$, the functional with vector $a+b+c$ takes the value $q+2\varphi$ at those three and at most $3\varphi$ elsewhere. They form a nondegenerate equilateral triangle and hence an exposed face. Conversely, the three sides of each triangular face are edges, so their endpoint inner products equal $\varphi$.

## Sources

- B. Howard, J. Millson, A. Snowden and R. Vakil, [*A description of the outer automorphism of $S_6$, and the invariants of six points in projective space*](https://arxiv.org/pdf/0710.5916v1), *Journal of Combinatorial Theory, Series A* 115 (2008), 1296–1303; §1.3, p. 2 of the linked 2007 preprint, gives the coordinate realization used here.

## Remarks

The linked 2007 preprint is an earlier version of the 2008 journal article. The inner-product table and incidence test are derived here from its coordinates.
