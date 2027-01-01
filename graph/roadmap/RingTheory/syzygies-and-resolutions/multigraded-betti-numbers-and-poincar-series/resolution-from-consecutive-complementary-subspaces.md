# A bigraded resolution from consecutive complementary subspaces

Let $R=k[x,y]$ have the standard bigrading over a field $k$. Fix $m\ge2$, a vector space $E$ of dimension $2r$, and $r$-dimensional subspaces $K_{-1},K_0,\ldots,K_{m+1}$ of $E$ with $K_j\oplus K_{j+1}=E$ for $-1\le j\le m$. Put

$$
q_{-1}=(0,m+1),\qquad q_i=(i,m-i)\ (0\le i\le m),\qquad q_{m+1}=(m+1,0).
$$

For $0\le i\le m$ let $s_i=q_i+(1,1)$ and let $D_i$ be the kernel of addition from $K_{i-1}\oplus K_i\oplus K_{i+1}$ to $E$. Write $X^{(a,b)}=x^a y^b$ and $F(U,q)$ for the free module $R\otimes_k U$ with $U$ in degree $q$. Form the complex

$$
0\longrightarrow\bigoplus_{i=0}^m F(D_i,s_i)
\xrightarrow{d_2}\bigoplus_{j=-1}^{m+1}F(K_j,q_j)
\xrightarrow{d_1}F(E,(0,0))\longrightarrow M\longrightarrow0.
$$

Here $d_1$ sends $v\in K_j$ to $X^{q_j}v$, $M$ is its cokernel, and $d_2$ sends a triple $(v_{i-1},v_i,v_{i+1})\in D_i$ to the three entries $X^{s_i-q_j}v_j$ in the corresponding summands, with zeros elsewhere.

This is a minimal bigraded free resolution: it is exact and both differentials between free modules vanish modulo $(x,y)$. Each $D_i$ has dimension $r$. In nonnegative bidegrees the pieces of $M$ are $E$ below total degree $m$, $E/K_i$ at $q_i$ for $0\le i\le m$, and zero above total degree $m$.

## Depends on

- [Multigraded modules over a polynomial ring](multigraded-polynomial-modules/multigraded-polynomial-module.md)
- [Multigraded free resolution](multigraded-free-modules-and-graded-free-resolut/multigraded-free-resolution.md)
- [Multigraded free module](multigraded-free-modules-and-graded-free-resolut/multigraded-free-module.md)
- [Quotient module](../../../Algebra/modules/quotient-module.md)

## Proof depends on

- [Exact pairs of maps](../../../Algebra/modules/exact-sequence-groups.md)
- Each nonnegative bidegree of the polynomial ring has a single monomial basis vector.
- A vector has a unique decomposition in two complementary subspaces.

## Expansion

Check the conventions on free shifts and degree-zero maps. For a fixed bidegree order the active summands by index, including the two end summands. Eliminate the leftmost component of a relation using the first available triple.

## Sources

The resolution follows from the linked graded module conventions and direct sum decompositions.
