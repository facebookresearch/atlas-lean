# Realization of the mod-2 square axioms by higher cup products

Use singular cochains of CW pairs with coefficients in $\mathbb F_2$ and
zero cochain groups in negative degrees. By higher cup products we mean
natural bilinear maps

$$
\smile_j:C^p(X,A)\times C^q(X,A)\longrightarrow C^{p+q-j}(X,A)
\qquad (p,q,j\ge 0)
$$

with $\smile_0$ the ordinary cup product, satisfying the following identity
for cochains $a,b$ of degrees $p,q$ and coboundary $d$, with $\smile_{-1}=0$:

$$
d(a\smile_j b)=da\smile_j b+a\smile_j db+a\smile_{j-1}b+b\smile_{j-1}a.
$$

Steenrod and Epstein (Chapter VII) construct higher cup products and state
that for all integers $n,i\ge 0$ and every relative $n$-cocycle $a$, the rule

$$
S^i([a])=\begin{cases}
[a\smile_{n-i}a] & i\le n,\\
0 & i>n
\end{cases}
$$

is well defined and gives a family satisfying the [square axioms](steenrod-square-axioms.md).
They also state that these operations commute with suspension on reduced
cohomology and that $S^1$ is the connecting map for the coefficient sequence
$0\to\mathbb Z/2\xrightarrow{1\mapsto 2}\mathbb Z/4\to\mathbb Z/2\to 0$,
where the surjection is reduction modulo $2$.

## Depends on

- [Axioms for a family of mod-2 squares](steenrod-square-axioms.md)
- [Relative singular cohomology](../../homology-cohomology/relative-cohomology.md): relative cochains and coboundaries.
- [The cup product](../../homology-cohomology/cup-product.md): the product of index zero.
- [Cohomology operations](../unstable-to-stable-and-serre-finiteness/cohomology-operation.md): stability under suspension.
- [Short exactness of coefficient cochains for projective chains](../../../../CategoryTheory/homological-algebra/complexes-and-homology/hom-complexes-and-coefficients/exact-hom-cochain-sequences-in-both-input-direct/hom-cochain-complex-coefficient-functor-2.md)

## Proof depends on

- [The singular chain complex](../../homology-cohomology/singular-chain-complex-functor.md)
- [The Eilenberg–Zilber theorem](../../homology-cohomology/eilenberg-zilber-theorem.md)
- [The cohomology long exact sequence of a pair](../../homology-cohomology/cohomology-long-exact-sequence-pair.md)

## Expansion

- A natural equivariant diagonal $W\otimes_{\mathbb Z} C_*(X)\to C_*(X)\otimes_{\mathbb Z} C_*(X)$ for a free resolution $W$ of $\mathbb Z$ over $\mathbb Z[C_2]$, with $C_2$ acting trivially on $C_*(X)$ in the domain and by graded interchange in the codomain.
- Independence of the self-products from the cocycle representative and additivity on cohomology.
- Compatibility of the self-products with the connecting maps of pairs and with suspension.
- The normalization $[a\smile_n a]=[a]$ in degree $n$.
- The relative Cartan formula for these self-products.
- The cochain comparison of the degree-one operation with the coefficient connecting map.

## Sources

- [N. E. Steenrod and D. B. A. Epstein, *Cohomology Operations* (Chapter I, Sections 1–2, and Chapter VII)][steenrodEpstein1962] (not read; unverified).
