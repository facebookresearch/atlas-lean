# Maps preserving the coordinate axes and graphs of operators

Let $V,W$ be finite-dimensional vector spaces over a field $k$ and let $A_1,\ldots,A_d$ and $A'_1,\ldots,A'_d$ be endomorphisms of $V$ and $W$ respectively, with $d\ge0$. For an endomorphism $B$ write $\Gamma(B)=\{(v,Bv):v\in V\}$ when its domain is $V$, and likewise for $W$.

A linear map $T:V\oplus V\to W\oplus W$ takes each coordinate axis into the corresponding axis, the diagonal into the diagonal and $\Gamma(A_j)$ into $\Gamma(A'_j)$ for every $j$ if and only if

$$
T=f\oplus f,\qquad fA_j=A'_j f\quad(1\le j\le d)
$$

for a unique linear map $f:V\to W$. No invertibility or commutativity is required.

## Depends on

- [Linear map](../../../Algebra/modules/linear-map.md)
- [Representations of a finite quiver](../../../Algebra/associative-algebras/quiver-representations-gabriel/representation.md)

## Proof depends on

- A linear map from a direct sum is determined by its restrictions to the summands.

## Expansion

Check the convention for morphisms of loop representations. First use the axes and diagonal, then impose the remaining graph conditions.

## Sources

The argument uses the linked definitions of a linear map and a morphism of representations.
