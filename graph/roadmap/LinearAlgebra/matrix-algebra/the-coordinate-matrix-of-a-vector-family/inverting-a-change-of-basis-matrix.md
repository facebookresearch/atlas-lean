# Inverting a change of basis matrix

Let $R$ be a commutative ring with identity and let $M$ be an $R$-module.
Suppose $(b_i)_{i\in I}$ and $(c_i)_{i\in I}$ are bases of $M$ indexed by the
same finite set $I$ with decidable equality. Define the matrices $C,D$ over $R$
by putting coordinates in columns:

$$
c_j=\sum_{i\in I} C_{ij} b_i,\qquad b_j=\sum_{i\in I} D_{ij} c_i.
$$

Then $C$ is invertible with inverse $D$: $CD=DC=1_I$, the identity matrix on
$I$. This includes the empty index set, for which the unique matrix is the
identity.

## Sources

- Mathlib, [`Module.Basis.invertibleToMatrix`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/Basis.lean#L254-L262).
