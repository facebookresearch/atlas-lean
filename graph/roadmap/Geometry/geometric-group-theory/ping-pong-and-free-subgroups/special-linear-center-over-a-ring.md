# Central matrices in a special linear group over a commutative ring

Let $R$ be a commutative ring with identity and $J$ a finite index set with decidable equality. Write $I_J$ for the identity matrix indexed by $J$ and $Z(G)$ for the center of a group $G$. For any $M\in\mathrm{SL}_J(R)$,

$$
M\in Z(\mathrm{SL}_J(R))
\quad\Longleftrightarrow\quad
\text{there exists }r\in R\text{ with }r^{|J|}=1\text{ and }M=rI_J.
$$

This includes $J=\varnothing$, with $r^0=1$ for all $r$.

## Background

- [Special linear group over a commutative ring](special-linear-group.md)
- [Center of a group](../../../GroupTheory/group-basics/group-center.md)

## Sources

- Mathlib, [`Matrix.SpecialLinearGroup.mem_center_iff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/SpecialLinearGroup.lean#L369 "Matrix.SpecialLinearGroup.mem_center_iff").
