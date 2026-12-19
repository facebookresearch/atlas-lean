# Ordinary weight spaces of a Lie algebra action

Let $R$ be a commutative ring, $L$ a Lie algebra over $R$, and $V$ an $L$-module over $R$. A function $\chi:L\to R$ specifies the Lie submodule

$$
V[\chi]=\{v\in V:\ x\cdot v=\chi(x)v\text{ for every }x\in L\}.
$$

For a Cartan subalgebra $\mathfrak h$, take $L=\mathfrak h$ acting by restriction and $\chi=\lambda$ for the chosen functional on $\mathfrak h$. The defining condition is simultaneous ordinary eigenspace membership, with no finite-dimensionality assumption.

## Sources

Source: The mathlib Community, *mathlib4* at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [`LieModule.weightSpace`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Lie/Weights/Basic.lean#L61 "LieModule.weightSpace") and [`LieModule.mem_weightSpace`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Lie/Weights/Basic.lean#L65 "LieModule.mem_weightSpace"), lines 61–66.
