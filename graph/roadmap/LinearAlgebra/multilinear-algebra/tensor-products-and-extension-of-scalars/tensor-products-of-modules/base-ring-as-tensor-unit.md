# Tensoring with the base ring recovers the module

Let $R$ be a commutative ring with identity. For every $R$-module $M$, scalar multiplication induces an $R$-linear isomorphism

$$
R\otimes_R M\longrightarrow M,\qquad r\otimes m\longmapsto rm.
$$

It is the unique linear map with these values on elementary tensors.

## Sources

- Allen Altman and Steven Kleiman, *A Term of Commutative Algebra*, 1 September 2013, <https://web.mit.edu/18.705/www/13Ed.pdf>, Proposition (8.6)(2) and its proof, p. 49.
- The Stacks Project, revision 58aa526, Algebra, §10.12, unit isomorphism in <https://stacks.math.columbia.edu/tag/00CY>.
- The mathlib Community, *mathlib4*, revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [`TensorProduct.lid`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/TensorProduct/Associator.lean#L38 "TensorProduct.lid"), [`TensorProduct.lid_tmul`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/TensorProduct/Associator.lean#L48 "TensorProduct.lid_tmul").
