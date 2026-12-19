# Tensoring with the base semiring recovers the semimodule

Let $R$ be a commutative semiring. For every $R$-semimodule $M$, scalar multiplication induces an $R$-linear isomorphism

$$
R\otimes_R M\longrightarrow M,\qquad r\otimes m\longmapsto rm.
$$

## Sources

- Allen Altman and Steven Kleiman, *A Term of Commutative Algebra*, 1 September 2013, <https://web.mit.edu/18.705/www/13Ed.pdf>, Proposition (8.6)(2) and its proof, p. 49 (states it for modules over a commutative ring).
- The Stacks Project, revision 58aa526, Algebra, Lemma 10.12.3, unit isomorphism in <https://stacks.math.columbia.edu/tag/00CY> (states it for modules over a commutative ring).
- The mathlib Community, *mathlib4*, revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [`TensorProduct.lid`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/TensorProduct/Associator.lean#L38 "TensorProduct.lid"), [`TensorProduct.lid_tmul`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/TensorProduct/Associator.lean#L48 "TensorProduct.lid_tmul").
