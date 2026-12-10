# Scalar extension back to an epi algebra recovers its modules

Let $R$ and $A$ be commutative semirings with identity and let $A$ be an epi $R$-algebra: multiplication $A\otimes_R A\to A$ is injective. Let $M$ be an additive commutative monoid equipped with compatible $R$- and $A$-semimodule structures, so restriction of the $A$-action along $R\to A$ gives the specified $R$-action. Scalar multiplication gives an $A$-linear isomorphism

$$A\otimes_R M\;\xrightarrow{\ \sim\ }\;M,\qquad a\otimes m\longmapsto a\cdot m.$$

On the tensor product $A$ acts on the first factor.

## Sources

- Silvana Bazzoni and Leonid Positselski, [*Matlis Category Equivalences for a Ring Epimorphism*](https://arxiv.org/pdf/1907.04973v1), arXiv:1907.04973v1 (11 July 2019), §1, first paragraph, p. 4, for the tensor isomorphism on left modules over a ring epimorphism. The pinned construction uses compatible semimodules over commutative semirings.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [TensorProduct.lid'](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Algebra/Epi.lean#L151 "TensorProduct.lid'").
