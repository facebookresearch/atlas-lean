# Detecting finite generation of a module after extending scalars

Let $R\to T$ be a unital homomorphism of commutative rings for which $T$ is faithfully flat as an $R$-module. Let $M$ be an $R$-module. If finitely many elements span $T\otimes_R M$ as a $T$-module, then finitely many elements span $M$ as an $R$-module.

The $T$-action is on the first tensor factor. The hypothesis does not require the given generators to be pure tensors, and the conclusion does not require a basis of $M$.

## Sources

- J. S. Milne, [*A Primer of Commutative Algebra*](https://www.jmilne.org/math/xnotes/CA.pdf), v4.03 (23 March 2020), Corollary 11.10, p. 46, for this descent of module generators.
- Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [Module.Finite.of_finite_tensorProduct_of_faithfullyFlat](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Finiteness/Descent.lean#L35 "Module.Finite.of_finite_tensorProduct_of_faithfullyFlat").
