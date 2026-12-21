# Extending a linear map out of the generators

Let $R$ be a commutative semiring, $M$ an $R$-semimodule, and $A$ a commutative $R$-algebra (a commutative semiring with the specified scalar map). Each $R$-linear map $f:M\to A$ has a unique extension to an $R$-algebra homomorphism $\widetilde f:\operatorname{Sym}_R(M)\to A$ with $\widetilde f\circ\iota=f$. Thus extension and restriction along $\iota$ are inverse bijections between these two sets of maps.

## Sources

- J. S. Milne, [*A Primer of Commutative Algebra*](https://www.jmilne.org/math/xnotes/CA.pdf), v4.03 (23 March 2020), §10, p. 43, the universal property for commutative algebras over a ring.
- George M. Bergman, [*Tensor algebras, exterior algebras, and symmetric algebras*](https://math.berkeley.edu/~gbergman/grad.hndts/OX+ext+sym.pdf), Math 250B, Spring 1997, PDF of 24 September 2025, Theorem 4, p. 3, the clause for commutative target algebras; the pinned declaration also allows semirings.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [SymmetricAlgebra.lift](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/SymmetricAlgebra/Basic.lean#L99 "SymmetricAlgebra.lift").
