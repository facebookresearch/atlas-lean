# Induction on elements of a symmetric algebra

Let $R$ be a commutative semiring, $M$ an $R$-semimodule, and $P$ a property of elements of $\operatorname{Sym}_R(M)$. To conclude that $P$ holds everywhere, it suffices that it holds on the images of all scalars and all elements of $M$, and that it passes from any two elements satisfying it both to their sum and to their product. There is no freeness or finite-generation assumption on $M$.

## Sources

- The Stacks Project, *Commutative Algebra*, [Tag 00DM](https://stacks.math.columbia.edu/tag/00DM), revision `58aa52616ac4dd2abbe09658e4f090f126371076`, §10.13, description of the generating products in the symmetric powers of a module over a commutative ring. The declaration states the induction principle for a semiring.
- George M. Bergman, [*Tensor algebras, exterior algebras, and symmetric algebras*](https://math.berkeley.edu/~gbergman/grad.hndts/OX+ext+sym.pdf), Math 250B, Spring 1997, PDF of 24 September 2025, §1, pp. 1–2, construction by generators and symmetric multilinearity, and Theorem 4, p. 3, for products in the commutative-ring setting.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [SymmetricAlgebra.induction](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/SymmetricAlgebra/Basic.lean#L63 "SymmetricAlgebra.induction").
