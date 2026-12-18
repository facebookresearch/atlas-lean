# A basis identifies the symmetric algebra with a polynomial algebra

Suppose $R$ is a commutative semiring and $(b_i)_{i\in I}$ is an $R$-basis of the semimodule $M$. There is an $R$-algebra isomorphism

$$
\operatorname{Sym}_R(M)\;\cong\;R[X_i\mid i\in I]
$$

that identifies the canonical image of $b_i$ with the variable $X_i$. The index set need not be finite: each polynomial still uses only finitely many variables.

## Sources

- George M. Bergman, [*Tensor algebras, exterior algebras, and symmetric algebras*](https://math.berkeley.edu/~gbergman/grad.hndts/OX+ext+sym.pdf), Math 250B, Spring 1997, PDF of 24 September 2025, Theorem 5, pp. 3–4, for a free module on an arbitrary basis over a commutative ring; the pinned construction allows a commutative semiring.
- The Stacks Project, *Commutative Algebra*, [Tag 00DM](https://stacks.math.columbia.edu/tag/00DM), revision `58aa52616ac4dd2abbe09658e4f090f126371076`, §10.13, finite free example following the definition of the symmetric algebra.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [SymmetricAlgebra.equivMvPolynomial](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/SymmetricAlgebra/Basis.lean#L47 "SymmetricAlgebra.equivMvPolynomial").
