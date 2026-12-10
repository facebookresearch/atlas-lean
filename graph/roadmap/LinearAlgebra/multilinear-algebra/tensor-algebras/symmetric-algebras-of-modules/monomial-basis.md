# The monomial basis of a symmetric algebra

Given a commutative semiring $R$ and an $R$-basis $(b_i)_{i\in I}$ of a semimodule $M$, the underlying $R$-semimodule of $\operatorname{Sym}_R(M)$ has a basis indexed by functions $d:I\to\mathbb N$ with finite support. Its element at $d$ is the product

$$
\prod_{i\,\in\,\operatorname{supp}(d)}\iota(b_i)^{d(i)}.
$$

The zero exponent function labels the empty product, namely $1$. A basis expansion is a finite $R$-linear combination of these products, even when the original basis is infinite.

## Sources

- George M. Bergman, [*Tensor algebras, exterior algebras, and symmetric algebras*](https://math.berkeley.edu/~gbergman/grad.hndts/OX+ext+sym.pdf), Math 250B, Spring 1997, PDF of 24 September 2025, Theorem 5, p. 4, for products of basis elements in nondecreasing order over a commutative ring, with the exponent description for a finite basis. The declaration uses finitely supported exponents for every index set and allows semirings.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Module.Basis.symmetricAlgebra](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/SymmetricAlgebra/Basis.lean#L71 "Module.Basis.symmetricAlgebra").
