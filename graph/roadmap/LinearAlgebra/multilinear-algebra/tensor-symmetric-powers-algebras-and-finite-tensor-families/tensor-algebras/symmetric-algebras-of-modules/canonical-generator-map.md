# The canonical linear map into the symmetric algebra

For a commutative semiring $R$ and an $R$-semimodule $M$, the canonical $R$-linear map $\iota:M\to\operatorname{Sym}_R(M)$ sends $x$ to the congruence class of its degree-one tensor. In particular, the map being specified is the composite

$$
M\longrightarrow T_R(M)\longrightarrow\operatorname{Sym}_R(M),
$$

with the second arrow the quotient map. No basis for $M$ is part of the construction.

## Sources

- J. S. Milne, [*A Primer of Commutative Algebra*](https://www.jmilne.org/math/xnotes/CA.pdf), v4.03 (23 March 2020), §10, p. 43, the map from the module to the symmetric algebra in the displayed universal property; the source assumes a commutative ring.
- George M. Bergman, [*Tensor algebras, exterior algebras, and symmetric algebras*](https://math.berkeley.edu/~gbergman/grad.hndts/OX+ext+sym.pdf), Math 250B, Spring 1997, PDF of 24 September 2025, Theorem 4 and its proof, p. 3, for the degree-one map over a commutative ring.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [SymmetricAlgebra.ι](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/SymmetricAlgebra/Basic.lean#L60 "SymmetricAlgebra.ι").
