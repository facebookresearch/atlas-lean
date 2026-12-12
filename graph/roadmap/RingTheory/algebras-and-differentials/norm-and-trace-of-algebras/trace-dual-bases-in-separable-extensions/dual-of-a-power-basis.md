# The trace-dual of a power basis from the minimal polynomial

Let $L/K$ be a finite separable extension with power basis $b=(1,\alpha,\ldots,\alpha^{n-1})$, where $n=[L:K]$. Let $f\in K[T]$ be the minimal polynomial of $\alpha$, and form the quotient **in $L[T]$**:

$$\frac{f(T)}{T-\alpha}=\sum_{i=0}^{n-1}c_iT^i.$$

For $0\le i<n$, the vector trace-dual to the $i$-th basis vector $\alpha^i$ is

$$b_i^\vee=\frac{c_i}{f'(\alpha)}.$$

Here $c_i$ is the coefficient of $T^i$, not of $T^{n-1-i}$. The denominator is the formal derivative of $f$ evaluated at $\alpha$ and is nonzero by separability. The extension need not be normal.

## Related results

- [The quotient by the chosen linear root factor](https://github.com/facebookresearch/atlas-lean/blob/0fa3fff82796283b1f5b6a18ada172673aa06723/graph/roadmap/FieldTheory/extensions-and-closure/minimal-polynomials-and-integrality/dividing-a-minimal-polynomial-by-a-root-factor/quotient-by-the-root-factor.md)

## Sources

- Keith Conrad, [*The Different Ideal*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/different.pdf), author PDF of September 28, 2025, Theorem 3.7, pp. 6–7, for the power-basis formula in the simple number field $\mathbb Q(\alpha)$. The pinned formula allows any finite separable field extension with the specified power basis.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Module.Basis.traceDual_powerBasis_eq](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Trace/Basic.lean#L604 "Module.Basis.traceDual_powerBasis_eq").
