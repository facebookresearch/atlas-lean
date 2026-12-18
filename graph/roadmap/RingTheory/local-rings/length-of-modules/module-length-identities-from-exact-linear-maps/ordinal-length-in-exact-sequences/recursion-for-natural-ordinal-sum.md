# Recursion for the natural sum of ordinals

For ordinals $\alpha$ and $\beta$, write $\alpha\oplus\beta$ for their natural sum: align the finite lists of exponents in their base-$\omega$ Cantor normal forms, insert zero coefficients for missing exponents, and add the finite coefficients at each exponent. For a nonzero ordinal $\gamma$, let $e(\gamma)$ be the least exponent with a nonzero coefficient in its Cantor normal form. The natural sum satisfies the following recursion:

- $\alpha\oplus 0=\alpha$ and $0\oplus\beta=\beta$.
- For any ordinals $\alpha,\beta$, $(\alpha+1)\oplus\beta=(\alpha\oplus\beta)+1=\alpha\oplus(\beta+1)$, where $+1$ is the ordinal successor.
- If $\alpha$ and $\beta$ are both nonzero limit ordinals, then

$$
\alpha\oplus\beta=
\begin{cases}
\sup_{\xi<\alpha}(\xi\oplus\beta), & e(\alpha)\le e(\beta),\\
\sup_{\eta<\beta}(\alpha\oplus\eta), & e(\beta)<e(\alpha).
\end{cases}
$$

A nonzero limit ordinal is a nonzero ordinal that is not a successor.

## Depends on

None.

## Proof depends on

None.

## Sources

- Hans Schoutens, "The theory of ordinal length", Beitr. Algebra Geom. 57 (2016), 67–118, doi:10.1007/s13366-014-0229-z; arXiv:1309.6694v1, §12, Theorem 12.1, first equality, pp. 25–26.
