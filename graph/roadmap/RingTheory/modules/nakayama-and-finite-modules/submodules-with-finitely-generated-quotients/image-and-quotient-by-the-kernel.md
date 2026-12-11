# Finite generation of the image tests the quotient by the kernel

Let $R$ be a unital ring and let $f:M\to N$ be an $R$-linear map of left $R$-modules. The image $f(M)$ is a finitely generated submodule of $N$ if and only if $M/\ker f$ is a finitely generated $R$-module.

This condition imposes neither finite generation on $\ker f$ nor surjectivity of $f$ onto $N$.

## Related results

- [First isomorphism theorem for modules](../../../../Algebra/modules/first-isomorphism-theorem-modules.md)

## Sources

- A. Altman and S. Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, (4.6.1), p. 19, for the identification of the quotient by the kernel with the image in the commutative-ring case.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Submodule.range_fg_iff_ker_cofg](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Finiteness/Cofinite.lean#L81 "Submodule.range_fg_iff_ker_cofg").
