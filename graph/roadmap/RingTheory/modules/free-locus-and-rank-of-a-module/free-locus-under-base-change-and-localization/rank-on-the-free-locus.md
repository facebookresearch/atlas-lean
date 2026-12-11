# Stalk rank is locally constant on the free locus

Let $M$ be a finitely presented module over a commutative ring $R$ with identity. On the set $U_R(M)$ of primes where the stalk is free, define $r(\mathfrak p)$ to be the rank of $M_{\mathfrak p}$ over $R_{\mathfrak p}$. This function to the natural numbers is locally constant for the subspace topology on $U_R(M)$: every point in the locus has a neighborhood there on which $r$ has one value. The value need not be the same throughout $U_R(M)$, and no assertion is made about the rank off that locus.

## Sources

- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, Proposition (12.24)(2), p. 75, for preserving the given finite free rank on a principal localization; Theorem (13.51)(5), p. 83, for constant-rank neighborhoods in its projective-module criterion. The pinned result restricts the rank function to the free locus of any finitely presented module.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Module.isLocallyConstant_rankAtStalk_freeLocus](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Spectrum/Prime/FreeLocus.lean#L182 "Module.isLocallyConstant_rankAtStalk_freeLocus").
