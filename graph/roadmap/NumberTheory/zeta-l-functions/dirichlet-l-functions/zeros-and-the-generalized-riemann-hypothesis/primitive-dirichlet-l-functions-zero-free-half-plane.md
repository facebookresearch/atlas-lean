# Primitive Dirichlet L-functions have no zero of real part greater than 1/2

For every primitive Dirichlet character $\chi$ and every complex number $s$ with
$\operatorname{Re} s > 1/2$, $L(s, \chi) \ne 0$; for the trivial character modulo $1$, whose
L-function is the Riemann zeta function, the pole $s = 1$ is excluded.

As of 7 December 2026, this statement is not proved in this library. Sutherland's record, read on 7 December 2026, checks a Lean proof published as a source archive (sha256
9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc; Lean v4.33.1, Mathlib v4.33.1)
and says that "All checks have finished" and that "the five headline theorems depend only on the
three standard axioms".

## Depends on

- [Dirichlet character of a given modulus](../conductors-and-primitive-dirichlet-characters/is-dirichlet-character-modulus.md), for Dirichlet characters, of a positive modulus
- [Primitive characters at divisor levels](../conductors-and-primitive-dirichlet-characters/primitive-inducer.md), for primitive characters, those whose conductor is their level: the case $d = m$ of a primitive inducer
- [Meromorphic continuation of Hecke L-functions](../hecke-l-function-meromorphic-continuation.md), for the continued $L$-functions of the primitive characters other than the trivial character modulo $1$, on $\operatorname{Re} s > 1/2$, and, in its case $K = \mathbb{Q}$, $\chi = 1$, $\tau = 0$, for $\zeta$, the $L$-function of the trivial character modulo $1$, holomorphic on $\mathbb{C}$ except for a simple pole at $s = 1$

## Sources

- Formal proof: L. Alpöge's Lean library of 20 November 2026 at commit 40e56bab026552e089d7afcfeff08d2defb9c005 (archive hash 9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc, the sha256 of its source archive `lean.tar.gz`, as A. Sutherland's verification record, <https://math.mit.edu/~drew/grh/>, page last updated 27 November 2026, gives it), mirrored on branch `original` of https://github.com/leanprover-community/riemann-hypothesis (read on 7 December 2026). Its five main theorems are two forms of the Riemann hypothesis (`riemannHypothesis`, `riemannZeta_eq_zero_re`) and three forms of the generalized Riemann hypothesis for Dirichlet L-functions (`LFunction_ne_zero_of_half_lt_re`, `LFunction_eq_zero_re`, `LFunction_eq_zero_re_of_isPrimitive`). In their joint statement of 21 November 2026, the Lean FRO and the Mathlib Initiative write: "We hereby certify that both the statement and the proof of the Riemann Hypothesis are correct." (https://leanprover-community.github.io/blog/posts/riemann-hypothesis/); this certification and the checks of Sutherland's record are reported by those sources and were not run here. The paths cited below are those of the copy of the library at commit 79c751e0b0a5ea3bbfc20198c852fa85f28661e6 of the same repository (<https://github.com/leanprover-community/riemann-hypothesis/tree/79c751e0b0a5ea3bbfc20198c852fa85f28661e6>); that repository's README (read on 11 December 2026, at commit f2af39bd) says that the proof was originally published without a license and that the repository uses the Apache License 2.0. The statement of this page is not among those five theorems: in the library it is the internal proposition `Formalism.HC.ZeroFreeAll`, over the primitive characters `Formalism.HC.PChar` (`src/Formalism/SharpRestriction/RamificationFrobenius/TotientGaloisClasses/ExplicitFormulaErrorOfHostConditions.lean`, lines 11–18, and `.../TotientGaloisClasses/PrimePairSizeCondition.lean`, lines 7–11).
