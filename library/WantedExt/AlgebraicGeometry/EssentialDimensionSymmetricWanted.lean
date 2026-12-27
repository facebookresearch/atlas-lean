/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.FieldTheory.EssentialDimensionSymmetricFive
public import MathlibExt.FieldTheory.EssentialDimensionSymmetricFour
public import MathlibExt.AlgebraicGeometry.EssentialDimensionSymmetricBuhlerReichstein1997UpperBoundWanted
public import MathlibExt.AlgebraicGeometry.EssentialDimensionSymmetricEdSnSixWanted

@[expose] public section

namespace MathlibExt.FieldTheory.EssentialDimensionSymmetricWanted

open MathlibExt.FieldTheory.EssentialDimensionSymmetric

/-!
# Catalogue bounds for the essential dimension of symmetric groups

The remaining frozen catalogue bound for `C₇₉ = lim sup (ed_ℂ(Sₙ) / n)` as a proof
request against `edSn` and `essDimRatio`, the descent parameter count
of the general polynomial `Xⁿ - a₁Xⁿ⁻¹ + ⋯ + (-1)ⁿaₙ` formalized in the
provider.

Scope: the catalogue defines `ed_ℂ(Sₙ)` as this Tschirnhaus parameter
count, noting Buhler--Reichstein's theorem that it equals the essential
dimension. The formalization covers the general-polynomial formulation
only: arbitrary `Sₙ`-torsors, versal torsors, and the
Buhler--Reichstein equivalence are not formalized. The elementary bound
`edSn n ≤ n`, hence `C₇₉ ≤ 1`, is proved in the provider; the sharper
bound below is recorded as a proof request.
`buhlerReichstein1997UpperBound_wanted` is proved in
`MathlibExt.AlgebraicGeometry.EssentialDimensionSymmetricBuhlerReichstein1997UpperBoundWanted`.
`edSn_six_wanted` is proved in
`MathlibExt.AlgebraicGeometry.EssentialDimensionSymmetricEdSnSixWanted`.
-/

/-- **Essential dimension of the symmetric group on seven letters.** Write
$\operatorname{ed}(S_n)$ for the essential dimension of the symmetric group $S_n$ over
$\mathbb{C}$ in the general-polynomial sense: the least transcendence degree over $\mathbb{C}$
of a subfield $F_0$ of the coefficient field $\mathbb{C}(a_1, \dots, a_n)$ of the general
polynomial of degree $n$ over which that polynomial descends up to Tschirnhaus transformation.
Then $\operatorname{ed}(S_7) = 4$.

Source: Duncan (2010), *Essential dimensions of `A₇` and `S₇`*,
exact value `ed_ℂ(S₇) = 4`. Buhler--Reichstein's general bounds give
only `3 ≤ ed_ℂ(S₇) ≤ 4` here. -/
theorem_wanted edSn_seven_wanted : edSn 7 = 4

/-- **Conjectured asymptotic essential-dimension ratio of the symmetric groups.** Let
$\operatorname{ed}_{\mathbb{C}}(S_n)$ be the essential dimension of the symmetric group
$S_n$ over $\mathbb{C}$ in the general-polynomial Tschirnhaus-parameter sense (`edSn n`), and
let $C_{79} = \limsup_{n \to \infty} \operatorname{ed}_{\mathbb{C}}(S_n) / n$
(`essDimRatio`). The conjecture is that $C_{79} = 1$.

The upper bound `essDimRatio ≤ 1` is proved in
`MathlibExt.FieldTheory.EssentialDimensionSymmetric`. As of 13 December 2026, *Optimization
Constants in Mathematics* (constant 79a, commit `e43a740f04d2439fee8818e1def909ad3f679ae9`) and
Edens and Reichstein (2024, §1)
record the established characteristic-zero range $1/2 \le C_{79} \le 1$, note that
$\operatorname{ed}_{\mathbb{C}}(S_n)$ is open for every $n \ge 8$, and state that it is
widely believed that $\operatorname{ed}_{\mathbb{C}}(S_n) = n - 3$ for every $n \ge 5$,
which implies $C_{79} = 1$. This `theorem_wanted` target neither proves nor assumes the
conjecture.

Source: J. Buhler and Z. Reichstein, *On the essential dimension of a finite group*, Compositio
Mathematica **106**(2) (1997), 159–179, https://doi.org/10.1023/A:1000144403695; A. Duncan,
*Essential dimensions of $A_7$ and $S_7$*, Mathematical Research Letters **17**(2) (2010),
263–266, https://doi.org/10.4310/MRL.2010.v17.n2.a5; O. Edens and Z. Reichstein, *Essential
dimension of symmetric groups in prime characteristic*, Comptes Rendus. Mathématique **362**
(2024), 639–647, https://doi.org/10.5802/crmath.577; D. Davis, P. Ivanisvili, T. Tao and
contributors, *Optimization Constants in Mathematics* (2026), constant 79a at commit
`e43a740f04d2439fee8818e1def909ad3f679ae9`,
https://github.com/teorth/optimizationproblems/blob/e43a740f04d2439fee8818e1def909ad3f679ae9/constants/79a.md. -/
public theorem_wanted essDimRatio_eq_one : essDimRatio = 1

end MathlibExt.FieldTheory.EssentialDimensionSymmetricWanted
