/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Explicit bounds on the Zhang--Zagier essential minimum
-/
module

import Batteries.Util.ProofWanted
public import MathlibExt.NumberTheory.Height.ZhangZagier
public import MathlibExt.NumberTheory.Height.ZhangZagierBoundsDoche2001LeZhangZagierEssentialMinimum
public import MathlibExt.NumberTheory.Height.ZhangZagierBoundsZhangZagierEssentialMinimumPos
public import MathlibExt.NumberTheory.Height.ZhangZagierBoundsZagier1993LeZhangZagierEssentialMinimum
public import MathlibExt.NumberTheory.Height.ZhangZagierBoundsZhangZagierEssentialMinimumLeDresden2003

@[expose] public section

namespace MathlibExt.NumberTheory.Height

/-!
# Explicit bounds on the Zhang--Zagier essential minimum

Three upper bounds and Flammang's lower bound on algebraic integers remain wishlist statements.
The imported modules prove positivity, Zagier's symbolic lower bound, Dresden's upper bound, and
Doche's lower bound on algebraic integers. Decimals denote exact rational numbers.
-/

/-- Doche's 2001 upper bound from *On the spectrum of the Zhang-Zagier height*.

Source: Christophe Doche, “On the spectrum of the Zhang-Zagier height,” Math. Comp. 70
(2001), no. 233, 419–430; also recorded in teorth/optimizationproblems,
`constants/82a.md`.
-/
public theorem_wanted zhangZagierEssentialMinimum_le_doche2001Spectrum :
    zhangZagierEssentialMinimum ≤ 0.25594

/-- Doche's 2001 upper bound from *Zhang-Zagier heights of perturbed polynomials*.

Source: Christophe Doche, “Zhang-Zagier heights of perturbed polynomials,” J. Théor.
Nombres Bordeaux 13 (2001), no. 1, 103–110; also recorded in
teorth/optimizationproblems, `constants/82a.md`.
-/
public theorem_wanted zhangZagierEssentialMinimum_le_doche2001Perturbed :
    zhangZagierEssentialMinimum ≤ 0.25444

/-- Grinsztajn's 2026 computation-based upper bound.

Source: Max Grinsztajn, “Code and certification data for an improved C82 Zhang-Zagier
bound,” GitHub repository (2026),
<https://github.com/maaxgrin/zhang-zagier-c82-bound>; also recorded in
teorth/optimizationproblems, `constants/82a.md`.
-/
public theorem_wanted zhangZagierEssentialMinimum_le_grinsztajn2026 :
    zhangZagierEssentialMinimum ≤ 0.2536331090204145

/-- **Flammang's lower bound for the Zhang–Zagier essential minimum.** For every real
$H < 0.24874$, only finitely many algebraic integers $\alpha$ satisfy
$h(\alpha) + h(1 - \alpha) \le H$, where $h$ is the absolute logarithmic Weil height.
Equivalently, $0.24874$ is at most the essential minimum of the Zhang–Zagier height
$h(\alpha) + h(1 - \alpha)$ on the algebraic integers: the supremum of the reals $H$ for which
only finitely many algebraic integers $\alpha$ have $h(\alpha) + h(1 - \alpha) \le H$. Decimals
denote exact rational numbers.

Source: Valérie Flammang, “On the Zhang-Zagier measure,” Int. J. Number Theory 14
(2018), no. 10, 2663–2671, Theorem 1, which is stated for algebraic integers only; also
recorded in teorth/optimizationproblems, `constants/82a.md`.
-/
public theorem_wanted flammang2018_le_zhangZagierEssentialMinimum :
    ∀ H : ℝ, H < 0.24874 →
      (zhangZagierSublevelSet H ∩ {α : AlgebraicClosure ℚ | IsIntegral ℤ α}).Finite

end MathlibExt.NumberTheory.Height
