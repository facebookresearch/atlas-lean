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
public import MathlibExt.NumberTheory.Height.ZhangZagierBoundsZhangZagierEssentialMinimumLeDoche2001Spectrum

@[expose] public section

namespace MathlibExt.NumberTheory.Height

/-!
# Explicit bounds on the Zhang--Zagier essential minimum

This module requests two further upper bounds. The imported results include positivity,
Zagier's symbolic lower bound, Dresden's upper bound and Doche’s lower bound on algebraic integers
and his spectrum upper bound. Decimals denote exact rational numbers.
-/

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

end MathlibExt.NumberTheory.Height
