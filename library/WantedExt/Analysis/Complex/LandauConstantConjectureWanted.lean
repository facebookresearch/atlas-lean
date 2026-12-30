/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Basic.ENNReal.Basic

/-!
# Rademacher's conjecture for Landau's constant

Records Landau's constant $L$ (in `ENNReal`, avoiding totalized `Real.sSup` truncation on
functions whose image contains arbitrarily large disks) and Rademacher's 1943 conjecture
(optimization constant `57b`) as a `theorem_wanted` target.
-/

@[expose] public section

namespace MathlibExt.Analysis.Complex.LandauConstantConjectureWanted

/-- **Largest covered disk radius of a holomorphic map on the unit disk.** For a function
$f : \mathbb{C} \to \mathbb{C}$, `landauRadius f` is the supremum in $[0, \infty]$
(`ENNReal`) of all $r \ge 0$ for which there exists $w \in \mathbb{C}$ such that the open disk
$B(w, r)$ is contained in $f(\mathbb{D})$, where $\mathbb{D} = \{z \in \mathbb{C} : |z| < 1\}$.
Taking the supremum in `ENNReal` ensures that maps whose image contains arbitrarily large disks
(such as $z \mapsto z / (1 - z)$) receive radius $+\infty$ rather than the totalized real default
$0$. -/
noncomputable def landauRadius (f : ℂ → ℂ) : ENNReal :=
  sSup {R : ENNReal | ∃ r : ℝ, 0 ≤ r ∧ R = ENNReal.ofReal r ∧
    ∃ w : ℂ, Metric.ball w r ⊆ f '' Metric.ball (0 : ℂ) 1}

/-- **Landau's constant.** The infimum in $[0, \infty]$ (`ENNReal`) of `landauRadius f` over all
functions $f : \mathbb{C} \to \mathbb{C}$ holomorphic on the open unit disk $\mathbb{D}$
with $f'(0) = 1$. (By Bloch's theorem and the identity map $z \mapsto z$, this infimum lies in
$[1/128, 1]$.) -/
noncomputable def landauConstant : ENNReal :=
  sInf {R : ENNReal | ∃ f : ℂ → ℂ,
    DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1) ∧ deriv f 0 = 1 ∧ R = landauRadius f}

/-- **Rademacher's constant.** The explicit real constant
$\Gamma(1/3) \Gamma(5/6) / \Gamma(1/6) \approx 0.54325896\ldots$ proved as an upper bound on
Landau's constant by Rademacher (1943). -/
noncomputable def rademacherValue : ℝ :=
  Real.Gamma (1 / 3) * Real.Gamma (5 / 6) / Real.Gamma (1 / 6)

/-- **Rademacher's conjecture for Landau's constant.** Landau's constant $L$ (`landauConstant`)
equals Rademacher's upper bound `ENNReal.ofReal rademacherValue`.

As of 13 December 2026, *Optimization Constants in Mathematics* (constant 57b, commit
`e43a740f04d2439fee8818e1def909ad3f679ae9`) records the published bounds
$1/2 + 10^{-335} < L \le \Gamma(1/3) \Gamma(5/6) / \Gamma(1/6)$ (Yanagihara, 1995;
Rademacher, 1943) and the computer-assisted lower-bound preprint $L > 0.51$ (Wikström,
arXiv:2609.23236, 19 September 2026), while Rademacher's conjecture remains open; this
`theorem_wanted` target neither proves nor assumes it.

Source: H. Rademacher, *On the Bloch–Landau constant*, Amer. J. Math. **65**(3) (1943), 387–390,
https://doi.org/10.2307/2371963; H. Yanagihara, *On the locally univalent Bloch constant*,
J. Analyse Math. **65** (1995), 1–17, https://doi.org/10.1007/BF02788763; B. Bhowmik and S. Sen,
*Improved Bloch and Landau constants for meromorphic functions*, Canad. Math. Bull. **66** (2023),
1269–1273; F. Wikström, *A computer-assisted lower
bound for Landau's constant*, arXiv:2609.23236 (19 September 2026, preprint); D. Davis,
P. Ivanisvili, T. Tao and contributors, *Optimization Constants in Mathematics* (2026), constant
57b at commit `e43a740f04d2439fee8818e1def909ad3f679ae9`,
https://github.com/teorth/optimizationproblems/blob/e43a740f04d2439fee8818e1def909ad3f679ae9/constants/57b.md. -/
public theorem_wanted rademacherLandauConjecture :
    landauConstant = ENNReal.ofReal rademacherValue

end MathlibExt.Analysis.Complex.LandauConstantConjectureWanted
