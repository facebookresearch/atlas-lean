/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Martingale.BurkholderSharp

/-! Tests for `MathlibExt.Probability.Martingale.BurkholderSharp`. -/

set_option autoImplicit false

namespace MathlibExtTest.BurkholderSharp

open MeasureTheory ProbabilityTheory
open MathlibExt.Analysis.BeurlingAhlfors (pstar)
open MathlibExt.Probability.Martingale.BurkholderBellman
open MathlibExt.Probability.Martingale.BurkholderSharp

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m0}

/-- Unconditional sharp Burkholder moment inequality for `p = 3` (`p* - 1 = 2`). -/
example [IsProbabilityMeasure μ] {f g ε : ℕ → Ω → ℝ}
    (hT : IsContractiveTransform ℱ f g ε) (hf : Martingale f ℱ μ)
    (hfp : ∀ n, MemLp (f n) (ENNReal.ofReal 3) μ) (N : ℕ) :
    ∫ ω, |g N ω| ^ (3 : ℝ) ∂μ ≤ (pstar 3 - 1) ^ (3 : ℝ) * ∫ ω, |f N ω| ^ (3 : ℝ) ∂μ :=
  integral_rpow_le_burkholder_sharp (by norm_num) hT hf hfp N

/-- Unconditional sharp Burkholder moment inequality for `p = 3/2` (`p* - 1 = 2`). -/
example [IsProbabilityMeasure μ] {f g ε : ℕ → Ω → ℝ}
    (hT : IsContractiveTransform ℱ f g ε) (hf : Martingale f ℱ μ)
    (hfp : ∀ n, MemLp (f n) (ENNReal.ofReal (3 / 2)) μ) (N : ℕ) :
    ∫ ω, |g N ω| ^ ((3 : ℝ) / 2) ∂μ ≤
      (pstar (3 / 2) - 1) ^ ((3 : ℝ) / 2) * ∫ ω, |f N ω| ^ ((3 : ℝ) / 2) ∂μ :=
  integral_rpow_le_burkholder_sharp (by norm_num) hT hf hfp N

/-- Unconditional `eLpNorm` form for all `p > 1`. -/
example [IsFiniteMeasure μ] {p : ℝ} (hp : 1 < p) {f g ε : ℕ → Ω → ℝ}
    (hT : IsContractiveTransform ℱ f g ε) (hf : Martingale f ℱ μ)
    (hfp : ∀ n, MemLp (f n) (ENNReal.ofReal p) μ) (N : ℕ) :
    eLpNorm (g N) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (pstar p - 1) * eLpNorm (f N) (ENNReal.ofReal p) μ :=
  eLpNorm_le_burkholder_sharp hp hT hf hfp N

#print axioms burkholderSharpCertificate
#print axioms burkholderSharpCertificate_growth
#print axioms integral_rpow_le_burkholder_sharp
#print axioms rpow_integral_le_burkholder_sharp
#print axioms eLpNorm_le_burkholder_sharp

end MathlibExtTest.BurkholderSharp
