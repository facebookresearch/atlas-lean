/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Martingale.BurkholderBellman

/-! Tests for `MathlibExt.Probability.Martingale.BurkholderBellman`. -/

set_option autoImplicit false

namespace MathlibExtTest.BurkholderBellman

open MeasureTheory ProbabilityTheory
open MathlibExt.Probability.Martingale.BurkholderBellman
open MathlibExt.Analysis.BeurlingAhlfors (pstar)

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m0}

/-- `f` is a contractive transform of itself (`ε = 1`). -/
example {f : ℕ → Ω → ℝ} (hf : StronglyAdapted ℱ f) :
    IsContractiveTransform ℱ f f (fun _ _ => 1) where
  init _ := le_rfl
  step _ _ := by ring
  bound _ _ := by simp
  predictable _ := stronglyMeasurable_const
  measurable_zero := hf 0

/-- The `p = 2` bound, unconditional. -/
example [IsProbabilityMeasure μ] {f g ε : ℕ → Ω → ℝ} (hT : IsContractiveTransform ℱ f g ε)
    (hf : Martingale f ℱ μ) (hfp : ∀ n, MemLp (f n) 2 μ) (N : ℕ) :
    ∫ ω, g N ω ^ 2 ∂μ ≤ ∫ ω, f N ω ^ 2 ∂μ :=
  integral_sq_le hT hf hfp N

/-- The sharp bound from the two named properties of Burkholder's function. -/
example [IsProbabilityMeasure μ] {p : ℝ} (hp : 1 < p) (hM : BurkholderMajorizes p)
    (hZ : BurkholderZigzag p) {f g ε : ℕ → Ω → ℝ} (hT : IsContractiveTransform ℱ f g ε)
    (hf : Martingale f ℱ μ) (hfp : ∀ n, MemLp (f n) (ENNReal.ofReal p) μ) (N : ℕ) :
    ∫ ω, |g N ω| ^ p ∂μ ≤ (pstar p - 1) ^ p * ∫ ω, |f N ω| ^ p ∂μ :=
  integral_rpow_le_burkholder hp hM hZ hT hf hfp N

/-- The named properties are satisfiable: both hold at `p = 2`. -/
example : BurkholderMajorizes 2 ∧ BurkholderZigzag 2 :=
  ⟨burkholderMajorizes_two, burkholderZigzag_two⟩

/-- At `p = 2` Burkholder's function is `y² - x²`. -/
example : burkholderU 2 3 5 = 16 := by rw [burkholderU_two]; norm_num

/-- Burkholder's function vanishes at the origin and is nonpositive on the diagonal. -/
example {p : ℝ} (hp : 1 < p) (x : ℝ) : burkholderU p x x ≤ 0 :=
  burkholderU_nonpos hp le_rfl

/-- Young-type inequality used for the integrability of the slope term. -/
example : (2 : ℝ) ^ ((3 : ℝ) - 1) * 3 ≤ 2 ^ (3 : ℝ) + 3 ^ (3 : ℝ) :=
  rpow_sub_one_mul_le (by norm_num) (by norm_num) (by norm_num)

#print axioms integral_mul_increment_eq_zero
#print axioms BellmanCertificate.integral_step_le
#print axioms BellmanCertificate.integral_U_le_zero
#print axioms BellmanCertificate.integral_le_zero_of_certificate
#print axioms IsContractiveTransform.memLp
#print axioms BellmanGrowth.integrable_U
#print axioms BellmanGrowth.integrable_D
#print axioms integral_rpow_le_of_certificate
#print axioms integral_sq_le
#print axioms abs_burkholderU_le
#print axioms abs_burkholderD_le
#print axioms burkholderCertificate
#print axioms integral_rpow_le_burkholder
#print axioms burkholderMajorizes_two
#print axioms burkholderZigzag_two

end MathlibExtTest.BurkholderBellman
