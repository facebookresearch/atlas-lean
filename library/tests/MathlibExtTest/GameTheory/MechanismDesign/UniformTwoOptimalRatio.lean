/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.UniformTwoOptimalRatio
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

open MeasureTheory Set MathlibExt.GameTheory.MechanismDesign.SingleItemPricing

/-! Tests for `OPT / AP` with two uniform buyers. -/

/-- The admissible class is nonempty: the reserve-`1 / 2` auction is in it, at revenue `5 / 12`. -/
example : (5 / 12 : ℝ) ∈ {R | ∃ p x, IsUniformTwoAdmissible p x ∧
    ∫ t, ∑ i, x t i ∂Measure.pi (fun _ : Fin 2 => volume.restrict (Icc (0 : ℝ) 1)) = R} :=
  ⟨reserveAllocation (1 / 2), reservePayment (1 / 2), isUniformTwoAdmissible_reserve _,
    uniformTwoReserveRevenue_half⟩

/-- Every reserve auction is admissible, so `OPT` bounds the whole reserve curve. -/
example (r : ℝ) :
    (∫ b, reserveReceipt r b ∂Measure.pi fun _ : Fin 2 => volume.restrict (Icc (0 : ℝ) 1)) ≤
      sSup {R | ∃ p x, IsUniformTwoAdmissible p x ∧
        ∫ t, ∑ i, x t i ∂Measure.pi (fun _ : Fin 2 => volume.restrict (Icc (0 : ℝ) 1)) = R} :=
  le_csSup uniformTwo_optimalRevenue.bddAbove ⟨_, _, isUniformTwoAdmissible_reserve r, rfl⟩

/-- The reserve-over-price client and the optimal client report the same ratio. -/
example : sSup (range fun r : ℝ => ∫ b, reserveReceipt r b ∂Measure.pi
      fun _ : Fin 2 => volume.restrict (Icc (0 : ℝ) 1)) =
    sSup {R | ∃ p x, IsUniformTwoAdmissible p x ∧
      ∫ t, ∑ i, x t i ∂Measure.pi (fun _ : Fin 2 => volume.restrict (Icc (0 : ℝ) 1)) = R} := by
  rw [uniformTwo_reserveRevenue_isGreatest.csSup_eq, uniformTwo_sSup_optimal]

/-- The two ratio directions are reciprocal; `OPT / AP` lies strictly between `1` and `11 / 10`. -/
example :
    (5 * √3 / 8) * (8 / (5 * √3)) = (1 : ℝ) ∧ 1 < 5 * √3 / 8 ∧ 5 * √3 / 8 < (11 / 10 : ℝ) := by
  have hs : 0 < √3 := Real.sqrt_pos.2 (by norm_num)
  have hs2 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine ⟨by field_simp, ?_, ?_⟩
  · rw [lt_div_iff₀ (by norm_num)]
    nlinarith
  · rw [div_lt_iff₀ (by norm_num)]
    nlinarith

/-- `OPT / AP` is not `4 / 3`: a wrong constant is rejected. -/
example : sSup {R | ∃ p x, IsUniformTwoAdmissible p x ∧
      ∫ t, ∑ i, x t i ∂Measure.pi (fun _ : Fin 2 => volume.restrict (Icc (0 : ℝ) 1)) = R} /
    sSup ((fun p : ℝ => ∫ v, anonymousReceipt p v ∂Measure.pi
      fun _ : Fin 2 => volume.restrict (Icc (0 : ℝ) 1)) '' Ici 0) ≠ 4 / 3 := by
  rw [uniformTwo_sSup_optimal_div_sSup_anonymous]
  have hs2 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  intro h
  have : √3 = 32 / 15 := by linarith
  rw [this] at hs2
  norm_num at hs2

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.uniformTwo_sSup_optimal_div_sSup_anonymous' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms uniformTwo_sSup_optimal_div_sSup_anonymous

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.uniformTwo_sSup_anonymous_div_sSup_optimal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms uniformTwo_sSup_anonymous_div_sSup_optimal

/--
info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.uniformTwo_sSup_anonymous_lt_sSup_optimal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms uniformTwo_sSup_anonymous_lt_sSup_optimal
