/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.JQUpdateTail
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # Tests for nonnegative upper tails after a potential update

* **A finite instance.** Thresholds `γ = 3`, `γ' = 2`, update `D = R 2 - R 3 > 0`, top value
  `u' = 2` with `Fu = 1`, `φu = 1` (so the lower region is empty), `Dk = 1` and `Dk' = 1/2`: the
  theorem gives every tail on `[1, 3]`.
* **The bound `Dk' ≤ 1` cannot be dropped.** With `Dk' = 100` and every other hypothesis as
  above, the tail from `1` is negative, since `exp (-Q 3) ≤ 1` and `exp (-Q 2) > 3/4`.
* **No update.** With `Dk' = Dk` every tail is zero, as an equality that rewrites a goal. An
  unchanged threshold alone does not guarantee equality: a different `Dk'` at the same threshold
  gives a nonzero tail. Pointwise agreement is sufficient, not necessary: changing `Dk'` at one
  point leaves the tail zero.
* **A nonvacuous lower region.** An analytic instance with `φu = 3/2`, so `y = 1` lies below
  `φu`: `Dk = 1`, `Dk' = 0`, served by `p = φ' = 2`, `Fp = 1/8` and the closed-form update. The
  same instance is checked through the lowered-potential form, with the potential equality for
  the value-CDF values `Fp` and `Fp'` derived from the closed form by `pricingPotential_sub_iff`.
* **The lower-region bound `Dk' ≤ Fp'` cannot be dropped.** A step `Dk'` (`100` up to `3/2`)
  keeps the other `Dk'` hypotheses, violates that bound, and makes the tail from `1` negative.
-/

open Real Set MeasureTheory
open MathlibExt.GameTheory.MechanismDesign.AnonymousPricingConstant

namespace MathlibExtTest.GameTheory.MechanismDesign.JQUpdateTail

private theorem R3_lt_R2 : R 3 < R 2 :=
  strictAntiOn_R (by norm_num : (1 : ℝ) < 2) (by norm_num : (1 : ℝ) < 3) (by norm_num)

/-- The potential of the value `1` vanishes. -/
private theorem pot_one : pricingPotential (fun _ => (1 : ℝ)) 2 = 0 := by
  rw [pricingPotential_eq_log]; norm_num

/-- **A finite instance.** -/
theorem tail_instance : ∀ y ∈ Icc (1 : ℝ) 3,
    0 ≤ ∫ x in y..3, ((fun _ => (1 : ℝ)) x * Real.exp (-Q 3) -
      (fun _ => (1 / 2 : ℝ)) x * Real.exp (-Q 2)) :=
  integral_update_tail_nonneg (Dk := fun _ => 1) (Dk' := fun _ => 1 / 2) (γ := 3) (γ' := 2)
    (D := R 2 - R 3) (u' := 2) (φu := 1) (Fu := 1) (by norm_num) le_rfl (by norm_num) (by ring)
    le_rfl (by norm_num) (by norm_num) le_rfl (by rw [pot_one]; linarith [R3_lt_R2])
    (fun _ _ _ _ _ => le_rfl) (integrableOn_const (by simp [Real.volume_Ioc]) (by simp))
    (integrableOn_const (by simp [Real.volume_Ioc]) (by simp)) (fun _ _ => by norm_num)
    (by simp) (fun y hy => absurd hy.2 (not_lt.mpr hy.1))

/-- **Dropping `Dk' ≤ 1` is false.** For `Dk = 1` and `Dk' = 100` the tail from `1` is negative. -/
theorem tail_fails_without_bound :
    ¬ (0 ≤ ∫ x in (1 : ℝ)..3, ((fun _ => (1 : ℝ)) x * Real.exp (-Q 3) -
      (fun _ => (100 : ℝ)) x * Real.exp (-Q 2))) := by
  have h3 : Real.exp (-Q 3) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith [Q_pos (by norm_num : (1 : ℝ) < 3)])
  have hQ2 : Q 2 < -Real.log (1 - ((2 : ℝ) ^ 2)⁻¹) := Q_lt_neg_log (by norm_num)
  have hlog : -Real.log (1 - ((2 : ℝ) ^ 2)⁻¹) = -Real.log (3 / 4) := by norm_num
  have h2 : 3 / 4 < Real.exp (-Q 2) := by
    rw [hlog] at hQ2
    have := Real.exp_lt_exp.mpr (show Real.log (3 / 4) < -Q 2 by linarith)
    rwa [Real.exp_log (by norm_num)] at this
  rw [intervalIntegral.integral_const]
  norm_num
  nlinarith

/-- **No update.** -/
example (Dk : ℝ → ℝ) : ∀ y ∈ Icc (1 : ℝ) 3,
    0 ≤ ∫ x in y..3, (Dk x * Real.exp (-Q 3) - Dk x * Real.exp (-Q 3)) :=
  integral_update_tail_nonneg_of_eqOn fun _ _ => rfl

/-- **No update, as an equality.** The tail is zero and can be rewritten away. -/
example (Dk : ℝ → ℝ) (c : ℝ) :
    (∫ x in (1 : ℝ)..3, (Dk x * Real.exp (-Q 3) - Dk x * Real.exp (-Q 3))) + c = c := by
  rw [integral_update_tail_eq_zero_of_eqOn (Dk := Dk) (Dk' := Dk) (fun _ _ => rfl) 1
    ⟨le_rfl, by norm_num⟩, zero_add]

/-- An unchanged threshold alone does not guarantee equality: with `Dk = 1` and `Dk' = 1/2` at
the same threshold `3`, the tail from `1` is `exp (-Q 3) ≠ 0`. -/
example : ∫ x in (1 : ℝ)..3, ((fun _ => (1 : ℝ)) x * Real.exp (-Q 3) -
      (fun _ => (1 / 2 : ℝ)) x * Real.exp (-Q 3)) = Real.exp (-Q 3) ∧
    Real.exp (-Q 3) ≠ 0 := by
  refine ⟨?_, (Real.exp_pos _).ne'⟩
  rw [intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- Pointwise agreement is sufficient, not necessary: `Dk' = 1` except `Dk' 2 = 0` differs from
`Dk = 1` at `2`, yet the tail from `1` is still zero. -/
example : ∫ x in (1 : ℝ)..3, ((fun _ => (1 : ℝ)) x * Real.exp (-Q 3) -
      Function.update (fun _ => (1 : ℝ)) 2 0 x * Real.exp (-Q 3)) = 0 ∧
    Function.update (fun _ => (1 : ℝ)) 2 0 2 ≠ (fun _ => (1 : ℝ)) 2 := by
  refine ⟨?_, by simp⟩
  have h : ∫ x in (1 : ℝ)..3, ((fun _ => (1 : ℝ)) x * Real.exp (-Q 3) -
      Function.update (fun _ => (1 : ℝ)) 2 0 x * Real.exp (-Q 3)) =
      ∫ _x in (1 : ℝ)..3, (0 : ℝ) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 (measure_singleton (2 : ℝ))] with x hx _
    have hx2 : x ≠ 2 := hx
    rw [Function.update_of_ne hx2, sub_self]
  rw [h, intervalIntegral.integral_zero]

/-! ### A nonvacuous lower region

An analytic instance of the hypotheses, not a realized auction: thresholds `γ = 3`, `γ' = 2`,
update `D = R 2 - R 3`, `u' = 2`, `Fu = 1`, `φu = 3/2`, `Dk = 1` and `Dk' = 0`. Every
`y ∈ [1, 3/2)`, `y = 1` included, lies in the lower region and is served by `p = φ' = 2`,
`Fp = 1/8` and the closed-form update `Fp'`. The left side of inequality (8) there is
nonnegative, the consequence (42) of (8) that the theorem assumes, from
`exp (-(R 2 - R 3)) ∈ [1/3, 1]` (via `Q_sub_le_R_sub_le`, `Q_lt_neg_log` and `Q_pos`) and
`exp (Q 2 - Q 3) - 1 ≥ (1 - exp (-(R 2 - R 3))) / 3` (via `one_sub_exp_neg_Q_sub_ge`).

The control replaces `Dk'` by `100` on `(-∞, 3/2]` and `0` above. That keeps every hypothesis
that involves `Dk'` except the lower-region bound `Dk' ≤ Fp'` on `(y, φ')`, which fails, and the
tail from `1` becomes negative.
-/

/-- `exp (-(R 2 - R 3))` lies in `[1/3, 1]`. -/
private theorem exp_neg_D_mem : 1 / 3 ≤ Real.exp (-(R 2 - R 3)) ∧ Real.exp (-(R 2 - R 3)) ≤ 1 := by
  have hRQ := (Q_sub_le_R_sub_le (a := 2) (b := 3) (by norm_num) (by norm_num)).2
  have hQ2 := Q_lt_neg_log (x := 2) (by norm_num)
  have hQ3 := Q_pos (x := 3) (by norm_num)
  have hlog : -Real.log (1 - ((2 : ℝ) ^ 2)⁻¹) = Real.log (4 / 3) := by
    rw [← Real.log_inv]; norm_num
  have hpow : Real.log ((4 / 3 : ℝ) ^ 3) = 3 * Real.log (4 / 3) := by
    rw [Real.log_pow]; norm_num
  have h3 : Real.log ((4 / 3 : ℝ) ^ 3) < Real.log 3 := Real.log_lt_log (by norm_num) (by norm_num)
  have hD : R 2 - R 3 < Real.log 3 := by linarith
  constructor
  · have := Real.exp_le_exp.mpr (show -Real.log 3 ≤ -(R 2 - R 3) by linarith)
    rw [Real.exp_neg, Real.exp_log (by norm_num)] at this
    linarith [show (3 : ℝ)⁻¹ = 1 / 3 by norm_num]
  · exact Real.exp_le_one_iff.mpr (by linarith [R3_lt_R2])

/-- `exp (Q 2 - Q 3) - 1` is positive and at least `(1 - exp (-(R 2 - R 3))) / 3`. -/
private theorem exp_Q_sub_sub_one_mem : 0 < Real.exp (Q 2 - Q 3) - 1 ∧
    (1 - Real.exp (-(R 2 - R 3))) / 3 ≤ Real.exp (Q 2 - Q 3) - 1 := by
  have hQ : Q 3 < Q 2 :=
    strictAntiOn_Q (by norm_num : (1 : ℝ) < 2) (by norm_num : (1 : ℝ) < 3) (by norm_num)
  have h28 := one_sub_exp_neg_Q_sub_ge (x := 2) (y := 3) (by norm_num) (by norm_num)
  have ha : 1 < Real.exp (Q 2 - Q 3) := Real.one_lt_exp_iff.mpr (by linarith)
  have hb := Real.exp_pos (-(Q 2 - Q 3))
  have hab : Real.exp (Q 2 - Q 3) * Real.exp (-(Q 2 - Q 3)) = 1 := by
    rw [← Real.exp_add]; simp
  refine ⟨by linarith, ?_⟩
  have : 1 - Real.exp (-(Q 2 - Q 3)) ≤ Real.exp (Q 2 - Q 3) - 1 := by
    nlinarith [mul_nonneg (sq_nonneg (Real.exp (Q 2 - Q 3) - 1)) hb.le]
  linarith

/-- The update denominator at `p = 2`, `Fp = 1/8` is at least `2/3`. -/
private theorem update_den_ge :
    2 / 3 ≤ 2 * Real.exp (-(R 2 - R 3)) + (2 - 1) * (1 / 8) * (1 - Real.exp (-(R 2 - R 3))) := by
  obtain ⟨he3, he1⟩ := exp_neg_D_mem
  nlinarith

/-- The left side of inequality (8) is nonnegative at `p = 2`, `Fp = 1/8` for the update `Fp'`:
the consequence (42) of (8), not the paper's positive margin. -/
private theorem lower_slack :
    0 ≤ (3 : ℝ) - (1 / 8 + 2 * (1 - 1 / 8)) - (2 - 1) *
      ((2 * (1 / 8) / (2 * Real.exp (-(R 2 - R 3)) + (2 - 1) * (1 / 8) *
        (1 - Real.exp (-(R 2 - R 3)))) - 1 / 8) / (Real.exp (Q 2 - Q 3) - 1)) := by
  obtain ⟨he3, he1⟩ := exp_neg_D_mem
  obtain ⟨hc0, hc⟩ := exp_Q_sub_sub_one_mem
  have hden := update_den_ge
  have hF : 2 * (1 / 8) / (2 * Real.exp (-(R 2 - R 3)) + (2 - 1) * (1 / 8) *
      (1 - Real.exp (-(R 2 - R 3)))) - 1 / 8 ≤ 9 / 8 * (Real.exp (Q 2 - Q 3) - 1) := by
    rw [sub_le_iff_le_add, div_le_iff₀ (by linarith)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hc) (show (0 : ℝ) ≤ 2 / 3 by norm_num),
      mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr hden),
      mul_nonneg (sub_nonneg.mpr he1) (sub_nonneg.mpr he3)]
  have hq := (div_le_iff₀ hc0).mpr (show _ ≤ 9 / 8 * (Real.exp (Q 2 - Q 3) - 1) from hF)
  linarith

/-- **A nonvacuous lower region.** The theorem at `γ = 3`, `γ' = u' = 2`, `φu = 3/2`, `Fu = 1`,
`Dk = 1`, `Dk' = 0`, with `p = φ' = 2` and `Fp = 1/8` for every `y ∈ [1, 3/2)`. -/
theorem tail_instance_lower : ∀ y ∈ Icc (1 : ℝ) 3,
    0 ≤ ∫ x in y..3, ((fun _ => (1 : ℝ)) x * Real.exp (-Q 3) -
      (fun _ => (0 : ℝ)) x * Real.exp (-Q 2)) :=
  integral_update_tail_nonneg (Dk := fun _ => 1) (Dk' := fun _ => 0) (γ := 3) (γ' := 2)
    (D := R 2 - R 3) (u' := 2) (φu := 3 / 2) (Fu := 1) (by norm_num) le_rfl (by norm_num)
    (by ring) (by norm_num) (by norm_num) (by norm_num) le_rfl
    (by rw [pot_one]; linarith [R3_lt_R2]) (fun _ _ _ _ _ => le_rfl)
    (integrableOn_const (by simp [Real.volume_Ioc]) (by simp))
    (integrableOn_const (by simp [Real.volume_Ioc]) (by simp)) (fun _ _ => by norm_num)
    (by simp) fun y hy =>
      ⟨2, 2, 1 / 8, 2 * (1 / 8) / (2 * Real.exp (-(R 2 - R 3)) + (2 - 1) * (1 / 8) *
          (1 - Real.exp (-(R 2 - R 3)))), by norm_num, le_rfl, by linarith [hy.2], by norm_num,
        by norm_num, by norm_num, rfl,
        by simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one]; linarith [hy.2],
        fun _ _ => div_nonneg (by norm_num) (by linarith [update_den_ge]),
        by simp; norm_num, lower_slack⟩

/-- `y = 1` is a lower-region input (`1 < 3/2`), and the tail from it is nonnegative. -/
example : (1 : ℝ) ∈ Ico 1 (3 / 2) ∧
    0 ≤ ∫ x in (1 : ℝ)..3, ((fun _ => (1 : ℝ)) x * Real.exp (-Q 3) -
      (fun _ => (0 : ℝ)) x * Real.exp (-Q 2)) :=
  ⟨⟨le_rfl, by norm_num⟩, tail_instance_lower 1 ⟨le_rfl, by norm_num⟩⟩

/-! ### The lowered-potential form on the same lower region -/

/-- The closed-form update of the value-CDF value at `p = 2`, `Fp = 1/8`. -/
private noncomputable def Fq : ℝ :=
  2 * (1 / 8) / (2 * Real.exp (-(R 2 - R 3)) + (2 - 1) * (1 / 8) * (1 - Real.exp (-(R 2 - R 3))))

/-- `0 < Fq ≤ 3/8`, from the denominator bound `2/3`. -/
private theorem Fq_mem : 0 < Fq ∧ Fq ≤ 3 / 8 := by
  have hden := update_den_ge
  refine ⟨div_pos (by norm_num) (by linarith), ?_⟩
  rw [Fq, div_le_iff₀ (by linarith)]
  linarith

/-- The potential decreases by `D = R 2 - R 3` from `Ψ(2, 1/8)` to `Ψ(2, Fq)`, by
`pricingPotential_sub_iff` applied to the closed form. -/
private theorem pot_decrease : pricingPotential (fun _ => Fq) 2 =
    pricingPotential (fun _ => (1 / 8 : ℝ)) 2 - (R 2 - R 3) :=
  (pricingPotential_sub_iff (F := fun _ => (1 / 8 : ℝ)) (F' := fun _ => Fq) (by norm_num)
    (by norm_num) (by norm_num) Fq_mem.1 (Fq_mem.2.trans (by norm_num))
    (by linarith [R3_lt_R2])).mpr rfl

/-- The unchanged value `1/8` does not satisfy the potential decrease, since `D > 0`. -/
example : pricingPotential (fun _ => (1 / 8 : ℝ)) 2 ≠
    pricingPotential (fun _ => (1 / 8 : ℝ)) 2 - (R 2 - R 3) := by
  intro h; linarith [R3_lt_R2]

/-- **The lowered-potential form on a nonvacuous lower region.** The same instance as
`tail_instance_lower`, through `integral_update_tail_nonneg_of_pricingPotential`: every
`y ∈ [1, 3/2)` is served by `p = φ' = 2`, `Fp = 1/8` and `Fp' = Fq` with `0 < Fq ≤ 1` and the
potential decrease `pot_decrease`. -/
theorem tail_instance_lower_potential : ∀ y ∈ Icc (1 : ℝ) 3,
    0 ≤ ∫ x in y..3, ((fun _ => (1 : ℝ)) x * Real.exp (-Q 3) -
      (fun _ => (0 : ℝ)) x * Real.exp (-Q 2)) :=
  integral_update_tail_nonneg_of_pricingPotential (Dk := fun _ => 1) (Dk' := fun _ => 0)
    (γ := 3) (γ' := 2) (D := R 2 - R 3) (u' := 2) (φu := 3 / 2) (Fu := 1) (by norm_num) le_rfl
    (by norm_num) (by ring) (by norm_num) (by norm_num) (by norm_num) le_rfl
    (by rw [pot_one]; linarith [R3_lt_R2]) (fun _ _ _ _ _ => le_rfl)
    (integrableOn_const (by simp [Real.volume_Ioc]) (by simp))
    (integrableOn_const (by simp [Real.volume_Ioc]) (by simp)) (fun _ _ => by norm_num)
    (by simp) fun y hy =>
      ⟨2, 2, 1 / 8, Fq, by norm_num, le_rfl, by linarith [hy.2], by norm_num,
        by norm_num, by norm_num, Fq_mem.1, Fq_mem.2.trans (by norm_num), pot_decrease,
        by simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one]; linarith [hy.2],
        fun _ _ => Fq_mem.1.le, by simp; norm_num, lower_slack⟩

/-- `y = 1` through the lowered-potential form. -/
example : 0 ≤ ∫ x in (1 : ℝ)..3, ((fun _ => (1 : ℝ)) x * Real.exp (-Q 3) -
      (fun _ => (0 : ℝ)) x * Real.exp (-Q 2)) :=
  tail_instance_lower_potential 1 ⟨le_rfl, by norm_num⟩

/-- The control's `Dk'`: `100` on `(-∞, 3/2]`, `0` above. -/
private noncomputable def stepDk' (x : ℝ) : ℝ := if x ≤ 3 / 2 then 100 else 0

private theorem antitone_stepDk' : Antitone stepDk' := by
  intro a b hab
  unfold stepDk'
  split_ifs with h1 h2 <;> first | exact absurd (hab.trans h1) h2 | exact le_rfl | norm_num

/-- The control keeps `Dk' ≤ 1` on `(φu, γ) = (3/2, 3)`. -/
example : ∀ x ∈ Ioo (3 / 2 : ℝ) 3, stepDk' x ≤ 1 := fun x hx => by
  simp [stepDk', not_le.mpr hx.1]

/-- The control keeps `Dk'` integrable on `(1, 3]`. -/
example : IntegrableOn stepDk' (Ioc 1 3) :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp
    (antitone_stepDk'.intervalIntegrable)

/-- The control keeps the Main Lemma 4 bound at `φ' = 2`: `∫_2^3 Dk' = 0 ≤ 1`. -/
example (Fp' : ℝ) : ∫ x in (2 : ℝ)..3, stepDk' x ≤ (3 - 2) - (2 - 2) * (1 - Fp') := by
  have : ∫ x in (2 : ℝ)..3, stepDk' x = ∫ _x in (2 : ℝ)..3, (0 : ℝ) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le (by norm_num)] at hx
    simp [stepDk', show ¬ x ≤ 3 / 2 by linarith [hx.1]]
  rw [this]; simp; norm_num

/-- The control violates the lower-region bound `Dk' ≤ Fp'` on `(1, 2)`: at `5/4`, `Dk' = 100`. -/
example : ¬ ∀ x ∈ Ioo (1 : ℝ) 2, stepDk' x ≤ 2 * (1 / 8) / (2 * Real.exp (-(R 2 - R 3)) +
    (2 - 1) * (1 / 8) * (1 - Real.exp (-(R 2 - R 3)))) := by
  intro h
  have h1 := h (5 / 4) ⟨by norm_num, by norm_num⟩
  have hden := update_den_ge
  rw [show stepDk' (5 / 4) = 100 by simp [stepDk']; norm_num, le_div_iff₀ (by linarith)] at h1
  linarith

/-- **Control.** With the control's `Dk'` the tail from `1` is negative. -/
theorem tail_lower_fails :
    ¬ (0 ≤ ∫ x in (1 : ℝ)..3, ((fun _ => (1 : ℝ)) x * Real.exp (-Q 3) -
      stepDk' x * Real.exp (-Q 2))) := by
  have ha : Real.exp (-Q 3) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith [Q_pos (by norm_num : (1 : ℝ) < 3)])
  have hQ2 : Q 2 < -Real.log (1 - ((2 : ℝ) ^ 2)⁻¹) := Q_lt_neg_log (by norm_num)
  have hlog : -Real.log (1 - ((2 : ℝ) ^ 2)⁻¹) = -Real.log (3 / 4) := by norm_num
  have hb : 3 / 4 < Real.exp (-Q 2) := by
    rw [hlog] at hQ2
    have := Real.exp_lt_exp.mpr (show Real.log (3 / 4) < -Q 2 by linarith)
    rwa [Real.exp_log (by norm_num)] at this
  set f : ℝ → ℝ := fun x => (fun _ => (1 : ℝ)) x * Real.exp (-Q 3) - stepDk' x * Real.exp (-Q 2)
    with hf
  have hmono : Monotone f := fun x y hxy => by
    simp only [hf]
    nlinarith [antitone_stepDk' hxy, Real.exp_pos (-Q 2)]
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hmono.intervalIntegrable (μ := volume) (a := 1) (b := 3 / 2))
    (hmono.intervalIntegrable (μ := volume) (a := 3 / 2) (b := 3))
  have hleft : ∫ x in (1 : ℝ)..3 / 2, f x =
      (3 / 2 - 1) * (Real.exp (-Q 3) - 100 * Real.exp (-Q 2)) := by
    rw [show (3 / 2 - 1) * (Real.exp (-Q 3) - 100 * Real.exp (-Q 2)) =
      ∫ _x in (1 : ℝ)..3 / 2, (Real.exp (-Q 3) - 100 * Real.exp (-Q 2)) by simp; ring]
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le (by norm_num)] at hx
    simp [hf, stepDk', hx.2]
  have hright : ∫ x in (3 / 2 : ℝ)..3, f x ≤ (3 - 3 / 2) * Real.exp (-Q 3) := by
    have := intervalIntegral.integral_mono_on (by norm_num : (3 / 2 : ℝ) ≤ 3)
      (hmono.intervalIntegrable (μ := volume)) (intervalIntegrable_const (c := Real.exp (-Q 3)))
      (fun x _ => by
        simp only [hf]
        have : 0 ≤ stepDk' x := by unfold stepDk'; split_ifs <;> norm_num
        nlinarith [Real.exp_pos (-Q 2)])
    simpa using this
  rw [← hsplit, hleft]
  intro h
  nlinarith

/-! ### Axioms -/

/--
info: 'MathlibExt.GameTheory.MechanismDesign.AnonymousPricingConstant.integral_update_tail_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms integral_update_tail_nonneg

/--
info: 'MathlibExt.GameTheory.MechanismDesign.AnonymousPricingConstant.integral_update_tail_nonneg_of_pricingPotential' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms integral_update_tail_nonneg_of_pricingPotential

/--
info: '_private.MathlibExtTest.GameTheory.MechanismDesign.JQUpdateTail.0.MathlibExtTest.GameTheory.MechanismDesign.JQUpdateTail.tail_instance_lower' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms tail_instance_lower

/--
info: '_private.MathlibExtTest.GameTheory.MechanismDesign.JQUpdateTail.0.MathlibExtTest.GameTheory.MechanismDesign.JQUpdateTail.tail_lower_fails' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms tail_lower_fails

/--
info: 'MathlibExt.GameTheory.MechanismDesign.AnonymousPricingConstant.integral_update_tail_eq_zero_of_eqOn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms integral_update_tail_eq_zero_of_eqOn

/--
info: '_private.MathlibExtTest.GameTheory.MechanismDesign.JQUpdateTail.0.MathlibExtTest.GameTheory.MechanismDesign.JQUpdateTail.tail_instance_lower_potential' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms tail_instance_lower_potential

end MathlibExtTest.GameTheory.MechanismDesign.JQUpdateTail
