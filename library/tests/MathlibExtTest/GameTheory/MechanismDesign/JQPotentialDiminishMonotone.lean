/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.JQPotentialDiminishMonotone
import MathlibExt.GameTheory.MechanismDesign.JQPotentialDiminish
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Tests for subtracting from the pricing potential across prices

The profile `F(p) = p / (2 + p)` has the constant potential `log 3` at every price `p > 0`.
Subtracting `∆ = log (3/2)` gives `p / (p + 1)` for every `p > 0` (proved below): `1/2` at the
price `1` and `2/3` at the price `2`, nondecreasing by `monotoneOn_of_antitoneOn_pricingPotential`.
Subtracting `0` leaves `F` unchanged, and subtracting `log 3` gives `1` at every price.

Signed case: `∆ = -log 2` gives `p / (p + 5)` for every `p > 0` (proved below), `1/6` at `1` and
`2/7` at `2`. Each value lies below the original (`1/3` and `1/2`), yet the order across the two
prices is kept, as the theorem says.

Controls, at the prices `1` and `2` only: the constant profile `1/2` has the increasing potential
`log (1 + p)`, and `∆ = log (3/2)` gives `3/4` and `2/3`; for `F(p) = p / (2 + p)`, the overdraw
`∆ = log 6 > log 3` gives `2` and `4/3`. Each order reversal is proved, so neither the order
hypothesis nor the range hypothesis can simply be dropped; they are not shown to be necessary for
every profile. -/

open Real Set
open MathlibExt.GameTheory.MechanismDesign.AnonymousPricingConstant

namespace MathlibExtTest.GameTheory.MechanismDesign.JQPotentialDiminishMonotone

/-- The closed form of the new value at the price `p`. -/
noncomputable abbrev dim (D p F : ℝ) : ℝ :=
  p * F / (p * Real.exp (-D) + (p - 1) * F * (1 - Real.exp (-D)))

/-- The profile `p / (2 + p)`. -/
noncomputable abbrev F₀ (p : ℝ) : ℝ := p / (2 + p)

theorem exp_neg_log {x : ℝ} (hx : 0 < x) : Real.exp (-Real.log x) = x⁻¹ := by
  rw [Real.exp_neg, Real.exp_log hx]

theorem F₀_mem {p : ℝ} (hp : 0 < p) : 0 < F₀ p ∧ F₀ p ≤ 1 :=
  ⟨div_pos hp (by linarith), by rw [F₀, div_le_one (by linarith)]; linarith⟩

theorem pot_F₀ {p : ℝ} (hp : 0 < p) : pricingPotential F₀ p = Real.log 3 := by
  rw [pricingPotential]
  congr 1
  have : (2 : ℝ) + p ≠ 0 := by linarith
  field_simp
  ring

theorem log_three_halves_le : Real.log (3 / 2) ≤ Real.log 3 :=
  Real.log_le_log (by norm_num) (by norm_num)

/-! ### A nonconstant diminished profile -/

/-- Subtracting `log (3/2)` from the constant potential `log 3` gives nondecreasing values. -/
theorem monotoneOn_dim : MonotoneOn (fun p => dim (Real.log (3 / 2)) p (F₀ p)) (Ioi 0) :=
  monotoneOn_of_antitoneOn_pricingPotential (F := F₀) (fun _ hp => hp)
    (fun p hp => (F₀_mem hp).1) (fun p hp => (F₀_mem hp).2)
    (fun x hx y hy _ => by rw [pot_F₀ hx, pot_F₀ hy])
    (fun p hp => by rw [pot_F₀ hp]; exact log_three_halves_le) (fun _ _ => rfl)

theorem dim_one : dim (Real.log (3 / 2)) 1 (F₀ 1) = 1 / 2 := by
  rw [dim, exp_neg_log (by norm_num)]; norm_num

theorem dim_two : dim (Real.log (3 / 2)) 2 (F₀ 2) = 2 / 3 := by
  rw [dim, exp_neg_log (by norm_num)]; norm_num

-- The theorem gives the order at the two prices, and the values differ.
example : dim (Real.log (3 / 2)) 1 (F₀ 1) ≤ dim (Real.log (3 / 2)) 2 (F₀ 2) ∧
    dim (Real.log (3 / 2)) 1 (F₀ 1) < dim (Real.log (3 / 2)) 2 (F₀ 2) :=
  ⟨monotoneOn_dim (show (0 : ℝ) < 1 by norm_num) (show (0 : ℝ) < 2 by norm_num) (by norm_num),
    by rw [dim_one, dim_two]; norm_num⟩

/-- The diminished profile `p / (p + 1)`, for every positive price. -/
theorem dim_log_three_halves {p : ℝ} (hp : 0 < p) :
    dim (Real.log (3 / 2)) p (F₀ p) = p / (p + 1) := by
  rw [dim, exp_neg_log (by norm_num), F₀]
  have h2 : (2 : ℝ) + p ≠ 0 := by linarith
  have h1 : p + 1 ≠ 0 := by linarith
  have hp0 : p ≠ 0 := hp.ne'
  have hden : p * (3 / 2 : ℝ)⁻¹ + (p - 1) * (p / (2 + p)) * (1 - (3 / 2 : ℝ)⁻¹) =
      p * (p + 1) / (2 + p) := by
    field_simp
    ring
  rw [hden]
  field_simp

/-! ### A negative decrement -/

/-- The signed profile `p / (p + 5)`, for every positive price. -/
theorem dim_neg_log_two {p : ℝ} (hp : 0 < p) : dim (-Real.log 2) p (F₀ p) = p / (p + 5) := by
  rw [dim, neg_neg, Real.exp_log (by norm_num), F₀]
  have h2 : (2 : ℝ) + p ≠ 0 := by linarith
  have h5 : p + 5 ≠ 0 := by linarith
  have hp0 : p ≠ 0 := hp.ne'
  have hden : p * 2 + (p - 1) * (p / (2 + p)) * (1 - 2) = p * (p + 5) / (2 + p) := by
    field_simp
    ring
  rw [hden]
  field_simp

/-- With `∆ = -log 2 < 0` the new values are still nondecreasing. -/
theorem monotoneOn_dim_neg : MonotoneOn (fun p => dim (-Real.log 2) p (F₀ p)) (Ioi 0) :=
  monotoneOn_of_antitoneOn_pricingPotential (F := F₀) (fun _ hp => hp)
    (fun p hp => (F₀_mem hp).1) (fun p hp => (F₀_mem hp).2)
    (fun x hx y hy _ => by rw [pot_F₀ hx, pot_F₀ hy])
    (fun p hp => by
      rw [pot_F₀ hp]
      have h2 := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
      have h3 := Real.log_pos (show (1 : ℝ) < 3 by norm_num)
      linarith)
    (fun _ _ => rfl)

-- The values `1/6` and `2/7` keep the order across prices, and each lies below the original
-- value (`1/3` and `1/2`).
example : dim (-Real.log 2) 1 (F₀ 1) = 1 / 6 ∧ dim (-Real.log 2) 2 (F₀ 2) = 2 / 7 ∧
    dim (-Real.log 2) 1 (F₀ 1) ≤ dim (-Real.log 2) 2 (F₀ 2) ∧
    dim (-Real.log 2) 1 (F₀ 1) < F₀ 1 ∧ dim (-Real.log 2) 2 (F₀ 2) < F₀ 2 := by
  refine ⟨?_, ?_, monotoneOn_dim_neg (show (0 : ℝ) < 1 by norm_num)
    (show (0 : ℝ) < 2 by norm_num) (by norm_num), ?_, ?_⟩ <;>
  · rw [dim_neg_log_two (by norm_num)]; norm_num [F₀]

/-! ### The value formula, through an ordinary import -/

/-- `eq_div_exp_pricingPotential_sub` with the negative decrement `-log 2`: the potential `log 3`
gives `e^{log 3 + log 2} = 6`, so the value is `p / (p + 5)`. -/
theorem formula_neg {p : ℝ} (hp : 0 < p) : dim (-Real.log 2) p (F₀ p) = p / (p + 5) := by
  refine (eq_div_exp_pricingPotential_sub (F := F₀) (F' := fun p => dim (-Real.log 2) p (F₀ p))
    hp (F₀_mem hp).1 (F₀_mem hp).2 (by
      rw [pot_F₀ hp]
      have h2 := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
      have h3 := Real.log_pos (show (1 : ℝ) < 3 by norm_num)
      linarith) rfl).trans ?_
  rw [pot_F₀ hp, sub_neg_eq_add, ← Real.log_mul (by norm_num) (by norm_num),
    Real.exp_log (by norm_num)]
  congr 1
  ring

/-- `eq_div_exp_pricingPotential_sub` with the positive decrement `log (3/2)`:
`e^{log 3 - log (3/2)} = 2`, so the value is `p / (p + 1)`. -/
theorem formula_pos {p : ℝ} (hp : 0 < p) : dim (Real.log (3 / 2)) p (F₀ p) = p / (p + 1) := by
  refine (eq_div_exp_pricingPotential_sub (F := F₀)
    (F' := fun p => dim (Real.log (3 / 2)) p (F₀ p)) hp (F₀_mem hp).1 (F₀_mem hp).2
    (by rw [pot_F₀ hp]; exact log_three_halves_le) rfl).trans ?_
  rw [pot_F₀ hp, ← Real.log_div (by norm_num) (by norm_num), Real.exp_log (by norm_num)]
  congr 1
  ring

-- The formula agrees with the direct computations at the price `2`: `2/7` and `2/3`.
example : dim (-Real.log 2) 2 (F₀ 2) = 2 / 7 ∧ dim (Real.log (3 / 2)) 2 (F₀ 2) = 2 / 3 := by
  rw [formula_neg (by norm_num), formula_pos (by norm_num)]
  norm_num

-- Control: the sign of `∆` in the exponent matters. With `e^{Ψ + ∆}` the value at the price `2`
-- would be `2 / (9/2 + 1) = 4/11`, not `2/3`.
example : ¬ (dim (Real.log (3 / 2)) 2 (F₀ 2) =
    2 / (Real.exp (Real.log 3 + Real.log (3 / 2)) + 2 - 1)) := by
  rw [dim_two, ← Real.log_mul (by norm_num) (by norm_num), Real.exp_log (by norm_num)]
  norm_num

-- Control: a negative decrement lowers the value at each price; it is `2/7`, not the old `1/2`.
example : ¬ (dim (-Real.log 2) 2 (F₀ 2) = F₀ 2) := by
  rw [formula_neg (by norm_num)]
  norm_num [F₀]

/-! ### No effect and full removal -/

-- Subtracting `0` leaves every value unchanged.
example {p : ℝ} (hp : 0 < p) : dim 0 p (F₀ p) = F₀ p := by
  have : p ≠ 0 := hp.ne'
  simp [dim]
  field_simp

-- Subtracting the whole potential `log 3` gives `1` at every positive price.
example {p : ℝ} (hp : 0 < p) : dim (Real.log 3) p (F₀ p) = 1 :=
  eq_one_of_eq_pricingPotential (F := F₀) (F' := fun p => dim (Real.log 3) p (F₀ p)) hp
    (F₀_mem hp).1 (F₀_mem hp).2 (pot_F₀ hp).symm rfl

/-! ### Controls: the order and range hypotheses are needed -/

-- The constant profile `1/2` has the increasing potential `log (1 + p)`.
example : ¬ AntitoneOn (pricingPotential fun _ => (1 : ℝ) / 2) (Icc 1 2) := by
  intro h
  have h12 := h ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (by norm_num : (1 : ℝ) ≤ 2)
  norm_num [pricingPotential] at h12
  linarith [Real.log_lt_log (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) < 3)]

-- Without the order hypothesis the new values can decrease: `3/4` at `1`, `2/3` at `2`.
example : ¬ MonotoneOn (fun p => dim (Real.log (3 / 2)) p (1 / 2)) (Icc 1 2) := by
  intro h
  have h12 := h ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (by norm_num : (1 : ℝ) ≤ 2)
  simp only [dim] at h12
  rw [exp_neg_log (by norm_num)] at h12
  norm_num at h12

-- With `∆ = log 6` above the potential `log 3` the new values decrease: `2` at `1`, `4/3` at `2`.
example : ¬ MonotoneOn (fun p => dim (Real.log 6) p (F₀ p)) (Icc 1 2) := by
  intro h
  have h12 := h ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (by norm_num : (1 : ℝ) ≤ 2)
  simp only [dim, F₀] at h12
  rw [exp_neg_log (by norm_num)] at h12
  norm_num at h12

/-! ### Axioms -/

/--
info: 'MathlibExt.GameTheory.MechanismDesign.AnonymousPricingConstant.monotoneOn_of_antitoneOn_pricingPotential' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms monotoneOn_of_antitoneOn_pricingPotential

/--
info: 'MathlibExt.GameTheory.MechanismDesign.AnonymousPricingConstant.eq_one_of_eq_pricingPotential' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eq_one_of_eq_pricingPotential

end MathlibExtTest.GameTheory.MechanismDesign.JQPotentialDiminishMonotone
