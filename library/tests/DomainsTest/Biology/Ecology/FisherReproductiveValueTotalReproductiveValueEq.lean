/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Ecology.FisherReproductiveValueTotalReproductiveValueEq
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith

/-!
# Tests for Fisher's theorem on total reproductive value

We apply `totalReproductiveValue_eq` to a concrete life table with growth rate `r = 1` and the
stable age distribution `n(x, t) = e^{t - x}`, and derive two general corollaries: the total
reproductive value grows multiplicatively between any two times, and its sign never changes.
-/

namespace DomainsTest.Biology.Ecology.FisherReproductiveValueTotalReproductiveValueEq

open MeasureTheory Set Real
open Domains.Biology.Ecology.FisherReproductiveValue (IsLifeTable reproductiveValue
  reproductiveValue_eq_intervalIntegral)
open WantedExt.Biology.Ecology.FisherReproductiveValueWanted (totalReproductiveValue_eq)

/-! ## General corollaries -/

/-- Between any two times `t₁ ≤ t₁ + t₂`, the total reproductive value is multiplied by
`e^{r t₂}`. -/
example {l μ b : ℝ → ℝ} {ω r : ℝ} (h : IsLifeTable l μ b ω r) (n : ℝ → ℝ → ℝ)
    (hn : ContinuousOn (fun p : ℝ × ℝ => n p.1 p.2) (Ici 0 ×ˢ Ici 0))
    (hchar : ∀ x t, 0 ≤ x → 0 ≤ t →
      HasDerivWithinAt (fun s => n (x + s) (t + s)) (-(μ x * n x t)) (Ici 0) 0)
    (hbirth : ∀ t, 0 ≤ t → n 0 t = ∫ x in Icc 0 ω, b x * n x t) {t₁ t₂ : ℝ}
    (h₁ : 0 ≤ t₁) (h₂ : 0 ≤ t₂) :
    ∫ x in Icc 0 ω, n x (t₁ + t₂) * reproductiveValue l b r x =
      exp (r * t₂) * ∫ x in Icc 0 ω, n x t₁ * reproductiveValue l b r x := by
  rw [totalReproductiveValue_eq h n hn hchar hbirth _ (add_nonneg h₁ h₂),
    totalReproductiveValue_eq h n hn hchar hbirth _ h₁, ← mul_assoc, ← exp_add, mul_add,
    add_comm (r * t₁)]

/-- A population with positive initial total reproductive value keeps it positive. -/
example {l μ b : ℝ → ℝ} {ω r : ℝ} (h : IsLifeTable l μ b ω r) (n : ℝ → ℝ → ℝ)
    (hn : ContinuousOn (fun p : ℝ × ℝ => n p.1 p.2) (Ici 0 ×ˢ Ici 0))
    (hchar : ∀ x t, 0 ≤ x → 0 ≤ t →
      HasDerivWithinAt (fun s => n (x + s) (t + s)) (-(μ x * n x t)) (Ici 0) 0)
    (hbirth : ∀ t, 0 ≤ t → n 0 t = ∫ x in Icc 0 ω, b x * n x t)
    (h0 : 0 < ∫ x in Icc 0 ω, n x 0 * reproductiveValue l b r x) (t : ℝ) (ht : 0 ≤ t) :
    0 < ∫ x in Icc 0 ω, n x t * reproductiveValue l b r x := by
  rw [totalReproductiveValue_eq h n hn hchar hbirth t ht]
  exact mul_pos (exp_pos _) h0

/-! ## A concrete life table

No mortality (`l = 1`, `μ = 0`), last reproductive age `ω = 1`, rate `r = 1`, and fecundity
`b(x) = e^x · 2 max(0, 1 - x)`, so that `e^{-x} b(x)` is the tent `2 max(0, 1 - x)` of mass one. -/

/-- Fecundity of the concrete life table. -/
noncomputable def tentBirth (x : ℝ) : ℝ := exp x * (2 * max 0 (1 - x))

lemma integral_tent : ∫ x in (0 : ℝ)..1, 2 * max 0 (1 - x) = 1 := by
  have hcongr : ∫ x in (0 : ℝ)..1, 2 * max 0 (1 - x) = ∫ x in (0 : ℝ)..1, (2 - 2 * x) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le zero_le_one] at hx
    rw [max_eq_right (by linarith [hx.2])]
    ring
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun y : ℝ => 2 * y - y * y) (2 - 2 * x) x := by
    intro x _
    convert ((hasDerivAt_id' x).const_mul 2).fun_sub ((hasDerivAt_id' x).fun_mul (hasDerivAt_id' x))
      using 1
    ring
  rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous fun x : ℝ => 2 - 2 * x).intervalIntegrable _ _)]
  norm_num

lemma tentBirth_eq_zero (x : ℝ) (hx : 1 < x) : tentBirth x = 0 := by
  simp [tentBirth, max_eq_left (by linarith : 1 - x ≤ 0)]

lemma exp_neg_mul_tentBirth (x : ℝ) :
    exp (-(1 * x)) * 1 * tentBirth x = 2 * max 0 (1 - x) := by
  rw [tentBirth, one_mul, mul_one, ← mul_assoc, ← exp_add, neg_add_cancel, exp_zero, one_mul]

lemma isLifeTable_tent : IsLifeTable (fun _ => 1) (fun _ => 0) tentBirth 1 1 where
  pos_omega := one_pos
  l_zero := rfl
  l_pos _ _ := one_pos
  continuousOn_mu := continuousOn_const
  hasDerivWithinAt_l x _ := by simpa using hasDerivWithinAt_const x (Ici 0) (1 : ℝ)
  continuousOn_b := by
    unfold tentBirth
    fun_prop
  b_nonneg x _ := mul_nonneg (exp_pos x).le (mul_nonneg zero_le_two (le_max_left _ _))
  b_eq_zero := tentBirth_eq_zero
  char_eq := by
    have key := reproductiveValue_eq_intervalIntegral (l := fun _ => 1) (b := tentBirth) (r := 1)
      zero_le_one tentBirth_eq_zero
    simp only [reproductiveValue] at key
    simp only [exp_neg_mul_tentBirth] at key ⊢
    simp only [mul_zero, exp_zero, div_one, one_mul] at key
    rw [key]
    exact integral_tent

/-- **Concrete instance.** For the stable age distribution `n(x, t) = e^{t - x}` of the concrete
life table, the total reproductive value at time `t` is `e^t` times its initial value. -/
example (t : ℝ) (ht : 0 ≤ t) :
    ∫ x in Icc 0 1, exp (t - x) * reproductiveValue (fun _ => 1) tentBirth 1 x =
      exp (1 * t) * ∫ x in Icc 0 1, exp (0 - x) * reproductiveValue (fun _ => 1) tentBirth 1 x := by
  refine totalReproductiveValue_eq isLifeTable_tent (fun x t => exp (t - x))
    (by fun_prop) (fun x t _ _ => ?_) (fun t _ => ?_) t ht
  · have hconst : (fun s => exp ((t + s) - (x + s))) = fun _ => exp (t - x) := by
      funext s
      ring_nf
    simp only [hconst, zero_mul, neg_zero]
    exact hasDerivWithinAt_const _ _ _
  · rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    have hcongr : ∀ x, tentBirth x * exp (t - x) = exp t * (2 * max 0 (1 - x)) := fun x => by
      rw [tentBirth, mul_comm, ← mul_assoc, ← exp_add, sub_add_cancel]
    simp only [hcongr]
    rw [intervalIntegral.integral_const_mul, integral_tent, sub_zero, mul_one]

end DomainsTest.Biology.Ecology.FisherReproductiveValueTotalReproductiveValueEq
