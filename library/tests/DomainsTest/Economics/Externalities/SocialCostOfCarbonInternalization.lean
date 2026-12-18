/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.Externalities.SocialCostOfCarbonInternalization
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Two countries with logarithmic benefits `cᵢ log x` on the positive emissions, `c = (6, 12)`, and
marginal damages `α = (1, 2)`, so that the global social cost of carbon is `3`, the efficient
emissions are `(2, 4)` and the Nash equilibrium is `(6, 6)`. The conjectures `γ = (2, 1/2)` make
both countries choose their efficient emissions, while `γ₁ = 1` does not; the gains from moving to
the efficient emissions add up to a positive total, while without transfers the first country
loses; and for two identical countries with benefit `6 log x` and damage `1` each country gains. -/

open Set MathlibExt.GameTheory MathlibExt.Economics.SocialCostOfCarbon

namespace SocialCostOfCarbonInternalizationTest

/-- Logarithmic benefits `c i * log x`, with `c = (6, 12)`. -/
private noncomputable def benefit (i : Fin 2) (x : ℝ) : ℝ := ![6, 12] i * Real.log x

/-- Marginal damages `1` and `2`. -/
private def damage : Fin 2 → ℝ := ![1, 2]

private theorem deriv_benefit (i : Fin 2) {x : ℝ} (hx : 0 < x) :
    deriv (benefit i) x = ![6, 12] i / x := by
  have h : HasDerivAt (benefit i) (![6, 12] i * x⁻¹) x :=
    (Real.hasDerivAt_log hx.ne').const_mul _
  rw [h.deriv, div_eq_mul_inv]

private theorem differentiableOn_benefit (i : Fin 2) : DifferentiableOn ℝ (benefit i) (Ioi 0) :=
  fun _ hx => ((Real.hasDerivAt_log (ne_of_gt hx)).const_mul _).differentiableAt
    |>.differentiableWithinAt

private theorem coeff_pos (i : Fin 2) : (0 : ℝ) < ![6, 12] i := by
  fin_cases i <;> norm_num

private theorem strictAntiOn_deriv_benefit (i : Fin 2) :
    StrictAntiOn (deriv (benefit i)) (Ioi 0) := by
  intro x hx y hy hxy
  rw [deriv_benefit i hx, deriv_benefit i hy]
  exact div_lt_div_of_pos_left (coeff_pos i) hx hxy

private theorem damage_pos (i : Fin 2) : 0 < damage i := by
  fin_cases i <;> norm_num [damage]

private theorem gscc : globalSocialCostOfCarbon damage = 3 := by
  norm_num [globalSocialCostOfCarbon, Fin.sum_univ_two, damage]

/-- The conjectural-variations theorem for these benefits and damages. -/
local notation "conj" γ => conjecturalVariations_globalSocialCostOfCarbon (B := benefit)
  (α := damage) (U := fun _ => Ioi 0) (fun _ => isOpen_Ioi) (fun _ => convex_Ioi 0)
  (fun _ => nonempty_Ioi) differentiableOn_benefit strictAntiOn_deriv_benefit damage_pos γ 0

-- The conjectures `γ = (2, 1/2)` are the ones that internalize the global social cost of carbon,
-- and the emissions `(2, 4)` they make the countries choose are efficient.
example : IsMaxOn (surplus benefit damage) (univ.pi fun _ => Ioi 0) ![2, 4] := by
  have hx : (![2, 4] : Fin 2 → ℝ) ∈ univ.pi fun _ => Ioi (0 : ℝ) := by
    intro i _
    fin_cases i <;> norm_num
  refine (conj ![2, 1 / 2]).2.2 (fun i => ?_) _ hx fun i => ?_
  · rw [gscc]
    fin_cases i <;> norm_num [damage]
  · refine ((conj ![2, 1 / 2]).1 i _ (hx i (mem_univ i))).2 ?_
    rw [deriv_benefit i (hx i (mem_univ i))]
    fin_cases i <;> norm_num [damage]

-- With the conjecture `γ₁ = 1`, the first country chooses the emissions `3`, where its marginal
-- benefit `6 / 3` is `α₁ (1 + γ₁) = 2`, and not its efficient emissions `2`.
example : IsMaxOn (fun y => benefit 0 y - damage 0 * y - damage 0 * (1 * y + 0)) (Ioi 0) 3 ∧
    (3 : ℝ) ≠ ![2, 4] 0 := by
  have hmax : IsMaxOn (fun y => benefit 0 y - damage 0 * y - damage 0 * (1 * y + 0)) (Ioi 0) 3 :=
    ((conj ![1, 1 / 2]).1 0 3 (by norm_num)).2 (by
      rw [deriv_benefit 0 (by norm_num)]
      norm_num [damage])
  have heff : IsMaxOn (surplus benefit damage) (univ.pi fun _ => Ioi 0) ![2, 4] := by
    have hx : (![2, 4] : Fin 2 → ℝ) ∈ univ.pi fun _ => Ioi (0 : ℝ) := by
      intro i _
      fin_cases i <;> norm_num
    refine ((efficient_and_nash_emissions (B := benefit) (α := damage) (U := fun _ => Ioi 0)
      (fun _ => isOpen_Ioi) (fun _ => convex_Ioi 0) (fun _ => nonempty_Ioi)
      differentiableOn_benefit strictAntiOn_deriv_benefit).1 _ hx).2 fun i => ?_
    rw [deriv_benefit i (hx i (mem_univ i)), gscc]
    fin_cases i <;> norm_num
  refine ⟨hmax, fun h => ?_⟩
  have := (((conj ![1, 1 / 2]).2.1 0).2 3 (by norm_num) hmax ![2, 4] (fun i _ => by
    fin_cases i <;> norm_num) heff).1 h
  rw [gscc] at this
  norm_num [damage] at this

/-- The Nash equilibrium `(6, 6)`, where each marginal benefit `cᵢ / 6` equals `αᵢ`. -/
private def nash : ∀ _ : Fin 2, Ioi (0 : ℝ) := fun _ => ⟨6, by norm_num⟩

-- Moving from the Nash equilibrium `(6, 6)` to the efficient emissions `(2, 4)`, the countries'
-- gains add up to a positive total, balanced transfers make both countries gain, and without them
-- the first country loses while the second gains.
example : (0 < ∑ i, (netBenefit benefit damage i ![2, 4] -
      netBenefit benefit damage i (fun j => nash j)) ∧
    ∃ τ : Fin 2 → ℝ, ∑ i, τ i = 0 ∧ ∀ i, 0 < netBenefit benefit damage i ![2, 4] -
      netBenefit benefit damage i (fun j => nash j) + τ i) ∧
    netBenefit benefit damage 0 ![2, 4] - netBenefit benefit damage 0 ![6, 6] < 0 ∧
    0 < netBenefit benefit damage 1 ![2, 4] - netBenefit benefit damage 1 ![6, 6] := by
  have hmain := efficient_and_nash_emissions (B := benefit) (α := damage) (U := fun _ => Ioi 0)
    (fun _ => isOpen_Ioi) (fun _ => convex_Ioi 0) (fun _ => nonempty_Ioi)
    differentiableOn_benefit strictAntiOn_deriv_benefit
  have hx : (![2, 4] : Fin 2 → ℝ) ∈ univ.pi fun _ => Ioi (0 : ℝ) := by
    intro i _
    fin_cases i <;> norm_num
  have heff : IsMaxOn (surplus benefit damage) (univ.pi fun _ => Ioi 0) ![2, 4] := by
    refine (hmain.1 _ hx).2 fun i => ?_
    rw [deriv_benefit i (hx i (mem_univ i)), gscc]
    fin_cases i <;> norm_num
  have hnash : (emissionsGame benefit damage (fun _ => Ioi 0) fun _ => nonempty_Ioi).IsNash nash :=
    (hmain.2.2.1.1 nash).2 fun i => by
      rw [deriv_benefit i (by norm_num [nash])]
      fin_cases i <;> norm_num [nash, damage]
  have h := (netBenefit_efficient_sub_nash (fun _ => isOpen_Ioi) (fun _ => convex_Ioi 0)
    (fun _ => nonempty_Ioi) differentiableOn_benefit strictAntiOn_deriv_benefit damage_pos hx heff
    hnash).2.2
  exact ⟨h.1, h.2.2.2.1.trans_lt h.2.2.2.2.1, h.2.2.2.2.2.2.trans_eq h.2.2.2.2.2.1.symm⟩

/-- The benefit `6 log x` of each of two identical countries. -/
private noncomputable def benefit₀ (_ : Fin 2) (x : ℝ) : ℝ := 6 * Real.log x

private theorem deriv_benefit₀ (i : Fin 2) {x : ℝ} (hx : 0 < x) : deriv (benefit₀ i) x = 6 / x := by
  have h : HasDerivAt (benefit₀ i) (6 * x⁻¹) x := (Real.hasDerivAt_log hx.ne').const_mul _
  rw [h.deriv, div_eq_mul_inv]

-- For two identical countries with benefit `6 log x` and damage `1`, the efficient emissions are
-- `(3, 3)` and the Nash equilibrium is `(6, 6)`, and each country gains from the move.
example : ∀ i, 0 < netBenefit benefit₀ (fun _ => 1) i (fun _ => 3) -
    netBenefit benefit₀ (fun _ => 1) i (fun j => nash j) := by
  have hd : ∀ i, DifferentiableOn ℝ (benefit₀ i) (Ioi 0) := fun _ _ hx =>
    ((Real.hasDerivAt_log (ne_of_gt hx)).const_mul _).differentiableAt.differentiableWithinAt
  have hanti : ∀ i, StrictAntiOn (deriv (benefit₀ i)) (Ioi 0) := fun i x hx y hy hxy => by
    rw [deriv_benefit₀ i hx, deriv_benefit₀ i hy]
    exact div_lt_div_of_pos_left (by norm_num) hx hxy
  have hmain := efficient_and_nash_emissions (B := benefit₀) (α := fun _ => 1)
    (U := fun _ => Ioi 0) (fun _ => isOpen_Ioi) (fun _ => convex_Ioi 0) (fun _ => nonempty_Ioi)
    hd hanti
  have hx : (fun _ => (3 : ℝ)) ∈ univ.pi fun _ : Fin 2 => Ioi (0 : ℝ) := fun _ _ => by norm_num
  have heff : IsMaxOn (surplus benefit₀ fun _ => 1) (univ.pi fun _ => Ioi 0) fun _ => 3 :=
    (hmain.1 _ hx).2 fun i => by
      rw [deriv_benefit₀ i (by norm_num)]
      norm_num [globalSocialCostOfCarbon]
  have hnash : (emissionsGame benefit₀ (fun _ => 1) (fun _ => Ioi 0)
      fun _ => nonempty_Ioi).IsNash nash :=
    (hmain.2.2.1.1 nash).2 fun i => by
      rw [deriv_benefit₀ i (by norm_num [nash])]
      norm_num [nash]
  intro i
  have h := ((netBenefit_efficient_sub_nash (fun _ => isOpen_Ioi) (fun _ => convex_Ioi 0)
    (fun _ => nonempty_Ioi) hd hanti (fun _ => one_pos) hx heff hnash).2.1 (fun x => 6 * Real.log x)
    1 (Ioi 0) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)).2 i
  rw [h.1]
  exact h.2

end SocialCostOfCarbonInternalizationTest
