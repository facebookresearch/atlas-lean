/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.HolensteinConditioning

/-! # Tests for Holenstein's conditioning lemma -/

open InformationTheory
open MathlibExt.Probability.TotalVariationDistance
open scoped ENNReal NNReal

-- The side alphabet has two values, but a one-point conditional support costs no bits.
-- For a sure event the one-coordinate triple must therefore equal its resampled law.
example (p : PMF Bool) (K : Bool → Fin 1 → PMF Bool) (L : Bool → (Fin 1 → Bool) → PMF Bool)
    (P : PMF ((Bool × (Fin 1 → Bool) × Bool) × Bool))
    (h : ∀ t u v, P.map Prod.fst (t, u, v) = p t * (∏ i, K t i (u i)) * L t u v)
    (hw : P.map Prod.snd true = 1)
    (hW : ∃ a ∈ {a : (Bool × (Fin 1 → Bool) × Bool) × Bool | a.2 = true}, a ∈ P.support) :
    let Q := (P.filter {a | a.2 = true} hW).map Prod.fst
    let TV := Q.map fun a ↦ (a.1, a.2.2)
    (Q.map fun a ↦ a.2.2).support = {false} →
      (Q.map fun a ↦ (a.1, a.2.1 0, a.2.2)).toMeasure =
        (TV.bind fun tv ↦ (K tv.1 0).map fun u ↦ (tv.1, u, tv.2)).toMeasure := by
  intro Q TV hs
  dsimp only [Q] at hs
  have hbound := (holenstein_conditioning_with_side_information 1).1 p K L P h hW
  apply totalVariationDist_eq_zero_iff.mp (le_antisymm _ totalVariationDist_nonneg)
  simpa only [Fin.sum_univ_one, hs, Set.ncard_singleton, Nat.cast_one, hw, ENNReal.toReal_one,
    div_one, Real.logb_one, add_zero, Real.sqrt_zero, mul_zero] using hbound

-- Enumerate the two possible one-coordinate samples.
private lemma sum_bitTuples {α : Type*} [AddCommMonoid α] (f : (Fin 1 → Bool) → α) :
    ∑ u, f u = f (fun _ ↦ true) + f (fun _ ↦ false) := by
  rw [← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp, Fintype.sum_bool]
  rfl

-- For the same observed bit `true`, the event both occurs and fails with positive mass.
-- The three nonzero (observation, event) cells are (1,1):1/2, (1,0):1/4, and (0,0):1/4.
private noncomputable def trial : PMF ((Fin 1 → Bool) × Bool) :=
  PMF.ofFintype (fun a ↦ ((if a.2 then (if a.1 0 then 1 / 2 else 0) else 1 / 4 : ℝ≥0) : ℝ≥0∞))
    (by
      rw [Fintype.sum_prod_type, sum_bitTuples]
      simp only [Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte, ← ENNReal.coe_add,
        ← ENNReal.coe_one, ENNReal.coe_inj]
      norm_num)

-- The event has mass 1/2 and changes the bit law from mass 3/4 at true to a point mass.
-- In particular, the distance in the exponent is nonzero even though W is randomized.
example :
    let p := trial.map fun a ↦ a.1 0
    (p true).toReal = 3 / 4 ∧
      1 / 2 ≤ (2 : ℝ) ^ (-(totalVariationDist (PMF.pure true).toMeasure p.toMeasure) ^ 2) := by
  classical
  intro p
  let W := {a : (Fin 1 → Bool) × Bool | a.2 = true}
  have hW : ∃ a ∈ W, a ∈ trial.support :=
    ⟨(fun _ ↦ true, true), rfl, by norm_num [trial, PMF.mem_support_iff]⟩
  have hfactor u : trial.map Prod.fst u = ∏ j, p (u j) := by
    have he (v : Fin 1 → Bool) : (u = v) ↔ u 0 = v 0 :=
      (Equiv.funUnique (Fin 1) Bool).injective.eq_iff.symm
    simp only [Fin.prod_univ_one, p, PMF.map_apply]
    refine tsum_congr fun a ↦ ?_
    by_cases h : u = a.1 <;> simp [← he, h]
  let Q := (trial.filter W hW).map Prod.fst
  have hcond : (Q.map fun u ↦ u 0) = PMF.pure true := by
    apply PMF.ext
    intro z
    cases z <;> norm_num [Q, PMF.map_comp, Function.comp_def, PMF.map_apply, PMF.pure_apply,
      PMF.filter_apply, tsum_fintype, Fintype.sum_prod_type, sum_bitTuples, Fintype.sum_bool,
      W, Set.indicator_apply, trial]
    exact ENNReal.inv_mul_cancel (by norm_num) (by simp)
  have hw : ((trial.map Prod.snd) true).toReal = 1 / 2 := by
    rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type, sum_bitTuples]
    norm_num [Fintype.sum_bool, trial, ENNReal.toReal_inv]
  constructor
  · dsimp only [p]
    rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type, sum_bitTuples]
    norm_num [Fintype.sum_bool, trial, ENNReal.toReal_add, ENNReal.toReal_inv]
  · have hbound := (holenstein_conditioning_with_side_information (T := Bool) (V := Bool) 1).2
        (fun _ ↦ p) trial hfactor hW
    dsimp only [Q, W] at hcond
    simpa only [hw, Fin.sum_univ_one, hcond] using hbound
