/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.ChemostatInvariance
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Tests for forward chemostat solutions

Independent witnesses cover washout (including zero feed), zero substrate with positive
biomass, and both branches of the substrate-equivalent bound. A client applies the public
existence theorem to a zero-feed initial state with both coordinates positive.
-/

open Real Set
open Domains.Biology.Dynamics.Chemostat
open MathlibExt.Biology.Dynamics.MichaelisMenten (mmRate)

namespace DomainsTest.Biology.Dynamics.Chemostat

-- At washout the trajectory is constant and the upper bound is attained, even at zero feed.
example {Sf : ℝ} (hSf : 0 ≤ Sf) :
    IsIntegralCurveOn (fun _ ↦ ![0, Sf]) (fun _ ↦ vectorField (mmRate 2 1) 1 Sf 2) (Ici 0) ∧
      (0 : Fin 2 → ℝ) ≤ ![0, Sf] ∧
      substrateEquivalent 2 ![0, Sf] = max (substrateEquivalent 2 ![0, Sf]) Sf := by
  refine ⟨fun t _ ↦ ?_, ?_, ?_⟩
  · simpa only [vectorField_washout] using hasDerivWithinAt_const t (Ici 0) ![0, Sf]
  · simp [Pi.le_def, Fin.forall_fin_two, hSf]
  · simp [substrateEquivalent]

-- With no feed and no substrate, biomass decays: `Z(0) = 1` is the larger argument of `max`.
example :
    ∃ x : ℝ → Fin 2 → ℝ, x 0 = ![2, 0] ∧
      IsIntegralCurveOn x (fun _ ↦ vectorField (mmRate 2 1) 1 0 2) (Ici 0) ∧
      ∀ t ≥ 0, 0 ≤ x t ∧ substrateEquivalent 2 (x t) ≤ max (substrateEquivalent 2 ![2, 0]) 0 := by
  refine ⟨fun t ↦ ![2 * exp (-t), 0], by simp, ?_, ?_⟩
  · intro t _
    refine hasDerivWithinAt_pi.2 fun i ↦ ?_
    fin_cases i
    · simpa [mmRate, neg_mul] using
        ((hasDerivAt_neg t).exp.const_mul 2).hasDerivWithinAt (s := Ici 0)
    · simpa [mmRate] using hasDerivWithinAt_const t (Ici 0) (0 : ℝ)
  · intro t ht
    have he : exp (-t) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr ht)
    refine ⟨by simp [Pi.le_def, Fin.forall_fin_two, (exp_pos _).le], ?_⟩
    norm_num [substrateEquivalent]
    linarith

-- Without biomass and with empty initial substrate, the feed is the larger argument of `max`.
example :
    ∃ x : ℝ → Fin 2 → ℝ, x 0 = 0 ∧
      IsIntegralCurveOn x (fun _ ↦ vectorField (mmRate 2 1) 1 1 2) (Ici 0) ∧
      ∀ t ≥ 0, 0 ≤ x t ∧ substrateEquivalent 2 (x t) ≤ max (substrateEquivalent 2 0) 1 := by
  refine ⟨fun t ↦ ![0, 1 - exp (-t)], ?_, ?_, ?_⟩
  · ext i
    fin_cases i <;> simp
  · intro t _
    refine hasDerivWithinAt_pi.2 fun i ↦ ?_
    fin_cases i
    · simpa using hasDerivWithinAt_const t (Ici 0) (0 : ℝ)
    · simpa using ((hasDerivAt_neg t).exp.const_sub 1).hasDerivWithinAt (s := Ici 0)
  · intro t ht
    have he : exp (-t) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr ht)
    exact ⟨by simp [Pi.le_def, Fin.forall_fin_two, sub_nonneg.mpr he],
      by simp [substrateEquivalent, (exp_pos _).le]⟩

example : ∃ x : ℝ → Fin 2 → ℝ, x 0 = ![2, 1] ∧
    IsIntegralCurveOn x (fun _ ↦ vectorField (mmRate 2 1) 1 0 2) (Ici 0) ∧
    ∀ t ≥ 0, 0 ≤ x t ∧ substrateEquivalent 2 (x t) ≤ 2 := by
  have h₀ : (0 : Fin 2 → ℝ) ≤ ![2, 1] := by norm_num [Pi.le_def, Fin.forall_fin_two]
  obtain ⟨x, hx₀, hx, hbound⟩ := (exists_forward_monod_solution (μm := 2) one_pos two_pos one_pos
    le_rfl h₀).1
  refine ⟨x, hx₀, hx, fun t ht ↦ ?_⟩
  simpa only [show max (substrateEquivalent 2 ![2, 1]) 0 = 2 by norm_num [substrateEquivalent]]
    using hbound t ht

end DomainsTest.Biology.Dynamics.Chemostat
