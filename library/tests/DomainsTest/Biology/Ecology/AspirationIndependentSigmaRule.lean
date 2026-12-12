/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.AspirationIndependentSigmaRule
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.Linarith

/-!
# Tests of the aspiration-independent sigma rule

A two-individual complete network with logistic decision functions and distinct aspirations
exercises positive, negative and zero first-order responses and homogeneous-aspiration invariance.

Source: B. Wu and L. Zhou, "Individualised aspiration dynamics: Calculation by proofs",
PLoS Computational Biology 14(9) (2018), e1006035, Lemmas 1–2, Theorem 1 and Eqs. (1)–(9),
https://doi.org/10.1371/journal.pcbi.1006035.
-/

namespace DomainsTest.Biology.AspirationIndependentSigmaRule

open WantedExt.Biology.AspirationIndependentSigmaRuleWanted

private noncomputable def decision (x : ℝ) : ℝ := Real.exp x / (1 + Real.exp x)

private theorem decision_mem (x : ℝ) : decision x ∈ Set.Ioo 0 1 := by
  have hp := Real.exp_pos x
  have hd : 0 < 1 + Real.exp x := by linarith
  constructor
  · exact div_pos hp hd
  · exact (div_lt_one hd).mpr (by linarith)

private theorem decision_hasDerivAt (x : ℝ) :
    HasDerivAt decision (Real.exp x / (1 + Real.exp x) ^ 2) x := by
  have hne : 1 + Real.exp x ≠ 0 := ne_of_gt (by linarith [Real.exp_pos x])
  have hd := (Real.hasDerivAt_exp x).div ((Real.hasDerivAt_exp x).const_add 1) hne
  convert hd using 1
  · rfl
  · congr 1
    ring

private theorem decision_differentiable : Differentiable ℝ decision :=
  fun x => (decision_hasDerivAt x).differentiableAt

private theorem decision_deriv_pos (x : ℝ) : 0 < deriv decision x := by
  rw [(decision_hasDerivAt x).deriv]
  exact div_pos (Real.exp_pos x) (sq_pos_of_pos (by linarith [Real.exp_pos x]))

private theorem pair_regular : (⊤ : SimpleGraph (Fin 2)).IsRegularOfDegree 1 := by
  simpa using (SimpleGraph.IsRegularOfDegree.top (V := Fin 2))

private noncomputable def abundance (a b : ℕ → ℝ) (e : Fin 2 → ℝ) : ℝ → ℝ :=
  stationaryAverageAbundance (d := 2) (by decide) (⊤ : SimpleGraph (Fin 2)) pair_regular a b e
    (fun _ => decision) (fun _ x => decision_mem x)

private def aspirations (i : Fin 2) : ℝ := if i = 0 then 0 else 1

private theorem pair_responses :
    ∃ (a : ℕ → ℝ) (c : ℝ), 0 < c ∧
      HasDerivAt (abundance a 0 aspirations) c 0 ∧
      (∃ ε : ℝ, 0 < ε ∧ ∀ β : ℝ, 0 < β → β < ε →
        1 / 2 < abundance a 0 aspirations β) ∧
      HasDerivAt (abundance (-a) 0 aspirations) (-c) 0 ∧
      HasDerivAt (abundance 0 0 aspirations) 0 0 ∧
      ∀ E : ℝ, deriv (abundance a 0 aspirations) 0 =
        deriv (abundance a 0 (fun _ => E)) 0 := by
  classical
  obtain ⟨σ, hσ, h⟩ := aspiration_independent_sigma_rule
    (N := 2) (d := 2) (by decide) (by decide) (⊤ : SimpleGraph (Fin 2)) pair_regular
    (fun _ => decision) (fun _ x => decision_mem x)
    (fun _ => decision_differentiable) (fun _ x => decision_deriv_pos x)
  let a : ℕ → ℝ := fun k => if hk : k < 2 then σ ⟨k, hk⟩ else 0
  let c : ℝ := ∑ k : Fin 2, σ k * σ k
  have ha : ∀ k : Fin 2, a k.val = σ k := by
    intro k
    simp only [a, dite_eq_left k.isLt]
  have hne : ∃ k, σ k ≠ 0 := by
    by_contra hn
    apply hσ
    funext k
    by_contra hk
    exact hn ⟨k, hk⟩
  have hc : 0 < c := by
    apply Finset.sum_pos'
    · intro k hk
      exact mul_self_nonneg (σ k)
    · obtain ⟨k, hk⟩ := hne
      exact ⟨k, Finset.mem_univ k, mul_self_pos.mpr hk⟩
  have hplus : (∑ k : Fin 2, σ k * (a k.val - (0 : ℕ → ℝ) (1 - k.val))) = c := by
    simp [ha, c]
  have hminus : (∑ k : Fin 2, σ k * ((-a) k.val - (0 : ℕ → ℝ) (1 - k.val))) = -c := by
    simp [ha, c, Finset.sum_neg_distrib]
  have hp := (h a 0).1 aspirations
  rw [hplus] at hp
  have hb := (h a 0).2.1 (by rwa [hplus]) aspirations
  have hm := (h (-a) 0).1 aspirations
  rw [hminus] at hm
  have hz := (h 0 0).1 aspirations
  simp only [Pi.zero_apply, sub_self, mul_zero, Finset.sum_const_zero] at hz
  refine ⟨a, c, hc, hp, hb, hm, hz, ?_⟩
  intro E
  exact (h a 0).2.2 aspirations E

end DomainsTest.Biology.AspirationIndependentSigmaRule
