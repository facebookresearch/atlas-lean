/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.HamiltonCyclePacking.ProductLaw
public import Mathlib.Algebra.BigOperators.Ring.Finset

import Mathlib.Tactic

/-!
# Random subsets with unequal probabilities
-/

@[expose] public section

namespace MathlibExt.GraphTheory.HamiltonCyclePacking

open Finset

variable {α : Type*} [DecidableEq α]

/-- The sum of `f S` over subsets `S` of `E`, weighted by the product of `w e` for retained
elements and `1 - w e` for discarded elements. For weights in `[0, 1]` this is expectation under
independent retention. -/
noncomputable def exw (E : Finset α) (w : α → ℝ) (f : Finset α → ℝ) : ℝ :=
  ∑ S ∈ E.powerset, (∏ e ∈ S, w e) * (∏ e ∈ E \ S, (1 - w e)) * f S

private theorem exw_empty (w : α → ℝ) (f : Finset α → ℝ) : exw ∅ w f = f ∅ := by simp [exw]

private theorem exw_insert {E : Finset α} {e : α} (he : e ∉ E) (w : α → ℝ) (f : Finset α → ℝ) :
    exw (insert e E) w f = exw E w fun S => w e * f (insert e S) + (1 - w e) * f S := by
  unfold exw
  rw [sum_powerset_insert he, ← sum_add_distrib]
  refine sum_congr rfl fun S hS => ?_
  have hS' := mem_powerset.mp hS
  have heS : e ∉ S := fun h => he (hS' h)
  have h1 : insert e E \ S = insert e (E \ S) := insert_sdiff_of_notMem _ heS
  have h2 : insert e E \ insert e S = E \ S := by
    ext x
    simp only [mem_sdiff, mem_insert, not_or]
    constructor
    · rintro ⟨h3, h4, h5⟩; exact ⟨h3.resolve_left h4, h5⟩
    · rintro ⟨h3, h4⟩; exact ⟨.inr h3, fun h5 => he (h5 ▸ h3), h4⟩
  rw [h1, h2, prod_insert heS, prod_insert fun h => he (mem_sdiff.mp h).1]
  ring

/-- Weighted expectations agree when weights agree on `E` and functions agree on all its subsets.
-/
theorem exw_congr {E : Finset α} {w w' : α → ℝ} {f f' : Finset α → ℝ}
    (hw : ∀ e ∈ E, w e = w' e) (hf : ∀ S ⊆ E, f S = f' S) : exw E w f = exw E w' f' := by
  refine sum_congr rfl fun S hS => ?_
  have hS' := mem_powerset.mp hS
  have p1 : ∏ e ∈ S, w e = ∏ e ∈ S, w' e := prod_congr rfl fun e he => hw e (hS' he)
  have p2 : ∏ e ∈ E \ S, (1 - w e) = ∏ e ∈ E \ S, (1 - w' e) :=
    prod_congr rfl fun e he => by rw [hw e (mem_sdiff.mp he).1]
  rw [p1, p2, hf S hS']

/-- Constant element weights give the uniform-rate product expectation. -/
theorem exw_const (E : Finset α) (ρ : ℝ) (f : Finset α → ℝ) :
    exw E (fun _ => ρ) f = ex E ρ f := by
  refine sum_congr rfl fun S hS => ?_
  rw [prod_const, prod_const, card_sdiff_of_subset (mem_powerset.mp hS)]

/-- Restricting a weighted sample to `F` gives the same expectations as setting all weights outside
`F` to zero. -/
theorem exw_inter (E F : Finset α) (w : α → ℝ) : ∀ f : Finset α → ℝ,
    exw E w (fun S => f (S ∩ F)) = exw E (fun e => if e ∈ F then w e else 0) f := by
  induction E using Finset.induction_on with
  | empty => intro f; rw [exw_empty, exw_empty, empty_inter]
  | insert e E he ih =>
    intro f
    rw [exw_insert he, exw_insert he, ← ih]
    refine exw_congr (fun _ _ => rfl) fun S _ => ?_
    by_cases h : e ∈ F
    · rw [insert_inter_of_mem h, ite_eq_left h]
    · rw [insert_inter_of_notMem h, ite_eq_right h]; ring

/-- Restricting the ground set to a subset containing all nonzero weights preserves the weighted
expectation. -/
theorem exw_subset {E U : Finset α} (hU : U ⊆ E) {w : α → ℝ} (hw : ∀ e ∈ E, e ∉ U → w e = 0)
    (f : Finset α → ℝ) : exw E w f = exw U w f := by
  unfold exw
  symm
  refine sum_subset_zero_on_sdiff (powerset_mono.mpr hU) (fun S hS => ?_) fun S hS => ?_
  · obtain ⟨h1, h2⟩ := mem_sdiff.mp hS
    rw [mem_powerset] at h1 h2
    obtain ⟨e, he, heU⟩ := not_subset.mp h2
    rw [prod_eq_zero he (hw e (h1 he) heU)]
    ring
  · have h1 := mem_powerset.mp hS
    have h2 : ∏ e ∈ U \ S, (1 - w e) = ∏ e ∈ E \ S, (1 - w e) := by
      refine prod_subset (sdiff_subset_sdiff hU Subset.rfl) fun e he he' => ?_
      obtain ⟨h3, h4⟩ := mem_sdiff.mp he
      rw [hw e h3 fun h5 => he' (mem_sdiff.mpr ⟨h5, h4⟩)]
      ring
    rw [h2]

end MathlibExt.GraphTheory.HamiltonCyclePacking
