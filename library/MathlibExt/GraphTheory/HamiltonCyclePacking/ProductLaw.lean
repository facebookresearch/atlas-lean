/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-!
# The product law of a random subset, as a finite sum
-/

@[expose] public section

namespace MathlibExt.GraphTheory.HamiltonCyclePacking

open Finset

open Classical in
/-- The sum over subsets `S` of `E` satisfying `A` of the weights `ρ ^ #S * (1 - ρ) ^ (#E - #S)`.
For `ρ ∈ [0, 1]` this is the probability of `A` under independent retention at rate `ρ`. -/
noncomputable def pr {α : Type*} (E : Finset α) (ρ : ℝ) (A : Finset α → Prop) : ℝ :=
  ∑ S ∈ E.powerset, if A S then ρ ^ #S * (1 - ρ) ^ (#E - #S) else 0

variable {α : Type*} {E : Finset α} {ρ : ℝ} {A B : Finset α → Prop}

/-- Every event has nonnegative product probability for `0 ≤ ρ ≤ 1`. -/
theorem pr_nonneg (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) : 0 ≤ pr E ρ A := by
  have : 0 ≤ 1 - ρ := by linarith
  exact sum_nonneg fun S _ => by split_ifs <;> positivity

/-- Events agreeing on all subsets of `E` have the same product weight on `E`. -/
theorem pr_congr (h : ∀ S ⊆ E, (A S ↔ B S)) : pr E ρ A = pr E ρ B :=
  sum_congr rfl fun S hS => by
    have h1 := h S (mem_powerset.mp hS)
    by_cases hA : A S
    · rw [ite_eq_left hA, ite_eq_left (h1.mp hA)]
    · rw [ite_eq_right hA, ite_eq_right fun hB => hA (h1.mpr hB)]

/-- For `0 ≤ ρ ≤ 1`, implication on subsets of `E` gives an inequality of product probabilities. -/
theorem pr_mono (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (h : ∀ S ⊆ E, A S → B S) : pr E ρ A ≤ pr E ρ B := by
  have h2 : 0 ≤ 1 - ρ := by linarith
  refine sum_le_sum fun S hS => ?_
  by_cases hA : A S
  · simp [hA, h S (mem_powerset.mp hS) hA]
  · rw [ite_eq_right hA]
    split_ifs <;> positivity

/-- Adding a fresh element splits the event weight into the cases of including and omitting it,
with factors `ρ` and `1 - ρ`. -/
theorem pr_insert [DecidableEq α] {e : α} (he : e ∉ E) :
    pr (insert e E) ρ A = ρ * pr E ρ (fun S => A (insert e S)) + (1 - ρ) * pr E ρ A := by
  classical
  unfold pr
  rw [sum_powerset_insert he, add_comm, mul_sum, mul_sum]
  congr 1
  · refine sum_congr rfl fun S hS => ?_
    have hS' := mem_powerset.mp hS
    have h1 : #(insert e S) = #S + 1 := card_insert_of_notMem fun h => he (hS' h)
    rw [h1, card_insert_of_notMem he]
    split_ifs
    · rw [Nat.add_sub_add_right]; ring
    · ring
  · refine sum_congr rfl fun S hS => ?_
    have hS' := card_le_card (mem_powerset.mp hS)
    rw [card_insert_of_notMem he]
    split_ifs
    · rw [Nat.sub_add_comm hS']; ring
    · ring

/-- The product weight of the sure event is one. -/
theorem pr_true : pr E ρ (fun _ => True) = 1 := by
  classical
  unfold pr
  simp only [ite_true]
  have h1 := prod_add (fun _ : α => ρ) (fun _ => 1 - ρ) E
  simp only [prod_const, add_sub_cancel, one_pow] at h1
  refine Eq.trans (sum_congr rfl fun S hS => ?_) h1.symm
  rw [card_sdiff_of_subset (mem_powerset.mp hS)]

/-- For `0 ≤ ρ ≤ 1`, the probability of a union of two events is at most the sum of their
probabilities. -/
theorem pr_or_le (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) :
    pr E ρ (fun S => A S ∨ B S) ≤ pr E ρ A + pr E ρ B := by
  classical
  have h2 : 0 ≤ 1 - ρ := by linarith
  unfold pr
  rw [← sum_add_distrib]
  refine sum_le_sum fun S _ => ?_
  have h3 : 0 ≤ ρ ^ #S * (1 - ρ) ^ (#E - #S) := by positivity
  by_cases hA : A S <;> by_cases hB : B S <;> simp [hA, hB, h3]

/-- For `0 ≤ ρ ≤ 1`, the probability of a finite union is at most the sum of the event
probabilities. -/
theorem pr_exists_le {ι : Type*} (s : Finset ι) (P : ι → Finset α → Prop) (h0 : 0 ≤ ρ)
    (h1 : ρ ≤ 1) : pr E ρ (fun S => ∃ i ∈ s, P i S) ≤ ∑ i ∈ s, pr E ρ (P i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have : pr E ρ (fun S => ∃ i ∈ (∅ : Finset ι), P i S) = 0 := by
      unfold pr
      exact sum_eq_zero fun S _ => by simp
    rw [this, sum_empty]
  | insert a s ha ih =>
    rw [sum_insert ha]
    refine le_trans (le_trans (pr_mono h0 h1 (B := fun S => P a S ∨ ∃ i ∈ s, P i S) ?_)
      (pr_or_le h0 h1)) (add_le_add_right ih _)
    rintro S - ⟨i, hi, h⟩
    rcases mem_insert.mp hi with rfl | hi
    · exact .inl h
    · exact .inr ⟨i, hi, h⟩

/-- The product weight of a complement is one minus that of the event. -/
theorem pr_not : pr E ρ (fun S => ¬ A S) = 1 - pr E ρ A := by
  classical
  rw [← pr_true (E := E) (ρ := ρ)]
  unfold pr
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun S _ => ?_
  by_cases hA : A S <;> simp [hA]

/-- For disjoint subsets `T` and `U` of `E`, the product weight of containing `T` and avoiding `U`
is `ρ ^ #T * (1 - ρ) ^ #U`. -/
theorem pr_cylinder {T U : Finset α} (hT : T ⊆ E) (hU : U ⊆ E)
    (hTU : Disjoint T U) :
    pr E ρ (fun S => T ⊆ S ∧ Disjoint U S) = ρ ^ #T * (1 - ρ) ^ #U := by
  classical
  induction E using Finset.induction_on generalizing T U with
  | empty =>
    obtain rfl := subset_empty.mp hT
    obtain rfl := subset_empty.mp hU
    simp [pr]
  | insert e E he ih =>
    rw [pr_insert he]
    by_cases h1 : e ∈ T
    · have h2 : e ∉ U := fun h => disjoint_left.mp hTU h1 h
      have hU' : U ⊆ E := fun x hx => (mem_insert.mp (hU hx)).resolve_left fun h => h2 (h ▸ hx)
      have hT' : T.erase e ⊆ E := fun x hx =>
        (mem_insert.mp (hT (mem_of_mem_erase hx))).resolve_left (ne_of_mem_erase hx)
      have e1 : pr E ρ (fun S => T ⊆ insert e S ∧ Disjoint U (insert e S)) =
          pr E ρ (fun S => T.erase e ⊆ S ∧ Disjoint U S) := pr_congr fun S _ => by
        rw [subset_insert_iff, disjoint_insert_right]
        simp [h2]
      have e2 : pr E ρ (fun S => T ⊆ S ∧ Disjoint U S) = 0 := by
        unfold pr
        refine sum_eq_zero fun S hS => ite_eq_right ?_
        rintro ⟨h3, -⟩
        exact he (mem_powerset.mp hS (h3 h1))
      rw [e1, e2, ih hT' hU' (disjoint_of_subset_left (erase_subset _ _) hTU),
        ← card_erase_add_one h1]
      ring
    · have hT' : T ⊆ E := fun x hx => (mem_insert.mp (hT hx)).resolve_left fun h => h1 (h ▸ hx)
      by_cases h2 : e ∈ U
      · have hU' : U.erase e ⊆ E := fun x hx =>
          (mem_insert.mp (hU (mem_of_mem_erase hx))).resolve_left (ne_of_mem_erase hx)
        have e1 : pr E ρ (fun S => T ⊆ insert e S ∧ Disjoint U (insert e S)) = 0 := by
          unfold pr
          refine sum_eq_zero fun S _ => ite_eq_right ?_
          rintro ⟨-, h3⟩
          exact disjoint_left.mp h3 h2 (mem_insert_self _ _)
        have e2 : pr E ρ (fun S => T ⊆ S ∧ Disjoint U S) =
            pr E ρ (fun S => T ⊆ S ∧ Disjoint (U.erase e) S) := pr_congr fun S hS => by
          refine and_congr_right fun _ => ⟨disjoint_of_subset_left (erase_subset _ _), fun h3 => ?_⟩
          rw [disjoint_left] at h3 ⊢
          intro x hx hxS
          by_cases hxe : x = e
          · exact he (hS (hxe ▸ hxS))
          · exact h3 (mem_erase.mpr ⟨hxe, hx⟩) hxS
        rw [e1, e2, ih hT' hU' (disjoint_of_subset_right (erase_subset _ _) hTU),
          ← card_erase_add_one h2]
        ring
      · have hU' : U ⊆ E := fun x hx => (mem_insert.mp (hU hx)).resolve_left fun h => h2 (h ▸ hx)
        have e1 : pr E ρ (fun S => T ⊆ insert e S ∧ Disjoint U (insert e S)) =
            pr E ρ (fun S => T ⊆ S ∧ Disjoint U S) := pr_congr fun S _ => by
          rw [subset_insert_iff, disjoint_insert_right, erase_eq_of_notMem h1]
          simp [h2]
        rw [e1, ih hT' hU' hTU]
        ring

/-- The sum of `f S` over subsets of `E` with weights `ρ ^ #S * (1 - ρ) ^ (#E - #S)`. For `ρ ∈
[0, 1]` this is expectation under independent retention at rate `ρ`. -/
noncomputable def ex (E : Finset α) (ρ : ℝ) (f : Finset α → ℝ) : ℝ :=
  ∑ S ∈ E.powerset, ρ ^ #S * (1 - ρ) ^ (#E - #S) * f S

open Classical in
/-- The product weight of an event equals the expectation of its indicator. -/
theorem pr_eq_ex : pr E ρ A = ex E ρ fun S => if A S then 1 else 0 :=
  sum_congr rfl fun S _ => by
    by_cases h : A S
    all_goals dsimp only
    · rw [ite_eq_left h, ite_eq_left h, mul_one]
    · rw [ite_eq_right h, ite_eq_right h, mul_zero]

/-- Functions agreeing on every subset of `E` have equal product-weight expectations on `E`. -/
theorem ex_congr {f g : Finset α → ℝ} (h : ∀ S ⊆ E, f S = g S) : ex E ρ f = ex E ρ g :=
  sum_congr rfl fun S hS => by rw [h S (mem_powerset.mp hS)]

/-- Adding a fresh element splits the expectation into the cases of including and omitting it, with
factors `ρ` and `1 - ρ`. -/
theorem ex_insert [DecidableEq α] {e : α} (he : e ∉ E) (f : Finset α → ℝ) :
    ex (insert e E) ρ f = ρ * ex E ρ (fun S => f (insert e S)) + (1 - ρ) * ex E ρ f := by
  unfold ex
  rw [sum_powerset_insert he, add_comm, mul_sum, mul_sum]
  congr 1
  · refine sum_congr rfl fun S hS => ?_
    have hS' := mem_powerset.mp hS
    have h1 : #(insert e S) = #S + 1 := card_insert_of_notMem fun h => he (hS' h)
    rw [h1, card_insert_of_notMem he, Nat.add_sub_add_right]; ring
  · refine sum_congr rfl fun S hS => ?_
    have hS' := card_le_card (mem_powerset.mp hS)
    rw [card_insert_of_notMem he, Nat.sub_add_comm hS']; ring

/-- For `0 ≤ ρ ≤ 1`, pointwise order on subsets of `E` implies the same order on expectations. -/
theorem ex_mono (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) {f g : Finset α → ℝ} (h : ∀ S ⊆ E, f S ≤ g S) :
    ex E ρ f ≤ ex E ρ g := by
  have h2 : 0 ≤ 1 - ρ := by linarith
  exact sum_le_sum fun S hS => mul_le_mul_of_nonneg_left (h S (mem_powerset.mp hS)) (by positivity)

/-- The product-weight expectation of a sum is the sum of the expectations. -/
theorem ex_add (f g : Finset α → ℝ) : ex E ρ (fun S => f S + g S) = ex E ρ f + ex E ρ g := by
  unfold ex
  rw [← sum_add_distrib]
  exact sum_congr rfl fun S _ => by ring

/-- A constant factor can be taken outside a product-weight expectation. -/
theorem ex_const_mul (c : ℝ) (f : Finset α → ℝ) : ex E ρ (fun S => c * f S) = c * ex E ρ f := by
  unfold ex
  rw [mul_sum]
  exact sum_congr rfl fun S _ => by ring

/-- The product-weight expectation of a constant is that constant. -/
theorem ex_const (c : ℝ) : ex E ρ (fun _ => c) = c := by
  have h := pr_true (E := E) (ρ := ρ)
  rw [pr_eq_ex] at h
  have h2 : ex E ρ (fun _ => if True then (1 : ℝ) else 0) = ex E ρ fun _ => 1 :=
    ex_congr fun S _ => ite_eq_left trivial
  have h3 : ex E ρ (fun _ => (1 : ℝ)) = 1 := by rw [← h2]; convert h
  have h4 : ex E ρ (fun _ => c * 1) = c * ex E ρ fun _ => 1 := ex_const_mul _ _
  rw [h3] at h4
  simpa using h4

/-- Every event has product probability at most one for `0 ≤ ρ ≤ 1`. -/
theorem pr_le_one (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) : pr E ρ A ≤ 1 := by
  rw [← pr_true (E := E) (ρ := ρ)]
  exact pr_mono h0 h1 fun _ _ _ => trivial

/-- The union of independent samples at rates `ρ₁` and `ρ₂` from the same set has product rate
`1 - (1 - ρ₁) (1 - ρ₂)`. -/
theorem pr_union [DecidableEq α] (ρ₁ ρ₂ : ℝ) (E : Finset α) : ∀ A : Finset α → Prop,
    ex E ρ₁ (fun S₁ => pr E ρ₂ fun S₂ => A (S₁ ∪ S₂)) = pr E (1 - (1 - ρ₁) * (1 - ρ₂)) A := by
  induction E using Finset.induction_on with
  | empty =>
    intro A
    simp only [ex, pr, powerset_empty, sum_singleton, card_empty, Nat.sub_self, pow_zero, mul_one,
      one_mul]
    congr 1
  | insert e E he ih =>
    intro A
    rw [ex_insert he, pr_insert he, ← ih, ← ih]
    have e1 : ex E ρ₁ (fun S => pr (insert e E) ρ₂ fun S₂ => A (insert e S ∪ S₂)) =
        ex E ρ₁ (fun S => pr E ρ₂ fun S₂ => A (insert e (S ∪ S₂))) := by
      refine ex_congr fun S _ => ?_
      rw [pr_insert he]
      have h1 : ∀ S₂, insert e S ∪ insert e S₂ = insert e (S ∪ S₂) := fun S₂ => by
        ext x; simp only [mem_union, mem_insert]; tauto
      have h2 : ∀ S₂, insert e S ∪ S₂ = insert e (S ∪ S₂) := fun S₂ => insert_union _ _ _
      simp only [h1, h2]
      ring
    have e2 : ex E ρ₁ (fun S => pr (insert e E) ρ₂ fun S₂ => A (S ∪ S₂)) =
        ρ₂ * ex E ρ₁ (fun S => pr E ρ₂ fun S₂ => A (insert e (S ∪ S₂))) +
          (1 - ρ₂) * ex E ρ₁ (fun S => pr E ρ₂ fun S₂ => A (S ∪ S₂)) := by
      rw [← ex_const_mul, ← ex_const_mul, ← ex_add]
      refine ex_congr fun S _ => ?_
      rw [pr_insert he]
      have h1 : ∀ S₂, S ∪ insert e S₂ = insert e (S ∪ S₂) := fun S₂ => union_insert _ _ _
      simp only [h1]
    rw [e1, e2]
    ring

end MathlibExt.GraphTheory.HamiltonCyclePacking
