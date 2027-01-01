/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.HamiltonCyclePacking.ProductLaw
public import Mathlib.Analysis.SpecialFunctions.Exp

import Mathlib.Tactic

/-!
# Processes that a random set of elements completes
-/

@[expose] public section

namespace MathlibExt.GraphTheory.HamiltonCyclePacking

open Finset

variable {α : Type*} [DecidableEq α]

omit [DecidableEq α] in
/-- For `ρ ≥ 0` and `θ ≥ 1`, the sum of `ρ ^ #Z` over subsets `Z` of `E` of size at most `T` is at
most `θ ^ T * exp (ρ * #E / θ)`. -/
theorem sum_small_subsets_le {ρ θ : ℝ} (h0 : 0 ≤ ρ) (hθ : 1 ≤ θ) (E : Finset α) (T : ℕ) :
    ∑ Z ∈ E.powerset with #Z ≤ T, ρ ^ #Z ≤ θ ^ T * Real.exp (ρ * #E / θ) := by
  classical
  have hθ0 : 0 < θ := by linarith
  calc ∑ Z ∈ E.powerset with #Z ≤ T, ρ ^ #Z ≤
        ∑ Z ∈ E.powerset with #Z ≤ T, θ ^ T * (ρ / θ) ^ #Z := by
        refine sum_le_sum fun Z hZ => ?_
        have h1 := (mem_filter.mp hZ).2
        rw [div_pow, mul_div_assoc', le_div_iff₀ (by positivity), mul_comm]
        gcongr
    _ ≤ ∑ Z ∈ E.powerset, θ ^ T * (ρ / θ) ^ #Z :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
    _ = θ ^ T * (ρ / θ + 1) ^ #E := by
        rw [← mul_sum]
        congr 1
        have h5 := prod_add (fun _ : α => ρ / θ) (fun _ => 1) E
        simp only [prod_const, one_pow, mul_one] at h5
        exact h5.symm
    _ ≤ θ ^ T * Real.exp (ρ / θ) ^ #E := by gcongr; exact Real.add_one_le_exp _
    _ = _ := by rw [← Real.exp_nat_mul]; congr 2; ring

open Classical in
/-- Suppose the empty set reaches stage zero and every reachable subset of `E` of size at most its
stage before `T` has at least `b` choices in `E` for the next step. For `0 ≤ ρ ≤ 1` and `θ ≥ 1`, a
sample of rate `ρ` fails to contain a witness of size at most `T` for stage `T` with probability at
most `T θ ^ T exp (ρ * #E / θ - ρ b)`. -/
theorem pr_no_reach_le {E : Finset α} {ρ θ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (hθ : 1 ≤ θ)
    (Reach : ℕ → Finset α → Prop) (hR0 : Reach 0 ∅) {T b : ℕ}
    (hstep : ∀ N < T, ∀ Z ⊆ E, #Z ≤ N → Reach N Z →
      ∃ F ⊆ E, b ≤ #F ∧ ∀ e ∈ F, Reach (N + 1) (insert e Z)) :
    pr E ρ (fun S => ¬ ∃ Z ⊆ S, #Z ≤ T ∧ Reach T Z) ≤
      T * (θ ^ T * Real.exp (ρ * #E / θ - ρ * b)) := by
  have h2 : 0 ≤ 1 - ρ := by linarith
  have hF : ∀ (N : ℕ) (Z : Finset α), ∃ F : Finset α, F ⊆ E ∧ (N < T → Z ⊆ E → #Z ≤ N →
      Reach N Z → b ≤ #F ∧ ∀ e ∈ F, Reach (N + 1) (insert e Z)) := by
    intro N Z
    by_cases h : N < T ∧ Z ⊆ E ∧ #Z ≤ N ∧ Reach N Z
    · obtain ⟨F, h3, h4⟩ := hstep N h.1 Z h.2.1 h.2.2.1 h.2.2.2
      exact ⟨F, h3, fun _ _ _ _ => h4⟩
    · exact ⟨∅, empty_subset _, fun a b c d => absurd ⟨a, b, c, d⟩ h⟩
  choose F hFE hF using hF
  let 𝒵 : ℕ → Finset (Finset α) := fun N => E.powerset.filter fun Z =>
    #Z ≤ N ∧ Reach N Z ∧ Disjoint Z (F N Z)
  have hsub : pr E ρ (fun S => ¬ ∃ Z ⊆ S, #Z ≤ T ∧ Reach T Z) ≤
      pr E ρ (fun S => ∃ N ∈ range T, ∃ Z ∈ 𝒵 N, Z ⊆ S ∧ Disjoint (F N Z) S) := by
    refine pr_mono h0 h1 fun S hS hno => ?_
    -- the last step that can be reached
    have hex : ∃ N, ¬ ∃ Z ⊆ S, #Z ≤ N ∧ Reach N Z := ⟨T, hno⟩
    have hN := Nat.find_spec hex
    have hN0 : Nat.find hex ≠ 0 := fun h => by
      rw [h] at hN
      exact hN ⟨∅, empty_subset _, le_rfl, hR0⟩
    obtain ⟨N, hNe⟩ : ∃ N, Nat.find hex = N + 1 := ⟨Nat.find hex - 1, by omega⟩
    have hNT : N < T := by have := Nat.find_min' hex hno; omega
    have hprev := Nat.find_min hex (m := N) (by omega)
    rw [not_not] at hprev
    obtain ⟨Z, z1, z2, z3⟩ := hprev
    rw [hNe] at hN
    have h3 := (hF N Z hNT (z1.trans hS) z2 z3).2
    have h4 : Disjoint (F N Z) S := by
      rw [disjoint_left]
      intro e he heS
      exact hN ⟨insert e Z, insert_subset heS z1, (card_insert_le _ _).trans (by omega), h3 e he⟩
    exact ⟨N, mem_range.mpr hNT, Z, mem_filter.mpr ⟨mem_powerset.mpr (z1.trans hS), z2, z3,
      (disjoint_of_subset_right z1 h4).symm⟩, z1, h4⟩
  have hone : ∀ N ∈ range T, ∑ Z ∈ 𝒵 N, pr E ρ (fun S => Z ⊆ S ∧ Disjoint (F N Z) S) ≤
      θ ^ T * Real.exp (ρ * #E / θ - ρ * b) := by
    intro N hN
    rw [mem_range] at hN
    have h3 : ∀ Z ∈ 𝒵 N, pr E ρ (fun S => Z ⊆ S ∧ Disjoint (F N Z) S) ≤
        ρ ^ #Z * Real.exp (-(ρ * b)) := by
      intro Z hZ
      obtain ⟨z0, z2, z3, z4⟩ := mem_filter.mp hZ
      rw [pr_cylinder (mem_powerset.mp z0) (hFE N Z) z4]
      have h4 := (hF N Z hN (mem_powerset.mp z0) z2 z3).1
      gcongr
      calc (1 - ρ) ^ #(F N Z) ≤ (1 - ρ) ^ b := pow_le_pow_of_le_one h2 (by linarith) h4
        _ ≤ Real.exp (-ρ) ^ b := by gcongr; have := Real.add_one_le_exp (-ρ); linarith
        _ = _ := by rw [← Real.exp_nat_mul]; ring_nf
    refine (sum_le_sum h3).trans ?_
    rw [← sum_mul, sub_eq_add_neg, Real.exp_add, ← mul_assoc]
    gcongr
    refine le_trans (sum_le_sum_of_subset_of_nonneg (fun Z hZ => ?_) fun _ _ _ => by positivity)
      (sum_small_subsets_le h0 hθ E T)
    obtain ⟨z0, z2, -, -⟩ := mem_filter.mp hZ
    exact mem_filter.mpr ⟨z0, by omega⟩
  refine hsub.trans ((pr_exists_le _ _ h0 h1).trans ?_)
  refine (sum_le_sum fun N hN => (pr_exists_le _ _ h0 h1).trans (hone N hN)).trans ?_
  rw [sum_const, card_range, nsmul_eq_mul]

end MathlibExt.GraphTheory.HamiltonCyclePacking
