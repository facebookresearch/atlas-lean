/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.ApproximateSubgroupStructure
import Mathlib.Data.Int.Interval

/-!
# Tests for the structure theorem for approximate subgroups

The theorem is applied to the intervals `[-n, n]` in the integers, which are `2`-approximate
subgroups but not subgroups for `n ≥ 1`, and it is used to show that a finite approximate subgroup
of any group has a large intersection with a coset of the subgroup it provides.
-/

namespace MathlibExtTest.GroupTheory.ApproximateSubgroupStructure

open MetaMathlibExt
open scoped Pointwise

/-- The interval `[-n, n]` of the integers, written multiplicatively. -/
private def interval (n : ℕ) : Set (Multiplicative ℤ) := {x | |x.toAdd| ≤ n}

private lemma interval_finite (n : ℕ) : (interval n).Finite := by
  have h : interval n = Multiplicative.toAdd ⁻¹' Set.Icc (-(n : ℤ)) n := by
    ext x
    exact abs_le (a := x.toAdd)
  rw [h]
  exact (Set.finite_Icc _ _).preimage Multiplicative.toAdd.injective.injOn

private lemma ofAdd_mem_interval {n : ℕ} {z : ℤ} (h₁ : -(n : ℤ) ≤ z) (h₂ : z ≤ n) :
    Multiplicative.ofAdd z ∈ interval n := abs_le.2 ⟨h₁, h₂⟩

private lemma interval_isApproximateSubgroup (n : ℕ) :
    IsApproximateSubgroup 2 (interval n) := by
  classical
  refine ⟨by simp [interval], ?_, {.ofAdd (n : ℤ), .ofAdd (-(n : ℤ))}, ?_, ?_⟩
  · ext x
    simp [interval]
  · exact_mod_cast Finset.card_le_two
  · intro x hx
    rw [pow_two] at hx
    obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_mul.1 hx
    have ha' := abs_le.1 (show |a.toAdd| ≤ n from ha)
    have hb' := abs_le.1 (show |b.toAdd| ≤ n from hb)
    rcases le_total 0 (a.toAdd + b.toAdd) with h | h
    · refine Set.mem_mul.2 ⟨.ofAdd (n : ℤ), by simp, .ofAdd (a.toAdd + b.toAdd - n), ?_, ?_⟩
      · exact ofAdd_mem_interval (by omega) (by omega)
      · rw [← ofAdd_add, add_sub_cancel]
        rfl
    · refine Set.mem_mul.2 ⟨.ofAdd (-(n : ℤ)), by simp, .ofAdd (a.toAdd + b.toAdd + n), ?_, ?_⟩
      · exact ofAdd_mem_interval (by omega) (by omega)
      · rw [← ofAdd_add, neg_add_cancel_comm_assoc]
        rfl

/-- For `n = 1` the interval is not closed under multiplication, so it is not a subgroup. -/
example : (.ofAdd 1 : Multiplicative ℤ) ∈ interval 1 ∧
    (.ofAdd 1 * .ofAdd 1 : Multiplicative ℤ) ∉ interval 1 := by
  constructor <;> simp [interval, ← ofAdd_add]

/-- One constant serves all intervals, and the subgroup covering a long interval by boundedly many
translates is not trivial. -/
example : ∃ C : ℕ, ∀ n : ℕ, C ≤ n → ∃ (H : Subgroup (Multiplicative ℤ))
    (F : Finset (Multiplicative ℤ)), F.card ≤ C ∧ interval n ⊆ (F : Set _) * (H : Set _) ∧
      H ≠ ⊥ := by
  obtain ⟨C, -, h⟩ := breuillard_green_tao_approximate_subgroup (K := 2)
  refine ⟨C, fun n hn => ?_⟩
  obtain ⟨H, -, -, F, -, -, -, -, -, hF, hsub⟩ :=
    h (interval n) (interval_finite n) (interval_isApproximateSubgroup n)
  refine ⟨H, F, hF, hsub, ?_⟩
  rintro rfl
  have h1 : (Finset.Icc (0 : ℤ) n).map Multiplicative.ofAdd.toEmbedding ⊆ F := by
    intro x hx
    obtain ⟨z, hz, rfl⟩ := Finset.mem_map.1 hx
    have hz' := Finset.mem_Icc.1 hz
    have h2 : Multiplicative.ofAdd z ∈ interval n := ofAdd_mem_interval (by omega) hz'.2
    simpa using hsub h2
  have h3 := Finset.card_le_card h1
  rw [Finset.card_map, Int.card_Icc] at h3
  omega

/-- Some left coset of the subgroup contains a proportion of at least `1 / C` of the set, and the
quotient of the subgroup by a normal subgroup inside a bounded product set is nilpotent. -/
example (K : ℝ) : ∃ C : ℕ, ∀ {G : Type*} [Group G] [DecidableEq G] (A : Finset G),
    IsApproximateSubgroup K (A : Set G) → ∃ (H : Subgroup G) (N : Subgroup H) (_ : N.Normal),
      Group.IsNilpotent (H ⧸ N) ∧ ((↑) '' (N : Set H) : Set G) ⊆ ((A : Set G) / A) ^ C ∧
      ∃ g : G, A.card ≤ C * {a ∈ (A : Set G) | g⁻¹ * a ∈ H}.ncard := by
  classical
  obtain ⟨C, -, h⟩ := breuillard_green_tao_approximate_subgroup (K := K)
  refine ⟨C, fun {G} _ _ A hA => ?_⟩
  obtain ⟨H, N, hN, F, S, hnil, -, -, hNA, hF, hsub⟩ := h (A : Set G) A.finite_toSet hA
  refine ⟨H, N, hN, ⟨C, hnil⟩, hNA, ?_⟩
  by_contra! hcon
  have h1 : A ⊆ F.biUnion fun g => A.filter fun a => g⁻¹ * a ∈ H := by
    intro a ha
    obtain ⟨g, hg, x, hx, rfl⟩ := Set.mem_mul.1 (hsub (Finset.mem_coe.2 ha))
    exact Finset.mem_biUnion.2 ⟨g, hg, Finset.mem_filter.2 ⟨ha, by simpa using hx⟩⟩
  have h2 : ∀ g, {a ∈ (A : Set G) | g⁻¹ * a ∈ H}.ncard = (A.filter fun a => g⁻¹ * a ∈ H).card := by
    intro g
    rw [← Set.ncard_coe_finset]
    congr 1
    ext a
    simp
  have hA0 : 0 < A.card := Finset.card_pos.2 ⟨1, by exact_mod_cast hA.one_mem⟩
  have hF0 : F.Nonempty := by
    obtain ⟨g, hg, -⟩ := Set.mem_mul.1 (hsub hA.one_mem)
    exact ⟨g, hg⟩
  have h3 := (Finset.card_le_card h1).trans Finset.card_biUnion_le
  have h4 : C * ∑ g ∈ F, (A.filter fun a => g⁻¹ * a ∈ H).card < F.card * A.card := by
    rw [Finset.mul_sum, ← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_lt_sum_of_nonempty hF0 fun g _ => by rw [← h2]; exact hcon g
  have h5 := (Nat.mul_le_mul_left C h3).trans_lt h4
  exact absurd (Nat.mul_le_mul_right A.card hF) (not_le.2 h5)

end MathlibExtTest.GroupTheory.ApproximateSubgroupStructure
