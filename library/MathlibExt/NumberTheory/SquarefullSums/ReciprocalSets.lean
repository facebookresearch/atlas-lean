/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Classifying primes by reciprocal sums
-/

@[expose] public section

noncomputable section

namespace MathlibExt.NumberTheory.SquarefullSums

open Finset

/-- A set is rich if finite subsets have unbounded sums of reciprocals.
Including zero has no effect because the inverse of zero is zero. -/
def Rich (S : Set ℕ) : Prop :=
  ∀ M : ℝ, ∃ s : Finset ℕ, (s : Set ℕ) ⊆ S ∧ M < ∑ q ∈ s, (q : ℝ)⁻¹

/-- Bounded reciprocal sums on a set have uniformly small tails, expressed
using finite subsets disjoint from one fixed finite subset. -/
theorem reciprocal_tail {S : Set ℕ} (h : ¬Rich S) :
    ∃ M : ℝ, (∀ s : Finset ℕ, (s : Set ℕ) ⊆ S → ∑ q ∈ s, (q : ℝ)⁻¹ ≤ M) ∧
      ∀ ε : ℝ, 0 < ε → ∃ s : Finset ℕ, (s : Set ℕ) ⊆ S ∧
        ∀ t : Finset ℕ, (t : Set ℕ) ⊆ S → Disjoint s t → ∑ q ∈ t, (q : ℝ)⁻¹ < ε := by
  let A := {r : ℝ | ∃ s : Finset ℕ, (s : Set ℕ) ⊆ S ∧ r = ∑ q ∈ s, (q : ℝ)⁻¹}
  have ha : A.Nonempty := ⟨0, ∅, by simp, by simp⟩
  have hb : BddAbove A := by
    unfold Rich at h
    push Not at h
    obtain ⟨m, hm⟩ := h
    refine ⟨m, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    exact hm s hs
  refine ⟨sSup A, fun s hs => le_csSup hb ⟨s, hs, rfl⟩, ?_⟩
  intro ε hε
  obtain ⟨_, ⟨s, hs, rfl⟩, hl⟩ := exists_lt_of_lt_csSup ha (sub_lt_self (sSup A) hε)
  refine ⟨s, hs, ?_⟩
  intro t ht hd
  have hu : ((s ∪ t : Finset ℕ) : Set ℕ) ⊆ S := by
    rw [coe_union]
    exact Set.union_subset hs ht
  have hu' : (∑ q ∈ s ∪ t, (q : ℝ)⁻¹) ≤ sSup A := le_csSup hb ⟨s ∪ t, hu, rfl⟩
  rw [sum_union hd] at hu'
  linarith

/-- In a finite labeling of S, the union of the fibers with bounded reciprocal
sums has bounded reciprocal sums. -/
theorem exceptional_not_rich {α : Type*} [Finite α] (S : Set ℕ) (f : ℕ → α) :
    ¬Rich {q ∈ S | ¬Rich {r ∈ S | f r = f q}} := by
  classical
  let := Fintype.ofFinite α
  have hm (x : α) : ∃ m : ℝ, 0 ≤ m ∧
      (¬Rich {r ∈ S | f r = x} →
        ∀ t : Finset ℕ, (t : Set ℕ) ⊆ {r ∈ S | f r = x} → ∑ q ∈ t, (q : ℝ)⁻¹ ≤ m) := by
    by_cases h : Rich {r ∈ S | f r = x}
    · exact ⟨0, le_rfl, fun h' => (h' h).elim⟩
    obtain ⟨M, hb, -⟩ := reciprocal_tail h
    exact ⟨M, by simpa using hb ∅ (by simp), fun _ => hb⟩
  choose m h0 hb using hm
  intro he
  obtain ⟨t, ht, hsum⟩ := he (∑ x, m x)
  apply hsum.not_ge
  rw [← sum_fiberwise t f]
  apply sum_le_sum
  intro x _
  by_cases hn : (t.filter fun q => f q = x).Nonempty
  · obtain ⟨q, hq⟩ := hn
    obtain ⟨hqt, hqx⟩ := mem_filter.mp hq
    subst x
    apply hb _ (ht hqt).2
    intro r hr
    exact ⟨(ht (mem_filter.mp hr).1).1, (mem_filter.mp hr).2⟩
  · simpa [not_nonempty_iff_eq_empty.mp hn] using h0 x

end MathlibExt.NumberTheory.SquarefullSums
