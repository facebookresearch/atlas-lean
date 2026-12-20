/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Order.Interval.RealIntervalForms

/-! # Concrete tests for the nine interval forms and countable representations -/

open Set

namespace RealIntervalFormsTest

private def forms (s : Set ℝ) : Prop :=
  (∃ a b : ℝ, a < b ∧ (s = Icc a b ∨ s = Ico a b ∨ s = Ioc a b ∨ s = Ioo a b)) ∨
  (∃ a : ℝ, s = Ici a ∨ s = Ioi a ∨ s = Iic a ∨ s = Iio a) ∨ s = univ

-- Forward classification can be used from concrete points and order-connectedness.
example : forms (Icc (0 : ℝ) 1) :=
  (Real.nontrivial_ordConnected_iff_interval_forms _).mp
    ⟨⟨0, by simp, 1, by simp, zero_ne_one⟩, inferInstance⟩

-- Reverse direction: a half-open interval qualifies, but a singleton cannot.
example : (Ioc (0 : ℝ) 1).Nontrivial ∧ (Ioc (0 : ℝ) 1).OrdConnected :=
  (Real.nontrivial_ordConnected_iff_interval_forms _).mpr
    (Or.inl ⟨0, 1, zero_lt_one, Or.inr (Or.inr (Or.inl rfl))⟩)

example : ¬ forms ({0} : Set ℝ) := by
  intro h
  exact ((Real.nontrivial_ordConnected_iff_interval_forms _).mpr h).1.not_subsingleton
    subsingleton_singleton

-- Both endpoints of [0,1] belong to each open interval in the intersection.
example : ∃ l r : ℕ → ℝ, ∀ n, l n < 0 ∧ 1 < r n := by
  obtain ⟨l, r, _, h⟩ := Real.Icc_eq_countable_inter_nonempty_Ioo (a := 0) (b := 1) zero_lt_one
  have h₀ : (0 : ℝ) ∈ ⋂ n, Ioo (l n) (r n) := by rw [← h]; simp
  have h₁ : (1 : ℝ) ∈ ⋂ n, Ioo (l n) (r n) := by rw [← h]; simp
  exact ⟨l, r, fun n ↦ ⟨(mem_iInter.mp h₀ n).1, (mem_iInter.mp h₁ n).2⟩⟩

-- Equal endpoints still give an intersection of nonempty open intervals.
example (a : ℝ) : ∃ l r : ℕ → ℝ, (∀ n, l n < r n) ∧
    ({a} : Set ℝ) = ⋂ n, Ioo (l n) (r n) := by
  simpa only [Icc_self] using Real.Icc_eq_countable_inter_nonempty_Ioo_of_le (le_refl a)

-- A middle point lies in one of the closed intervals, but the left endpoint lies in none.
example : ∃ l r : ℕ → ℝ, (∀ n, l n < r n) ∧
    (∃ n, (1 / 2 : ℝ) ∈ Icc (l n) (r n)) ∧ ∀ n, (0 : ℝ) ∉ Icc (l n) (r n) := by
  obtain ⟨l, r, hlt, h⟩ := Real.Ioo_eq_countable_union_nontrivial_Icc (a := 0) (b := 1) zero_lt_one
  refine ⟨l, r, hlt, mem_iUnion.mp ?_, fun n hn ↦ ?_⟩
  · rw [← h]
    norm_num [mem_Ioo]
  · have he := mem_iUnion.mpr (show ∃ i, (0 : ℝ) ∈ Icc (l i) (r i) from ⟨n, hn⟩)
    rw [← h] at he
    exact he.1.false

-- The family [0,1], [1,2] realizes the singleton alternative even with strict input endpoints.
example : ∃ c : ℝ, (⋂ i : Bool, Icc (if i then 0 else 1 : ℝ) (if i then 1 else 2)) = {c} := by
  let l : Bool → ℝ := fun i ↦ if i then 0 else 1
  let r : Bool → ℝ := fun i ↦ if i then 1 else 2
  change ∃ c, (⋂ i, Icc (l i) (r i)) = {c}
  have h₁ : (1 : ℝ) ∈ ⋂ i, Icc (l i) (r i) := by
    apply mem_iInter.mpr; intro i; cases i <;> norm_num [l, r, mem_Icc]
  have hone {x : ℝ} (hx : x ∈ ⋂ i, Icc (l i) (r i)) : x = 1 :=
    le_antisymm (mem_iInter.mp hx true).2 (mem_iInter.mp hx false).1
  rcases Real.iInter_Icc_eq_empty_or_singleton_or_nontrivial_Icc l r with he | hs | ⟨a, b, hab, he⟩
  · exact False.elim (he ▸ h₁ : (1 : ℝ) ∈ (∅ : Set ℝ))
  · exact hs
  · have ha := hone (he ▸ left_mem_Icc.mpr hab.le)
    have hb := hone (he ▸ right_mem_Icc.mpr hab.le)
    linarith

end RealIntervalFormsTest
