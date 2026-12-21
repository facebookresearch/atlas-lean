/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.Fintype.Basic
import CSLibExt.Algorithms.Lean.Geometry.ClarksonShorConfigurationSpace

open Cslib.Algorithms.Lean.Geometry.ClarksonShor

private abbrev ground : Finset (Fin 3) := Finset.univ
private abbrev labels : Finset Bool := Finset.univ
private def x₀ : ground := ⟨0, Finset.mem_univ _⟩
private def x₁ : ground := ⟨1, Finset.mem_univ _⟩
private def x₂ : ground := ⟨2, Finset.mem_univ _⟩
private def a : labels := ⟨false, Finset.mem_univ _⟩
private def b : labels := ⟨true, Finset.mem_univ _⟩

private theorem label_cases (Δ : labels) : Δ = a ∨ Δ = b := by
  cases h : Δ.val
  · exact Or.inl (Subtype.ext h)
  · exact Or.inr (Subtype.ext h)

-- a needs 0 and is killed by 1; b needs both 1 and 2 and has no killers.
private def D (Δ : labels) : Finset ground := if Δ.val then {x₁, x₂} else {x₀}
private def K (Δ : labels) : Finset ground := if Δ.val then ∅ else {x₁}

private theorem sample_disjoint (Δ : labels) : Disjoint (D Δ) (K Δ) := by
  rcases label_cases Δ with rfl | rfl <;> decide

private theorem sample_fiber_le (A : Finset ground) :
    (Finset.univ.filter fun Δ => D Δ = A).card ≤ 1 := by
  apply Finset.card_le_one_iff.mpr
  intro Δ Γ hΔ hΓ
  have h := (Finset.mem_filter.mp hΔ).2.trans (Finset.mem_filter.mp hΓ).2.symm
  rcases label_cases Δ with rfl | rfl <;> rcases label_cases Γ with rfl | rfl
  · rfl
  · exact ((by decide : D a ≠ D b) h).elim
  · exact ((by decide : D b ≠ D a) h).elim
  · rfl

private def sample : ConfigurationSpace ground labels 1 :=
  ConfigurationSpace.mk D K sample_disjoint sample_fiber_le

example : sample.dimension = 2 := by
  apply le_antisymm
  · apply sample.dimension_le_iff.mpr
    intro Δ
    simp only [sample, ConfigurationSpace.defining_mk]
    rcases label_cases Δ with rfl | rfl <;> decide
  · have hb := sample.dimension_le_iff.mp le_rfl b
    simpa only [sample, ConfigurationSpace.defining_mk, show (D b).card = 2 by decide] using hb

private def sparse : Finset ground := {x₀, x₂}
private def full : Finset ground := {x₀, x₁, x₂}

-- At first, b is missing a defining element; adding 1 activates b but kills a.
example : sample.active sparse = {a} := by
  ext Δ
  rw [ConfigurationSpace.mem_active_iff, Finset.mem_singleton]
  simp only [sample, ConfigurationSpace.defining_mk, ConfigurationSpace.killing_mk]
  rcases label_cases Δ with rfl | rfl <;> decide

example : sample.active full = {b} := by
  ext Δ
  rw [ConfigurationSpace.mem_active_iff, Finset.mem_singleton]
  simp only [sample, ConfigurationSpace.defining_mk, ConfigurationSpace.killing_mk]
  rcases label_cases Δ with rfl | rfl <;> decide

-- Use an independently enumerated finset to compute the cardinality, rather than
-- evaluating a filter whose decidability instance might still mention the space.
private theorem sample_degree_eq_card (s : full) (T : Finset labels)
    (h : ∀ Δ : labels, Δ ∈ T ↔ (s : ground) ∈ D Δ ∧ D Δ ⊆ full ∧ Disjoint (K Δ) full) :
    sample.degree full s = T.card := by
  rw [ConfigurationSpace.degree_eq_card_filter]
  congr 1
  ext Δ
  rw [Finset.mem_filter, h]
  simp only [Finset.mem_univ, true_and, sample, ConfigurationSpace.defining_mk,
    ConfigurationSpace.killing_mk]

-- The only active configuration defined using 2 is b; none is defined using 0.
example : sample.degree full ⟨x₂, by decide⟩ = 1 := by
  rw [sample_degree_eq_card _ {b}]
  · exact Finset.card_singleton _
  · intro Δ
    rcases label_cases Δ with rfl | rfl <;> decide

example : sample.degree full ⟨x₀, by decide⟩ = 0 := by
  rw [sample_degree_eq_card _ ∅]
  · exact Finset.card_empty
  · intro Δ
    rcases label_cases Δ with rfl | rfl <;> decide

-- The fiber cap need not be one. Both labels here have the empty defining set.
private theorem shared_disjoint (Δ : labels) : Disjoint (∅ : Finset ground) (K Δ) :=
  Finset.disjoint_left.mpr (fun _ h _ => Finset.notMem_empty _ h)

private theorem shared_fiber_le (A : Finset ground) :
    (Finset.univ.filter fun _ : labels => (∅ : Finset ground) = A).card ≤ 2 :=
  (Finset.card_filter_le _ _).trans (by decide)

private def shared : ConfigurationSpace ground labels 2 :=
  ConfigurationSpace.mk (fun _ => ∅) K shared_disjoint shared_fiber_le

-- Both labels can share a defining set when the cap is two, but not when it is one.
example (S : ConfigurationSpace ground labels 1) (h : ∀ Δ, S.defining Δ = ∅) : False := by
  have hcard : (Finset.univ : Finset labels).card ≤ 1 := by
    simpa only [h, Finset.filter_true] using S.card_defining_fiber_le ∅
  exact (by decide : ¬ (Finset.univ : Finset labels).card ≤ 1) hcard

example : shared.active ∅ = Finset.univ := by
  ext Δ
  rw [ConfigurationSpace.mem_active_iff]
  constructor
  · intro _
    exact Finset.mem_univ _
  · intro _
    rw [shared, ConfigurationSpace.defining_mk]
    exact ⟨Finset.empty_subset _, Finset.disjoint_left.mpr (fun _ _ h => Finset.notMem_empty _ h)⟩

-- The maximum on an empty configuration set is zero, even with a nonempty ground set.
private def noConfigs : ConfigurationSpace ground (∅ : Finset Bool) 0 :=
  ConfigurationSpace.mk (fun _ => ∅) (fun _ => ∅) (by simp)
    (fun _ => (Finset.card_filter_le _ _).trans (by decide))

example : noConfigs.dimension = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply noConfigs.dimension_le_iff.mpr
  intro Δ
  exact (Finset.notMem_empty Δ.val Δ.property).elim

-- Client: an active configuration cannot be in conflict with an inserted element.
example {Δ : labels} (h : Δ ∈ sample.active full) : x₁ ∉ sample.killing Δ := by
  intro hk
  exact Finset.disjoint_left.mp (sample.mem_active_iff.mp h).2 hk (by decide)

-- Lemma 8.6 when 2 is added to the sample {0}: a is active on {0} and not in conflict with 2, and
-- it is the configuration active on {0, 2} that 2 does not help define. Both sides are computed
-- directly, and the theorem equates them.
private def single : Finset ground := {x₀}

private theorem active_single : sample.active single = {a} := by
  ext Δ
  rw [ConfigurationSpace.mem_active_iff, Finset.mem_singleton]
  simp only [sample, ConfigurationSpace.defining_mk, ConfigurationSpace.killing_mk]
  rcases label_cases Δ with rfl | rfl <;> decide

private theorem active_insert_single : sample.active (insert x₂ single) = {a} := by
  ext Δ
  rw [ConfigurationSpace.mem_active_iff, Finset.mem_singleton]
  simp only [sample, ConfigurationSpace.defining_mk, ConfigurationSpace.killing_mk]
  rcases label_cases Δ with rfl | rfl <;> decide

example : (sample.active single).filter (fun Δ => x₂ ∉ sample.killing Δ) = {a} ∧
    (sample.active (insert x₂ single)).filter (fun Δ => x₂ ∉ sample.defining Δ) = {a} ∧
    (sample.active single).filter (fun Δ => x₂ ∉ sample.killing Δ) =
      (sample.active (insert x₂ single)).filter (fun Δ => x₂ ∉ sample.defining Δ) := by
  refine ⟨?_, ?_, (sample.active_insert_of_notMem (R := single) (y := x₂) (by decide)).1⟩
  · rw [active_single]
    simp only [sample, ConfigurationSpace.killing_mk]
    decide
  · rw [active_insert_single]
    simp only [sample, ConfigurationSpace.defining_mk]
    decide

-- The count of Lemma 8.6 on {0} and 2 is `1 - 0`, so the count on {0, 2} is `1` too.
example : ((sample.active (insert x₂ single)).card : ℤ) -
    sample.degree (insert x₂ single) ⟨x₂, Finset.mem_insert_self _ _⟩ = 1 := by
  have h := (sample.active_insert_of_notMem (R := single) (y := x₂) (by decide)).2
  have hk : (sample.active single).filter (fun Δ => x₂ ∈ sample.killing Δ) = ∅ := by
    rw [active_single]
    simp only [sample, ConfigurationSpace.killing_mk]
    decide
  rw [← h, hk, active_single]
  rfl

-- The element must be new: for 2, already in {0, 1, 2}, the left side of the count is `1 - 0`,
-- while the right side is `1 - 1`, as b is active and 2 helps define it.
example : ((sample.active full).card : ℤ) -
      ((sample.active full).filter fun Δ => x₂ ∈ sample.killing Δ).card ≠
    (sample.active (insert x₂ full)).card -
      sample.degree (insert x₂ full) ⟨x₂, Finset.mem_insert_self _ _⟩ := by
  rw [ConfigurationSpace.degree_eq_card_filter]
  have hfull : insert x₂ full = full := by decide
  simp only [hfull]
  have hT : sample.active full = {b} := by
    ext Δ
    rw [ConfigurationSpace.mem_active_iff, Finset.mem_singleton]
    simp only [sample, ConfigurationSpace.defining_mk, ConfigurationSpace.killing_mk]
    rcases label_cases Δ with rfl | rfl <;> decide
  have hd : (Finset.univ.filter fun Δ => x₂ ∈ sample.defining Δ ∧ sample.defining Δ ⊆ full ∧
      Disjoint (sample.killing Δ) full) = {b} := by
    ext Δ
    rw [Finset.mem_filter, Finset.mem_singleton]
    simp only [Finset.mem_univ, true_and, sample, ConfigurationSpace.defining_mk,
      ConfigurationSpace.killing_mk]
    rcases label_cases Δ with rfl | rfl <;> decide
  rw [hT, hd]
  simp only [sample, ConfigurationSpace.killing_mk]
  decide
