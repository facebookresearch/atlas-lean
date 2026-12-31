/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Topology.Order.OrderClosed
public import Mathlib.Data.List.Pairwise
public import Mathlib.Data.Fin.Basic
public import Mathlib.Topology.UnitInterval

/-!
# Continuous ordered covers

The real-valued statement below extends the unit-interval statement in Hatcher's
Lemma 4.2. The unit-interval version has the original codomain.
This preserves pointwise sets of values, rather than multiplicities or length.
It asserts continuity only.

## References

* [A. Hatcher, *A proof of the Smale conjecture* (Lemma 4.2, pp. 565–566)][hatcher1983smale]
-/
@[expose] public section

namespace ContinuousOrdering

/-- A real-valued version of Hatcher's continuous ordering lemma.
A finite continuous family of real functions has a continuously ordered finite
cover with the same pointwise set of values. The output length may differ.

Source: [A. Hatcher, *A proof of the Smale conjecture*
(Lemma 4.2, pp. 565–566)][hatcher1983smale]. -/
theorem exists_continuous_ordered_cover {X : Type*} [TopologicalSpace X]
    (n : ℕ) (f : Fin n → X → ℝ) (hf : ∀ i, Continuous (f i)) :
    ∃ us : List (X → ℝ), (∀ u ∈ us, Continuous u) ∧
      us.Pairwise (fun u v => ∀ x, u x ≤ v x) ∧
      ∀ x y, (∃ u ∈ us, u x = y) ↔ ∃ i, f i x = y := by
  induction n with
  | zero =>
    refine ⟨[], by simp, by simp, ?_⟩
    intro x y
    simp
  | succ n ih =>
    let a : X → ℝ := f 0
    let low : Fin n → X → ℝ := fun i x => min (f i.succ x) (a x)
    let high : Fin n → X → ℝ := fun i x => max (f i.succ x) (a x)
    obtain ⟨us, hus, hsu, heu⟩ := ih low (fun i => (hf i.succ).min (hf 0))
    obtain ⟨vs, hvs, hsv, hev⟩ := ih high (fun i => (hf i.succ).max (hf 0))
    have hlow : ∀ u ∈ us, ∀ x, u x ≤ a x := by
      intro u hu x
      obtain ⟨i, hi⟩ := (heu x (u x)).mp ⟨u, hu, rfl⟩
      rw [← hi]
      exact min_le_right _ _
    have hhigh : ∀ v ∈ vs, ∀ x, a x ≤ v x := by
      intro v hv x
      obtain ⟨i, hi⟩ := (hev x (v x)).mp ⟨v, hv, rfl⟩
      rw [← hi]
      exact le_max_right _ _
    refine ⟨us ++ a :: vs, ?_, ?_, ?_⟩
    · intro u hu
      rcases List.mem_append.mp hu with hu | hu
      · exact hus u hu
      · rcases List.mem_cons.mp hu with rfl | hu
        · exact hf 0
        · exact hvs u hu
    · rw [List.pairwise_append, List.pairwise_cons]
      refine ⟨hsu, ⟨?_, hsv⟩, ?_⟩
      · intro v hv
        exact hhigh v hv
      · intro u hu v hv x
        rcases List.mem_cons.mp hv with rfl | hv
        · exact hlow u hu x
        · exact (hlow u hu x).trans (hhigh v hv x)
    · intro x y
      constructor
      · rintro ⟨u, hu, hy⟩
        rcases List.mem_append.mp hu with hu | hu
        · obtain ⟨i, hi⟩ := (heu x y).mp ⟨u, hu, hy⟩
          by_cases h : f i.succ x ≤ a x
          · exact ⟨i.succ, by simpa [low, min_eq_left h] using hi⟩
          · exact ⟨0, by simpa [low, a, min_eq_right (le_of_not_ge h)] using hi⟩
        · rcases List.mem_cons.mp hu with rfl | hu
          · exact ⟨0, hy⟩
          · obtain ⟨i, hi⟩ := (hev x y).mp ⟨u, hu, hy⟩
            by_cases h : f i.succ x ≤ a x
            · exact ⟨0, by simpa [high, a, max_eq_right h] using hi⟩
            · exact ⟨i.succ, by simpa [high, max_eq_left (le_of_not_ge h)] using hi⟩
      · rintro ⟨i, hi⟩
        revert hi
        refine Fin.cases ?_ (fun j => ?_) i
        · intro hi
          exact ⟨a, List.mem_append_right _ (List.mem_cons_self), hi⟩
        · intro hi
          by_cases h : f j.succ x ≤ a x
          · have hl : low j x = y := by simpa [low, min_eq_left h] using hi
            obtain ⟨u, hu, hy⟩ := (heu x y).mpr ⟨j, hl⟩
            exact ⟨u, List.mem_append_left _ hu, hy⟩
          · have hh : high j x = y := by
              simpa [high, max_eq_left (le_of_not_ge h)] using hi
            obtain ⟨v, hv, hy⟩ := (hev x y).mpr ⟨j, hh⟩
            exact ⟨v, List.mem_append_right _ (List.mem_cons_of_mem _ hv), hy⟩

/-- If the original functions take values in [0, 1], every function in the
ordered cover also takes values in [0, 1].

Source: [A. Hatcher, *A proof of the Smale conjecture*
(Lemma 4.2, pp. 565–566)][hatcher1983smale]. -/
theorem exists_continuous_ordered_interval_cover {X : Type*} [TopologicalSpace X]
    (n : ℕ) (f : Fin n → X → ℝ) (hf : ∀ i, Continuous (f i))
    (hI : ∀ i x, f i x ∈ Set.Icc (0 : ℝ) 1) :
    ∃ us : List (X → ℝ), (∀ u ∈ us, Continuous u) ∧
      us.Pairwise (fun u v => ∀ x, u x ≤ v x) ∧
      (∀ u ∈ us, ∀ x, u x ∈ Set.Icc (0 : ℝ) 1) ∧
      ∀ x y, (∃ u ∈ us, u x = y) ↔ ∃ i, f i x = y := by
  obtain ⟨us, hc, hs, he⟩ := exists_continuous_ordered_cover n f hf
  refine ⟨us, hc, hs, ?_, he⟩
  intro u hu x
  obtain ⟨i, hi⟩ := (he x (u x)).mp ⟨u, hu, rfl⟩
  rw [← hi]
  exact hI i x


/-- Hatcher's ordered cover with the actual unit-interval codomain. No smoothness
of the ordered maps is asserted. The pointwise set of values is preserved.

Source: [A. Hatcher, *A proof of the Smale conjecture*
(Lemma 4.2, pp. 565–566)][hatcher1983smale]. -/
theorem exists_continuous_ordered_unitInterval_cover {X : Type*} [TopologicalSpace X]
    (n : ℕ) (f : Fin n → X → unitInterval) (hf : ∀ i, Continuous (f i)) :
    ∃ us : List (X → unitInterval), (∀ u ∈ us, Continuous u) ∧
      us.Pairwise (fun u v => ∀ x, (u x : ℝ) ≤ (v x : ℝ)) ∧
      ∀ x y, (∃ u ∈ us, u x = y) ↔ ∃ i, f i x = y := by
  let realF : Fin n → X → ℝ := fun i x => (f i x : ℝ)
  obtain ⟨us, hc, hs, hI, he⟩ := exists_continuous_ordered_interval_cover n realF
    (fun i => continuous_subtype_val.comp (hf i)) (fun i x => (f i x).property)
  let clamp : ℝ → unitInterval := fun r =>
    ⟨max 0 (min 1 r), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  let lift : (X → ℝ) → X → unitInterval := fun u x => clamp (u x)
  have hmatch : ∀ u ∈ us, ∀ x, (lift u x : ℝ) = u x := by
    intro u hu x
    change max 0 (min 1 (u x)) = u x
    rw [min_eq_right (hI u hu x).2, max_eq_right (hI u hu x).1]
  refine ⟨us.map lift, ?_, ?_, ?_⟩
  · intro u hu
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
    exact (continuous_const.max (continuous_const.min (hc v hv))).subtype_mk _
  · rw [List.pairwise_map]
    apply hs.imp
    intro u v huv x
    exact max_le_max le_rfl (min_le_min le_rfl (huv x))
  · intro x y
    constructor
    · rintro ⟨u, hu, hy⟩
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
      have hvalue : v x = (y : ℝ) := by
        rw [← hmatch v hv x]
        exact congrArg Subtype.val hy
      obtain ⟨i, hi⟩ := (he x (y : ℝ)).mp ⟨v, hv, hvalue⟩
      exact ⟨i, Subtype.ext hi⟩
    · rintro ⟨i, hi⟩
      have hvalue : realF i x = (y : ℝ) := congrArg Subtype.val hi
      obtain ⟨u, hu, hy⟩ := (he x (y : ℝ)).mpr ⟨i, hvalue⟩
      refine ⟨lift u, List.mem_map.mpr ⟨u, hu, rfl⟩, Subtype.ext ?_⟩
      exact (hmatch u hu x).trans hy

end ContinuousOrdering
