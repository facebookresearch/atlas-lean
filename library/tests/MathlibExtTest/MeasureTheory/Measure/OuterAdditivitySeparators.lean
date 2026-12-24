/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.MeasureTheory.Measure.OuterAdditivitySeparators
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Basic

open MeasureTheory Set OuterAdditivitySeparators
open scoped ENNReal

-- Jiří Lebl, Basic Analysis II, v6.3, §10.3, Exercises 10.3.14 and 10.3.15, p. 116.
-- https://www.jirka.org/ra/
example (d : ℕ) (A B : Set (Fin d → ℝ)) : volume (A ∪ B) ≤ volume A + volume B :=
  measure_union_le A B

example (d : ℕ) {A B : Set (Fin d → ℝ)} (hB : volume B = 0) : volume (A ∪ B) = volume A := by
  exact le_antisymm (by simpa [hB] using measure_union_le (μ := volume) A B)
    (measure_mono subset_union_left)

-- With only the empty set and the whole space measurable, two disjoint singletons both
-- have outer mass one. No measurable separator can do better than total error one.
example : letI : MeasurableSpace Bool := ⊥
    let μ := Measure.dirac true
    Disjoint ({false} : Set Bool) {true} ∧ μ ({false} ∪ {true}) < μ {false} + μ {true} ∧
      IsLeast {e : ℝ≥0∞ | ∃ U : Set Bool, MeasurableSet U ∧
        e = μ ({false} \ U) + μ ({true} ∩ U)} 1 := by
  let _ : MeasurableSpace Bool := ⊥
  let μ := Measure.dirac true
  have hu : μ univ = 1 := Measure.dirac_apply_of_mem (mem_univ _)
  have hm (b : Bool) : μ {b} = 1 := by
    obtain ⟨S, hs, hS, hμ⟩ := exists_measurable_superset μ ({b} : Set Bool)
    rcases MeasurableSpace.measurableSet_bot_iff.mp hS with rfl | rfl
    · exact (hs (mem_singleton b)).elim
    · exact hμ.symm.trans hu
  refine ⟨disjoint_singleton.mpr (by decide), ?_, ?_⟩
  · rw [hm, hm]; exact (measure_mono (subset_univ _)).trans_lt (by rw [hu]; norm_num)
  · have h := least_error μ (subset_univ ({false} : Set Bool)) (subset_univ ({true} : Set Bool))
      MeasurableSet.univ (hu.trans (hm false).symm) (hu.trans (hm true).symm)
      (by rw [hm]; exact ENNReal.one_ne_top) (by rw [hm]; exact ENNReal.one_ne_top)
    simpa only [inter_self, hu] using h

-- At infinite total mass, equality of the two infinite numbers does not force separation.
example : let A : ℕ → Set ℝ := fun _ => univ
    volume (⋃ n, A n) = ∑' n, volume (A n) ∧
    ¬ ∃ C : ℕ → Set ℝ, Pairwise (Function.onFun Disjoint C) ∧ ∀ n, volume (A n \ C n) = 0 := by
  intro A; constructor
  · have he : (⋃ n, A n) = univ := eq_univ_of_univ_subset (subset_iUnion A 0)
    rw [he]; simp [A]
  · rintro ⟨C, hd, hm⟩
    have hcover : (univ : Set ℝ) ⊆ (A 0 \ C 0) ∪ (A 1 \ C 1) := by
      intro x _; by_cases hx : x ∈ C 0
      · exact Or.inr ⟨trivial, fun h => Set.disjoint_left.mp (hd (by decide : 0 ≠ 1)) hx h⟩
      · exact Or.inl ⟨trivial, hx⟩
    have hz := measure_mono_null hcover (measure_union_null (hm 0) (hm 1))
    simp at hz
