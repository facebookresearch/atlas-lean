/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.MeasureTheory.Covering.VitaliIntervalSharpness
import Mathlib.Tactic.NormNum

open Set

private abbrev canCover {n : ℕ} (x r : Fin n → ℝ) (k : ℝ) : Prop :=
  ∃ J : Finset (Fin n),
    (J : Set (Fin n)).PairwiseDisjoint (fun i ↦ Ioo (x i - r i) (x i + r i)) ∧
    ⋃ i, Ioo (x i - r i) (x i + r i) ⊆ ⋃ j ∈ J, Ioo (x j - k * r j) (x j + k * r j)

-- Centers one unit apart and unit radii: the critical factor two is attained.
example : canCover ![0, 1] (fun _ ↦ 1) 2 := by
  apply (Real.two_interval_vitali_dilation_iff _ _ _ (by norm_num) le_rfl (by norm_num)).mpr
  norm_num

-- The reverse implication rules out a smaller factor for precisely the same input.
example : ¬canCover ![0, 1] (fun _ ↦ 1) (3 / 2) := by
  intro h
  have h' := (Real.two_interval_vitali_dilation_iff ![0, 1] (fun _ ↦ 1) (3 / 2)
    (by norm_num) le_rfl (by norm_num)).mp h
  norm_num at h'

-- Even a factor very close to three cannot work for every finite list.
example : ¬∀ (n : ℕ) (x r : Fin n → ℝ), (∀ i, 0 < r i) → canCover x r (299 / 100) := by
  obtain ⟨n, x, r, hr, hn⟩ := Real.exists_finite_intervals_no_vitali_dilation
    (k := 299 / 100) (by norm_num [mem_Ioo])
  exact fun h ↦ hn (h n x r hr)

-- Taking all four original intervals is not an admissible way to recover coverage.
private abbrev fourValid (J : Finset (Fin 4)) : Prop :=
  let l : Fin 4 → ℝ := ![0, 9, 14, 21]
  let u : Fin 4 → ℝ := ![10, 15, 22, 31]
  (J : Set (Fin 4)).PairwiseDisjoint (fun i ↦ Ioo (l i) (u i)) ∧
    ⋃ i, Ioo (l i) (u i) ⊆ ⋃ j ∈ J, Ioo (2 * l j - u j) (2 * u j - l j)

example : fourValid {0, 3} := (Real.four_interval_vitali_selection_iff _).mpr rfl

example : ¬fourValid Finset.univ :=
  fun h ↦ (by decide : (Finset.univ : Finset (Fin 4)) ≠ {0, 3})
    ((Real.four_interval_vitali_selection_iff _).mp h)
