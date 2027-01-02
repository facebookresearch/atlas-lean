/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.QuasiMonteCarlo.StarDiscrepancy

/-! # Tests for `MathlibExt.Analysis.QuasiMonteCarlo.StarDiscrepancy` -/

namespace MathlibExtTest.Analysis.QuasiMonteCarlo.StarDiscrepancy

open MathlibExt.Analysis.QuasiMonteCarlo

/-! ### Anchored boxes -/

-- In positive dimension the box excludes its corner. The origin belongs to the box if and
-- only if every coordinate of the corner is strictly positive.
example : (fun _ : Fin 2 => (1 / 2 : ℝ)) ∉ anchoredBox fun _ : Fin 2 => (1 / 2 : ℝ) := by
  simp [anchoredBox]

example : (0 : Fin 2 → ℝ) ∈ anchoredBox fun _ : Fin 2 => (1 / 2 : ℝ) := by
  simp [anchoredBox]

-- A corner with a zero coordinate gives the empty box.
example (y : Fin 2 → ℝ) : y ∉ anchoredBox ![0, 1] := by
  intro h
  have := (h 0 (Set.mem_univ _)).2
  have := (h 0 (Set.mem_univ _)).1
  simp at *
  linarith

-- In dimension `0` the box is the whole space.
example (a y : Fin 0 → ℝ) : y ∈ anchoredBox a := by
  simp [anchoredBox]

-- For a corner with nonnegative coordinates the volume is their product.
example : (MeasureTheory.volume (anchoredBox ![(1 / 2 : ℝ), 1 / 3])).toReal = 1 / 6 := by
  have h := Real.volume_pi_Ico_toReal (a := (0 : Fin 2 → ℝ)) (b := ![(1 / 2 : ℝ), 1 / 3])
    (by intro j; fin_cases j <;> norm_num)
  simp only [Pi.zero_apply, sub_zero] at h
  rw [anchoredBox, h, Fin.prod_univ_two]
  norm_num

/-! ### Local discrepancy -/

-- One point at the origin of the square: the box `[0, 1/2)²` holds it, so
-- `δ = 1 - 1/4 = 3/4`.
theorem localDiscrepancy_origin :
    localDiscrepancy (fun _ : Fin 1 => (0 : Fin 2 → ℝ)) (fun _ => 1 / 2) = 3 / 4 := by
  classical
  have h : (0 : Fin 2 → ℝ) ∈ anchoredBox fun _ : Fin 2 => (1 / 2 : ℝ) := by simp [anchoredBox]
  unfold localDiscrepancy
  rw [Finset.filter_true_of_mem fun i _ => h]
  norm_num [Fin.prod_univ_two]

-- With no points the fraction is read as `0`.
example (a : Fin 3 → ℝ) (x : Fin 0 → Fin 3 → ℝ) : localDiscrepancy x a = -∏ j, a j := by
  simp [localDiscrepancy]

-- In dimension `0`, the local discrepancy of `n ≥ 1` points vanishes.
example (n : ℕ) (hn : 0 < n) (x : Fin n → Fin 0 → ℝ) (a : Fin 0 → ℝ) :
    localDiscrepancy x a = 0 := by
  have : ∀ y : Fin 0 → ℝ, y ∈ anchoredBox a := fun y => by simp [anchoredBox]
  simp [localDiscrepancy, this, (Nat.cast_pos.2 hn).ne']

-- Points are counted with multiplicity. The one-dimensional sample `(0, 0, 1)` puts two
-- of its three points in `[0, 1/2)`, so `δ(1/2) = 2/3 - 1/2 = 1/6`.
example : localDiscrepancy (![![0], ![0], ![1]] : Fin 3 → Fin 1 → ℝ) ![1 / 2] = 1 / 6 := by
  classical
  have h : (Finset.univ.filter fun i : Fin 3 =>
      (![![0], ![0], ![1]] : Fin 3 → Fin 1 → ℝ) i ∈ anchoredBox ![(1 / 2 : ℝ)]) = {0, 1} := by
    ext i
    fin_cases i <;> norm_num [anchoredBox]
  unfold localDiscrepancy
  rw [h]
  norm_num

-- The upper face is excluded: the point `1` is not in `[0, 1)`, while the denominator is
-- still the full sample size `3`, so `δ(1) = 2/3 - 1 = -1/3`.
example : localDiscrepancy (![![0], ![0], ![1]] : Fin 3 → Fin 1 → ℝ) ![1] = -1 / 3 := by
  classical
  have h : (Finset.univ.filter fun i : Fin 3 =>
      (![![0], ![0], ![1]] : Fin 3 → Fin 1 → ℝ) i ∈ anchoredBox ![(1 : ℝ)]) = {0, 1} := by
    ext i
    fin_cases i <;> norm_num [anchoredBox]
  unfold localDiscrepancy
  rw [h]
  norm_num

/-! ### Star discrepancy -/

example (x : Fin 5 → Fin 2 → ℝ) : starDiscrepancy x ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨starDiscrepancy_nonneg x, starDiscrepancy_le_one x⟩

example (x : Fin 0 → Fin 4 → ℝ) : starDiscrepancy x = 1 :=
  starDiscrepancy_fin_zero x

-- One point at the origin of the square has star discrepancy at least `3/4`.
example : 3 / 4 ≤ starDiscrepancy (fun _ : Fin 1 => (0 : Fin 2 → ℝ)) := by
  have h := abs_localDiscrepancy_le_starDiscrepancy (fun _ : Fin 1 => (0 : Fin 2 → ℝ))
    (a := fun _ => 1 / 2) ⟨fun _ => by norm_num, fun _ => by norm_num⟩
  rw [localDiscrepancy_origin] at h
  norm_num at h
  exact h

end MathlibExtTest.Analysis.QuasiMonteCarlo.StarDiscrepancy
