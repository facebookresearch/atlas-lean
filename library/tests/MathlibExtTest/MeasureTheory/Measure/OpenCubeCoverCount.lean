/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.MeasureTheory.Measure.OpenCubeCoverCount
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Data.Fin.VecNotation

open Set MeasureTheory OpenCubeCoverCount Filter
open scoped Topology

-- Lebl II, Exercise 10.3.8: the sets really cover and their summed Lebesgue volumes obey the bound.
example {ι : Type*} [Fintype ι] (a b : ι → ℝ) (hab : a ≤ b) {ε : ℝ} (hε : 0 < ε) :
    ∃ (s : ℝ) (k : ℕ) (u : Fin k → ι → ℝ), 0 < s ∧
      Icc a b ⊆ ⋃ j, univ.pi (fun i => Ioo (u j i) (u j i + s)) ∧
      (∑ j, volume.real (univ.pi (fun i => Ioo (u j i) (u j i + s)))) ≤
        volume.real (Icc a b) + ε := by
  obtain ⟨s, k, u, hs, -, hcov, hvol⟩ := exists_small_cover hab hε zero_lt_one
  refine ⟨s, k, u, hs, fun x hx => ?_, ?_⟩
  · obtain ⟨j, hj⟩ := hcov x hx
    exact mem_iUnion.mpr ⟨j, mem_univ_pi.mpr hj⟩
  · simpa only [Measure.real_def, Real.volume_pi_Ioo, Real.volume_Icc_pi, ENNReal.toReal_prod,
      add_sub_cancel_left, ENNReal.toReal_pow, ENNReal.toReal_ofReal hs.le, Finset.prod_const,
      Finset.card_univ,
      Finset.sum_const, nsmul_eq_mul, Fintype.card_fin,
      fun i => ENNReal.toReal_ofReal (sub_nonneg.mpr (hab i))] using! hvol.le

-- The integer-ratio case detects the strict open faces: six, rather than two, unit squares.
example : IsLeast {k : ℕ | ∃ u : Fin k → Fin 2 → ℝ,
    ∀ x ∈ Icc 0 (![2, 1] : Fin 2 → ℝ), ∃ j, ∀ i, x i ∈ Ioo (u j i) (u j i + 1)} 6 := by
  have hab : (0 : Fin 2 → ℝ) ≤ ![2, 1] := by intro i; fin_cases i <;> norm_num
  convert least_count hab zero_lt_one using 1; norm_num [Fin.prod_univ_two]

-- A collapsed coordinate costs one layer, and the optimal summed area tends to zero.
example : Tendsto (fun s : ℝ => (↑(⌊3 / s⌋₊ + 1) : ℝ) * s ^ 2) (𝓝[>] 0) (𝓝 0) := by
  have hL (i : Fin 2) : 0 ≤ (![0, 3] : Fin 2 → ℝ) i := by fin_cases i <;> norm_num
  simpa [Fin.prod_univ_two] using tendsto_optimal_volume (![0, 3] : Fin 2 → ℝ) hL
