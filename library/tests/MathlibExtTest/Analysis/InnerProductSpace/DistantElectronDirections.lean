/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.InnerProductSpace.DistantElectronDirections
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Tests for the distant-electron cover

One block suffices at a subcritical threshold. With two nonzero blocks exactly
one can qualify. Four equal blocks show why the threshold must be strict.
-/

open MathlibExt.Analysis.FunctionalAnalysis.RadialSobolevExteriorBallWanted (Rn)

example (ω : Metric.sphere (0 : PiLp 2 (fun _ : Fin 1 => Rn 3)) 1) :
    ∃ j : Fin 1, 1 ≤ ‖ω.val j‖ := by
  have h := PiLp.distant_electron_directions (N := 1) (C := 1 / 2)
    (by decide) (by norm_num) (by norm_num)
  simpa using h.2.2 ω

example :
    let S := Metric.sphere (0 : PiLp 2 (fun _ : Fin 2 => Rn 3)) 1
    let U := fun j : Fin 2 => {ω : S | (2 : ℝ) / 3 < ‖ω.val j‖}
    (∀ j, IsOpen (U j)) ∧ (⋃ j, U j) = Set.univ ∧
      ∃ ω : S, ω ∉ U 0 ∧ ω ∈ U 1 := by
  intro S U
  have hsmall : (2 : ℝ) / 3 < 1 / Real.sqrt (2 : ℕ) := by
    have hq : 0 ≤ 1 / Real.sqrt (2 : ℕ) := by positivity
    rw [← sq_lt_sq₀ (by norm_num : (0 : ℝ) ≤ 2 / 3) hq,
      div_pow, div_pow, Real.sq_sqrt (by positivity)]
    norm_num
  obtain ⟨ho, hc, _⟩ := PiLp.distant_electron_directions (N := 2) (C := 2 / 3)
    (by decide) (by norm_num) hsmall
  let x : PiLp 2 (fun _ : Fin 2 => Rn 3) := WithLp.toLp 2 (fun j : Fin 2 =>
    EuclideanSpace.single (0 : Fin 3) (if j = 0 then (3 : ℝ) / 5 else 4 / 5))
  have h0 : ‖x 0‖ = 3 / 5 := by
    norm_num [x, PiLp.toLp_apply, EuclideanSpace.single, Real.norm_eq_abs]
  have h1 : ‖x 1‖ = 4 / 5 := by
    norm_num [x, PiLp.toLp_apply, EuclideanSpace.single, Real.norm_eq_abs]
  have hx : x ∈ S := by
    change x ∈ Metric.sphere 0 1
    rw [mem_sphere_zero_iff_norm, PiLp.norm_eq_of_L2, Fin.sum_univ_two, h0, h1]
    norm_num
  refine ⟨ho, hc, ⟨x, hx⟩, ?_, ?_⟩
  · change ¬ (2 : ℝ) / 3 < ‖x 0‖
    norm_num [h0]
  · change (2 : ℝ) / 3 < ‖x 1‖
    norm_num [h1]

example :
    let S := Metric.sphere (0 : PiLp 2 (fun _ : Fin 4 => Rn 3)) 1
    (⋃ j : Fin 4, {ω : S | 1 / Real.sqrt 4 < ‖ω.val j‖}) ≠ Set.univ := by
  intro S
  let x : PiLp 2 (fun _ : Fin 4 => Rn 3) := WithLp.toLp 2 (fun _ : Fin 4 =>
    EuclideanSpace.single (0 : Fin 3) ((1 : ℝ) / 2))
  have hn (j : Fin 4) : ‖x j‖ = 1 / 2 := by
    norm_num [x, PiLp.toLp_apply, EuclideanSpace.single, Real.norm_eq_abs]
  have hx : x ∈ S := by
    change x ∈ Metric.sphere 0 1
    rw [mem_sphere_zero_iff_norm, PiLp.norm_eq_of_L2]
    simp only [hn, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  intro cover
  have hm : (⟨x, hx⟩ : S) ∈ ⋃ j : Fin 4, {ω : S | 1 / Real.sqrt 4 < ‖ω.val j‖} := by
    rw [cover]
    exact Set.mem_univ _
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hm
  change 1 / Real.sqrt 4 < ‖x j‖ at hj
  have hs : Real.sqrt 4 = 2 :=
    (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)
  rw [hn j, hs] at hj
  exact lt_irrefl _ hj
