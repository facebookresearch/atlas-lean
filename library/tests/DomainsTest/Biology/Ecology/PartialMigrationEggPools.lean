/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.PartialMigrationEggPools

/-! Tests for the reproduction numbers of partially migrating populations, on two-stage life
histories: migrants with fecundities `(0, 4)` and transitions `(1/2, 0)` (`R^s_0 = 2`) and
residents with fecundities `(0, 2)` and transitions `(1/2, 0)` (`R^r_0 = 1`). The coupled
reproduction numbers are `R^{c1}_0(1/4) = 5/4`, `R^{c2}_0(1, φ_r) = 2` on the edge `φ_s = 1`, and
`R^{c2}_0(1/2, 1/2) = 3/2` inside the square. Also: entries of the isolated and the two coupled
matrices; the one-stage matrix `(f₁ + t₁)` for every `f₁`, `t₁`, and its instance `(5/2)`; `R₀ = 0`
with no stages; Beverton–Holt transitions satisfying (A1)–(A2), one family also with `t_n(0) < 1`;
one step of each density-dependent map; and the case `t_n(0) = 1`, which the wanted threshold
statements exclude: with fecundities `(0, 1)` and transitions `(1, 1)` the reproduction number,
read with the zero-inverse convention, is `0`, and the stage map with fecundities `(0, 1)` and
transitions `t(x) = 1 / (1 + x)`, for which `t(0) = 1`, has the positive fixed point `(1, 1)`. -/

open Set Matrix MathlibExt.Biology.Ecology.Leslie
open MathlibExt.Biology.Epidemiology.NextGenerationMatrix
open Domains.Biology.Ecology.PartialMigrationEggPools

namespace DomainsTest.Biology.Ecology.PartialMigrationEggPools

/-- The entries of a three-stage projection matrix: a fecundity, a transition and the survival of
the last stage. -/
example : projectionMatrix ![0, 2, 3] ![1 / 2, 1 / 3, 1 / 4] 0 1 = 2 ∧
    projectionMatrix ![0, 2, 3] ![1 / 2, 1 / 3, 1 / 4] 1 0 = 1 / 2 ∧
    projectionMatrix ![0, 2, 3] ![1 / 2, 1 / 3, 1 / 4] 2 2 = 1 / 4 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [projectionMatrix_apply]

/-- With one stage, the survival is added to the single entry: for every fecundity `f₁` and survival
`t₁` the projection matrix is `(f₁ + t₁)`. -/
example (f t : Fin 1 → ℝ) : projectionMatrix f t = !![f 0 + t 0] := by
  ext i j
  fin_cases i
  fin_cases j
  simp [projectionMatrix_apply]

/-- With one stage, fecundity `f₁ = 2` and survival `t₁ = 1/2`, the survival is added to the single
entry: the projection matrix is `(5/2)`. -/
example : projectionMatrix ![2] ![1 / 2] = !![5 / 2] := by
  ext i j
  fin_cases i
  fin_cases j
  norm_num [projectionMatrix_apply]

/-- With no stages the reproduction number is `0`. -/
example (f t : Fin 0 → ℝ) : reproductionNumber f t = 0 := by
  rw [reproductionNumber_def, R0]
  simp

private theorem survivorship_one (a b : ℝ) : survivorship ![a, b] 1 = a := by
  rw [survivorship_of_val_eq_succ (j := 0) _ rfl, survivorship_zero]
  simp

private theorem last_lt_one : (![1 / 2, 0] : Fin 2 → ℝ) (Fin.last 1) < 1 := by
  show (0 : ℝ) < 1
  norm_num

private theorem migrant_R0 : reproductionNumber ![0, 4] ![1 / 2, 0] = 2 := by
  rw [reproductionNumber_eq_sum (fun i => by fin_cases i <;> norm_num)
    (fun i => by fin_cases i <;> norm_num) last_lt_one]
  rw [Fin.sum_univ_two, survivorship_one]
  norm_num [Fin.last]

private theorem resident_R0 : reproductionNumber ![0, 2] ![1 / 2, 0] = 1 := by
  rw [reproductionNumber_eq_sum (fun i => by fin_cases i <;> norm_num)
    (fun i => by fin_cases i <;> norm_num) last_lt_one]
  rw [Fin.sum_univ_two, survivorship_one]
  norm_num [Fin.last]

/-- With a single egg pool and a quarter of the eggs becoming migrants, `R^{c1}_0(1/4) = 5/4`. -/
example : singlePoolReproductionNumber (1 / 4) ![0, 4] ![1 / 2, 0] ![0, 2] ![1 / 2, 0] = 5 / 4 := by
  rw [singlePoolReproductionNumber_eq (by norm_num) (fun i => by fin_cases i <;> norm_num)
    (by simp) (fun i => by fin_cases i <;> norm_num) last_lt_one
    (fun i => by fin_cases i <;> norm_num) (by simp) (fun i => by fin_cases i <;> norm_num)
    last_lt_one, migrant_R0, resident_R0]
  norm_num

/-- With two egg pools, the edge `φ_s = 1` attains `R^s_0 = 2`, the larger isolated reproduction
number. -/
example (φr : ℝ) (hφr : φr ∈ Icc (0 : ℝ) 1) :
    twoPoolReproductionNumber 1 φr ![0, 4] ![1 / 2, 0] ![0, 2] ![1 / 2, 0] = 2 := by
  have h := (twoPoolReproductionNumber_extrema (fs := ![0, 4]) (ts := ![1 / 2, 0])
    (fr := ![0, 2]) (tr := ![1 / 2, 0]) (fun i => by fin_cases i <;> norm_num)
    (fun i => by fin_cases i <;> norm_num) last_lt_one (fun i => by fin_cases i <;> norm_num)
    (fun i => by fin_cases i <;> norm_num) last_lt_one).2.2.1
  rw [migrant_R0, resident_R0] at h
  exact (h (by norm_num)).2 φr hφr

/-- Inside the square, `R^{c2}_0(1/2, 1/2) = 3/2`, below `R^s_0 = 2`. -/
example : twoPoolReproductionNumber (1 / 2) (1 / 2) ![0, 4] ![1 / 2, 0] ![0, 2] ![1 / 2, 0] =
    3 / 2 := by
  rw [(twoPoolReproductionNumber_eq (by norm_num) (by norm_num)
    (fun i => by fin_cases i <;> norm_num) (fun i => by fin_cases i <;> norm_num) last_lt_one
    (fun i => by fin_cases i <;> norm_num) (fun i => by fin_cases i <;> norm_num)
    last_lt_one).2, migrant_R0, resident_R0]
  have : ((1 / 2 : ℝ) * 2 + 1 / 2 * 1) ^ 2 - 4 * 2 * 1 * (1 / 2 + 1 / 2 - 1) = (3 / 2) ^ 2 := by
    norm_num
  rw [this, Real.sqrt_sq (by norm_num)]
  norm_num

/-- Beverton–Holt transitions `t(x) = 1 / (1 + x)` satisfy (A1)–(A2). -/
example : SurvivalAssumptions (n := 2) fun _ x => 1 / (1 + 1 * x) :=
  survivalAssumptions_bevertonHolt (fun _ => one_pos) (fun _ => le_rfl) (fun _ => one_pos)

/-- The density-dependent two-stage map with fecundities `(0, 4)` and transitions
`t(x) = 1 / (1 + x)` sends the state `(2, 1)` to `(4, 7/6)`. -/
example : stageMap ![0, 4] (fun _ x => 1 / (1 + x)) ![2, 1] = ![4, 7 / 6] := by
  ext i
  fin_cases i <;>
    norm_num [stageMap_def, projectionMatrix_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Entries of the single-egg-pool matrix with two migrant and two resident stages: the resident
fecundity in the egg-pool row, and the passages from the egg pool to the second resident and the
second migrant stage. -/
example (φ : ℝ) (fs ts fr tr : Fin 2 → ℝ) :
    singlePoolMatrix φ fs ts fr tr (.inl 0) (.inr 0) = fr 1 ∧
    singlePoolMatrix φ fs ts fr tr (.inr 0) (.inl 0) = (1 - φ) * tr 0 ∧
    singlePoolMatrix φ fs ts fr tr (.inl 1) (.inl 0) = φ * ts 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [singlePoolMatrix_def, projectionMatrix_apply]

/-- Entries of the two-egg-pool matrix with two stages in each life history: residents' eggs in
the migrant pool, migrants' eggs in the resident pool, and the passage out of the migrant pool. -/
example (φs φr : ℝ) (fs ts fr tr : Fin 2 → ℝ) :
    twoPoolMatrix φs φr fs ts fr tr (.inl 0) (.inr 1) = (1 - φr) * fr 1 ∧
    twoPoolMatrix φs φr fs ts fr tr (.inr 0) (.inl 1) = (1 - φs) * fs 1 ∧
    twoPoolMatrix φs φr fs ts fr tr (.inl 1) (.inl 0) = ts 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [twoPoolMatrix_def, projectionMatrix_apply]

/-- Beverton–Holt transitions `t(x) = (1/2) / (1 + x)` satisfy (A1)–(A2) and `t_n(0) < 1`. -/
example : SurvivalAssumptions (n := 2) (fun _ x => (1 / 2) / (1 + 1 * x)) ∧
    (fun (_ : Fin 2) (x : ℝ) => (1 / 2) / (1 + 1 * x)) (Fin.last 1) 0 < 1 :=
  ⟨survivalAssumptions_bevertonHolt (fun _ => by norm_num) (fun _ => by norm_num)
    (fun _ => one_pos), by norm_num⟩

/-- The single-egg-pool map with `φ = 1/2`, migrant fecundities `(0, 2)`, resident fecundities
`(0, 4)` and transitions `t(x) = 1 / (1 + x)` sends the state with egg pool `2`, second migrant
stage `1` and second resident stage `1` to egg pool `6` and second stages `5/6` and `5/6`. -/
example : singlePoolMap (1 / 2) ![0, 2] (fun _ x => 1 / (1 + x)) ![0, 4] (fun _ x => 1 / (1 + x))
    (Sum.elim ![2, 1] ![1]) = Sum.elim ![6, 5 / 6] ![5 / 6] := by
  ext (i | i) <;> fin_cases i <;>
    norm_num [singlePoolMap_def, singlePoolMatrix_def, fromBlocks_mulVec, projectionMatrix_apply,
      mulVec, dotProduct, Fin.sum_univ_succ]

/-- The two-egg-pool map with `φ_s = φ_r = 1/2`, migrant fecundities `(0, 2)`, resident
fecundities `(0, 4)` and transitions `t(x) = 1 / (1 + x)` sends the state `(2, 1)` in each life
history to `(3, 7/6)` in each. -/
example : twoPoolMap (1 / 2) (1 / 2) ![0, 2] (fun _ x => 1 / (1 + x)) ![0, 4]
    (fun _ x => 1 / (1 + x)) (Sum.elim ![2, 1] ![2, 1]) = Sum.elim ![3, 7 / 6] ![3, 7 / 6] := by
  ext (i | i) <;> fin_cases i <;>
    norm_num [twoPoolMap_def, twoPoolMatrix_def, fromBlocks_mulVec, projectionMatrix_apply,
      mulVec, dotProduct, Fin.sum_univ_succ]

/-- With fecundities `(0, 1)` and transitions `(1, 1)`, so last-stage survival `t_2 = 1`, the
reproduction number, read with the zero-inverse convention, is `0`. -/
example : reproductionNumber ![0, 1] ![1, 1] = 0 := by
  have hdet : ¬ IsUnit (1 - projectionMatrix 0 (![1, 1] : Fin 2 → ℝ)).det := by
    rw [det_fin_two]
    norm_num [projectionMatrix_apply]
  rw [reproductionNumber_def, R0, nonsing_inv_apply_not_isUnit _ hdet, Matrix.mul_zero,
    Matrix.map_zero _ (map_zero _)]
  simp

/-- The stage map with fecundities `(0, 1)` and transitions `t(x) = 1 / (1 + x)`, for which
`t_2(0) = 1`, fixes the positive state `(1, 1)`. -/
example : stageMap ![0, 1] (fun _ x => 1 / (1 + x)) ![1, 1] = ![1, 1] := by
  ext i
  fin_cases i <;>
    norm_num [stageMap_def, projectionMatrix_apply, mulVec, dotProduct, Fin.sum_univ_two]

end DomainsTest.Biology.Ecology.PartialMigrationEggPools
