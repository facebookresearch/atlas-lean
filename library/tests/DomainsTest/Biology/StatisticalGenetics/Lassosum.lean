/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.StatisticalGenetics.Lassosum
import Mathlib.Tactic.NormNum

set_option linter.privateModule false

/-!
# Tests for lassosum: the LASSO from summary statistics

On two SNPs, three GWAS samples and a rank-one reference panel of two samples, with penalty
weight `1 / 2`, shrinkage weight `1 / 2` and marginal correlations `![1 / 2, -1 / 4]`, the
tests exercise every conjunct of `lassosum_summary_statistics`: the ordinary LASSO expansion,
positive definiteness of the shrunk matrix (with its evaluated form and determinant), the
residual LASSO representation, the elastic-net expansion (evaluating the objective to `18` at
weights `![1, -1]`), strict convexity between two concrete weight vectors, and existence and
uniqueness of the minimizing polygenic-score weights.

Source: T. S. H. Mak, R. M. Porsch, S. W. Choi, X. Zhou and P. C. Sham,
"Polygenic scores via penalized regression on summary statistics", Genetic Epidemiology
41 (2017), 469–480, https://doi.org/10.1002/gepi.22050, equations (1)–(8) and the accompanying
proof in the preprint version.
-/

@[expose] public section

namespace DomainsTest.Biology.StatisticalGenetics.Lassosum

open Matrix
open WantedExt.Biology.LassosumWanted

private def X : Matrix (Fin 3) (Fin 2) ℝ := !![1, 0; 0, 1; 1, 1]

private def y : Fin 3 → ℝ := ![1, 2, 3]

private def Xr : Matrix (Fin 2) (Fin 2) ℝ := !![1, 2; 2, 4]

private noncomputable def r : Fin 2 → ℝ := ![1 / 2, -1 / 4]

private def β₀ : Fin 2 → ℝ := ![1, -1]

private theorem hthm :
    let R := shrunkLD Xr (1 / 2)
    let f := summaryObjective (dotProduct y y) R r (1 / 2)
    (∀ β : Fin 2 → ℝ,
      lassoObjective X y (1 / 2) β =
        summaryObjective (dotProduct y y) (X.transpose * X) (X.transpose.mulVec y)
          (1 / 2) β) ∧
    Matrix.PosDef R ∧
    (∃ (W : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ) (c : ℝ),
      W.transpose * W = R ∧ W.transpose.mulVec v = r ∧
        ∀ β : Fin 2 → ℝ, f β = lassoObjective W v (1 / 2) β + c) ∧
    (∀ β : Fin 2 → ℝ,
      f β = dotProduct y y + (1 - 1 / 2) * dotProduct β ((Xr.transpose * Xr).mulVec β) -
        2 * dotProduct β r + (1 / 2) * dotProduct β β + 2 * (1 / 2) * ∑ j, |β j|) ∧
    StrictConvexOn ℝ Set.univ f ∧
    ∃! βhat : Fin 2 → ℝ, ∀ β : Fin 2 → ℝ, f βhat ≤ f β :=
  lassosum_summary_statistics X y Xr r (1 / 2) (1 / 2) (by norm_num) (by norm_num)
    (by norm_num)

/-- Ordinary LASSO expansion on the concrete instance. -/
example : lassoObjective X y (1 / 2) β₀
    = summaryObjective (dotProduct y y) (X.transpose * X) (X.transpose.mulVec y) (1 / 2) β₀ :=
  hthm.1 β₀

private theorem hR : (shrunkLD Xr (1 / 2)).PosDef := hthm.2.1

/-- The shrunk reference LD matrix is positive definite. -/
example : (shrunkLD Xr (1 / 2)).PosDef := hR

/-- Hence its determinant is positive. -/
example : 0 < (shrunkLD Xr (1 / 2)).det := hR.det_pos

/-- Positive definiteness gives positive diagonal entries. -/
example : 0 < (shrunkLD Xr (1 / 2)) 0 0 := hR.diag_pos

/-- The reference panel is rank-deficient, yet shrinkage rescues definiteness. -/
example : Xr.det = 0 := by
  simp [Xr, Matrix.det_fin_two]
  norm_num

/-- The shrunk matrix evaluates as expected. -/
private theorem hR_eq : shrunkLD Xr (1 / 2) = !![3, 5; 5, 21 / 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [shrunkLD, Xr, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply,
      Fin.sum_univ_two, smul_eq_mul] <;>
    norm_num

/-- The determinant evaluates to `13 / 2`. -/
example : (shrunkLD Xr (1 / 2)).det = 13 / 2 := by
  rw [hR_eq, Matrix.det_fin_two]
  norm_num

private theorem hexW : ∃ (W : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ) (c : ℝ),
    W.transpose * W = shrunkLD Xr (1 / 2) ∧ W.transpose.mulVec v = r ∧
      ∀ β : Fin 2 → ℝ,
        summaryObjective (dotProduct y y) (shrunkLD Xr (1 / 2)) r (1 / 2) β =
          lassoObjective W v (1 / 2) β + c := hthm.2.2.1

/-- The LASSO representation holds at the concrete weights. -/
example : ∃ (W : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ) (c : ℝ),
    W.transpose * W = shrunkLD Xr (1 / 2) ∧ W.transpose.mulVec v = r ∧
      summaryObjective (dotProduct y y) (shrunkLD Xr (1 / 2)) r (1 / 2) β₀ =
        lassoObjective W v (1 / 2) β₀ + c := by
  obtain ⟨W, v, c, hW, hWv, hrep⟩ := hexW
  exact ⟨W, v, c, hW, hWv, hrep β₀⟩

/-- Elastic-net expansion at the concrete weights. -/
example : summaryObjective (dotProduct y y) (shrunkLD Xr (1 / 2)) r (1 / 2) β₀
    = dotProduct y y + (1 - 1 / 2) * dotProduct β₀ ((Xr.transpose * Xr).mulVec β₀) -
      2 * dotProduct β₀ r + (1 / 2) * dotProduct β₀ β₀ + 2 * (1 / 2) * ∑ j, |β₀ j| :=
  hthm.2.2.2.1 β₀

/-- The summary objective evaluates to `18` at the concrete weights. -/
example : summaryObjective (dotProduct y y) (shrunkLD Xr (1 / 2)) r (1 / 2) β₀ = 18 := by
  have hexp : summaryObjective (dotProduct y y) (shrunkLD Xr (1 / 2)) r (1 / 2) β₀
      = dotProduct y y + (1 - 1 / 2) * dotProduct β₀ ((Xr.transpose * Xr).mulVec β₀) -
        2 * dotProduct β₀ r + (1 / 2) * dotProduct β₀ β₀ + 2 * (1 / 2) * ∑ j, |β₀ j| :=
    hthm.2.2.2.1 β₀
  rw [hexp]
  simp [dotProduct, Matrix.mulVec, y, r, β₀, Xr, Matrix.mul_apply,
    Fin.sum_univ_two, Fin.sum_univ_three, Matrix.cons_val_two]
  norm_num

private theorem hsc : StrictConvexOn ℝ Set.univ
    (summaryObjective (dotProduct y y) (shrunkLD Xr (1 / 2)) r (1 / 2)) :=
  hthm.2.2.2.2.1

/-- Strict midpoint convexity between two concrete weight vectors. -/
example : summaryObjective (dotProduct y y) (shrunkLD Xr (1 / 2)) r (1 / 2)
      ((1 / 2 : ℝ) • ![0, 0] + (1 / 2 : ℝ) • ![1, 1])
    < (1 / 2 : ℝ) • summaryObjective (dotProduct y y) (shrunkLD Xr (1 / 2)) r (1 / 2) ![0, 0]
      + (1 / 2 : ℝ)
        • summaryObjective (dotProduct y y) (shrunkLD Xr (1 / 2)) r (1 / 2) ![1, 1] := by
  refine hsc.2 (Set.mem_univ _) (Set.mem_univ _) ?_ (by norm_num) (by norm_num) (by norm_num)
  intro h
  simp at h

private theorem hmin : ∃! βhat : Fin 2 → ℝ,
    ∀ β : Fin 2 → ℝ,
      summaryObjective (dotProduct y y) (shrunkLD Xr (1 / 2)) r (1 / 2) βhat ≤
        summaryObjective (dotProduct y y) (shrunkLD Xr (1 / 2)) r (1 / 2) β :=
  hthm.2.2.2.2.2

/-- The minimizer exists and beats the concrete weights. -/
example : ∃ βhat : Fin 2 → ℝ,
    summaryObjective (dotProduct y y) (shrunkLD Xr (1 / 2)) r (1 / 2) βhat ≤
      summaryObjective (dotProduct y y) (shrunkLD Xr (1 / 2)) r (1 / 2) β₀ := by
  obtain ⟨βhat, hle, -⟩ := hmin
  exact ⟨βhat, hle β₀⟩

/-- Any two global minimizers coincide. -/
example (β₁ β₂ : Fin 2 → ℝ)
    (h₁ : ∀ β : Fin 2 → ℝ,
      summaryObjective (dotProduct y y) (shrunkLD Xr (1 / 2)) r (1 / 2) β₁ ≤
        summaryObjective (dotProduct y y) (shrunkLD Xr (1 / 2)) r (1 / 2) β)
    (h₂ : ∀ β : Fin 2 → ℝ,
      summaryObjective (dotProduct y y) (shrunkLD Xr (1 / 2)) r (1 / 2) β₂ ≤
        summaryObjective (dotProduct y y) (shrunkLD Xr (1 / 2)) r (1 / 2) β) :
    β₁ = β₂ := by
  obtain ⟨βhat, -, huniq⟩ := hmin
  rw [huniq β₁ h₁, huniq β₂ h₂]

end DomainsTest.Biology.StatisticalGenetics.Lassosum
