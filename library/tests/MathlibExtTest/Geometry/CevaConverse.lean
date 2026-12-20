/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.CevaConverse
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import MathlibExt.Geometry.Affine.CevaConverse

/-!
# Tests for the converse of Ceva's theorem

For any affinely independent real triangle, medians exercise the concurrent alternative and
side parameters `1 / 2`, `2`, `-1` exercise the parallel alternative. Both tests obtain
the additional endpoint inequalities from the signed-ratio theorem and exclude the other
geometric alternative using disjointness of parallel cevians.
-/

/-
The median and exterior configurations are adapted from facebookresearch/atlas-lean,
revision f9d99453c2b23bd3989cb858be56af0ede7f4904,
MathlibExtTest/Geometry/Affine/CevaConverse.lean.
Copyright (c) Meta Platforms, Inc. and affiliates; licensed under that repository's LICENSE,
which contains the Apache License, Version 2.0 and its stated restriction.
The source file credits no individual authors.
-/

open scoped Affine BigOperators

namespace MathlibExtTest.Geometry.CevaConverse

/-- The theorem gives endpoint inequalities and concurrency for the three medians;
the parallel alternative is impossible. -/
example {V P : Type*} [AddCommGroup V] [Module ℝ V] [AffineSpace V P]
    (t : Affine.Triangle ℝ P) :
    let d i := AffineMap.lineMap (t.points (i + 1)) (t.points (i + 2)) (1 / 2 : ℝ)
    (∀ i, d i ≠ t.points (i + 1)) ∧
      (∃ q : P, ∀ i, q ∈ line[ℝ, t.points i, d i]) ∧
      ¬ Pairwise (fun i j =>
        (line[ℝ, t.points i, d i]).Parallel (line[ℝ, t.points j, d j])) := by
  let d (i : Fin 3) := AffineMap.lineMap (t.points (i + 1)) (t.points (i + 2)) (1 / 2 : ℝ)
  have hne (i : Fin 3) : d i ≠ t.points (i + 2) := by
    intro h
    have hi : i + 1 ≠ i + 2 := by fin_cases i <;> decide
    have hparam := (AffineMap.lineMap_eq_right_iff.mp h).resolve_left
      (t.independent.injective.ne hi)
    norm_num at hparam
  have hratio (i : Fin 3) :
      d i -ᵥ t.points (i + 1) = (1 : ℝ) • (t.points (i + 2) -ᵥ d i) := by
    simp only [d, AffineMap.lineMap_vsub_left, AffineMap.right_vsub_lineMap, one_smul]
    congr 1
    norm_num
  have h := t.ceva_converse_of_real_signed_ratios d (fun _ => 1)
    (fun i => AffineMap.lineMap_mem_affineSpan_pair _ _ _) hne hratio (by simp)
  have hcommon : ∃ q : P, ∀ i, q ∈ line[ℝ, t.points i, d i] := by
    apply t.exists_mem_cevians_of_weights (fun _ => 1 / 2) (fun _ => 1)
    · intro i
      norm_num
    · norm_num [Fin.sum_univ_three]
  have hnotpar : ¬ Pairwise (fun i j =>
      (line[ℝ, t.points i, d i]).Parallel (line[ℝ, t.points j, d j])) := by
    intro hpar
    have hdis := t.pairwise_disjoint_cevians_of_parallel (fun _ => (1 / 2 : ℝ))
      (by intro i; norm_num) (by intro i; norm_num) hpar
    obtain ⟨q, hq⟩ := hcommon
    exact Set.disjoint_left.mp (hdis (by decide : (0 : Fin 3) ≠ 1)) (hq 0) (hq 1)
  exact ⟨h.1, h.2.resolve_right hnotpar, hnotpar⟩

/-- The exterior configuration gives endpoint inequalities and pairwise parallel cevians;
their disjointness excludes a common point. -/
example {V P : Type*} [AddCommGroup V] [Module ℝ V] [AffineSpace V P]
    (t : Affine.Triangle ℝ P) :
    let r : Fin 3 → ℝ := ![1 / 2, 2, -1]
    let d i := AffineMap.lineMap (t.points (i + 1)) (t.points (i + 2)) (r i)
    (∀ i, d i ≠ t.points (i + 1)) ∧
      Pairwise (fun i j =>
        (line[ℝ, t.points i, d i]).Parallel (line[ℝ, t.points j, d j])) ∧
      ¬ (∃ q : P, ∀ i, q ∈ line[ℝ, t.points i, d i]) := by
  let r : Fin 3 → ℝ := ![1 / 2, 2, -1]
  let ρ : Fin 3 → ℝ := ![1, -2, -1 / 2]
  let d (i : Fin 3) := AffineMap.lineMap (t.points (i + 1)) (t.points (i + 2)) (r i)
  have hr0 (i : Fin 3) : r i ≠ 0 := by
    fin_cases i <;> norm_num [r, Matrix.cons_val_succ]
  have hr1 (i : Fin 3) : r i ≠ 1 := by
    fin_cases i <;> norm_num [r, Matrix.cons_val_succ]
  have hne (i : Fin 3) : d i ≠ t.points (i + 2) := by
    intro h
    have hi : i + 1 ≠ i + 2 := by fin_cases i <;> decide
    exact hr1 i ((AffineMap.lineMap_eq_right_iff.mp h).resolve_left
      (t.independent.injective.ne hi))
  have hcoeff (i : Fin 3) : r i = ρ i * (1 - r i) := by
    fin_cases i <;> norm_num [r, ρ, Matrix.cons_val_succ]
  have hratio (i : Fin 3) :
      d i -ᵥ t.points (i + 1) = ρ i • (t.points (i + 2) -ᵥ d i) := by
    simp only [d, AffineMap.lineMap_vsub_left, AffineMap.right_vsub_lineMap, smul_smul]
    exact congrArg (fun a : ℝ => a • (t.points (i + 2) -ᵥ t.points (i + 1))) (hcoeff i)
  have h := t.ceva_converse_of_real_signed_ratios d ρ
    (fun i => AffineMap.lineMap_mem_affineSpan_pair _ _ _) hne hratio
    (by norm_num [ρ, Fin.prod_univ_three, Matrix.cons_val_succ])
  have hknown : Pairwise (fun i j =>
      (line[ℝ, t.points i, d i]).Parallel (line[ℝ, t.points j, d j])) := by
    apply t.pairwise_parallel_cevians_of_weights r ![4, -2, -2]
    · intro i
      fin_cases i <;> norm_num [Matrix.cons_val_succ]
    · intro i
      fin_cases i <;> norm_num [r, Matrix.cons_val_succ]
    · norm_num [Fin.sum_univ_three, Matrix.cons_val_succ]
  have hdis := t.pairwise_disjoint_cevians_of_parallel r hr0 hr1 hknown
  have hnotcommon : ¬ (∃ q : P, ∀ i, q ∈ line[ℝ, t.points i, d i]) := by
    rintro ⟨q, hq⟩
    exact Set.disjoint_left.mp (hdis (by decide : (0 : Fin 3) ≠ 1)) (hq 0) (hq 1)
  exact ⟨h.1, h.2.resolve_left hnotcommon, hnotcommon⟩

end MathlibExtTest.Geometry.CevaConverse
