/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.CStarAlgebra.KadisonSinger.CommonPartition
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Tests for common partitions with uniform and nonuniform labels -/

open Matrix Polynomial MathlibExt.Analysis.CStarAlgebra.KadisonSinger

namespace CommonPartitionTests

-- All four blocks are empty in dimension zero; the repeated tuple still has twelve labels.
example (A : Fin 3 → Matrix (Fin 0) (Fin 0) ℂ) (hA : ∀ a, (A a).IsHermitian) :
    ∃ c : Fin 0 → Fin 4,
      (∏ b, weightedPartitionCharpoly (fun (_ : {j // c j = b}) (_ : Fin 3) => (3 : ℂ)⁻¹)
        (fun a => (A a).submatrix (Subtype.val : {j // c j = b} → _) Subtype.val)).maxRealRoot ≤
      (weightedPartitionCharpoly (fun _ (_ : Fin 4 × Fin 3) => (12 : ℂ)⁻¹)
        (fun t => A t.2)).maxRealRoot := by
  convert exists_common_partition_le_repeated_tuple (m := 0) (k := 3) (r := 4)
    (by decide) (by decide) A hA using 1
  norm_num

-- Normalization suffices for monicity even when a weight is negative and A is not Hermitian.
example {m : ℕ} (A : Fin 2 → Matrix (Fin m) (Fin m) ℂ) :
    (weightedPartitionCharpoly (fun _ => ![(2 : ℂ), -1]) A).IsMonicOfDegree m := by
  apply partition_monic_degree
  intro j
  norm_num [Fin.sum_univ_two]

-- All-zero label weights are not normalized and can give a nonmonic polynomial.
example (A : Fin 1 → Matrix (Fin 1) (Fin 1) ℂ) :
    ¬ (weightedPartitionCharpoly (fun _ _ ↦ (0 : ℂ)) A).Monic := by
  simp [weightedPartitionCharpoly]

-- The labels need not be natural numbers. A biased Boolean law gives only real roots.
example {m : ℕ} (A : Bool → Matrix (Fin m) (Fin m) ℂ) (hA : ∀ a, (A a).IsHermitian) :
    let w (_ : Fin m) (a : Bool) : ℝ := if a then 1 / 4 else 3 / 4
    ∀ z ∈ (weightedPartitionCharpoly (fun j a => (w j a : ℂ)) A).roots, z.im = 0 := by
  intro w
  apply hermitian_law_realRooted A hA w
  · intro j a; cases a <;> norm_num [w]
  · intro j; norm_num [Fintype.sum_bool, w]

-- The first index has deterministic matrix and block labels, the second has two different laws.
-- For the selected partition the bound holds for every root of the product, not just the largest.
example (A : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) (hA : ∀ a, (A a).IsHermitian) :
    let w : Fin 2 → Fin 2 → ℝ := ![![1, 0], ![1 / 3, 2 / 3]]
    let p : Fin 2 → Fin 2 → ℝ := ![![0, 1], ![3 / 4, 1 / 4]]
    ∃ c : Fin 2 → Fin 2,
      ∀ z ∈ (∏ b, weightedPartitionCharpoly (fun (j : {j // c j = b}) a => (w j.val a : ℂ))
        (fun a => (A a).submatrix (Subtype.val : {j // c j = b} → _) Subtype.val)).roots,
      z.re ≤ (weightedPartitionCharpoly (fun j (ba : Fin 2 × Fin 2) => (p j ba.1 : ℂ) * w j ba.2)
        (fun ba => A ba.2)).maxRealRoot := by
  intro w p
  obtain ⟨c, hc⟩ := exists_common_partition_weighted (by decide) (by decide) A hA w
    (by intro j a; fin_cases j <;> fin_cases a <;> norm_num [w])
    (by intro j; fin_cases j <;> norm_num [w, Fin.sum_univ_two]) p
    (by intro j b; fin_cases j <;> fin_cases b <;> norm_num [p])
    (by intro j; fin_cases j <;> norm_num [p, Fin.sum_univ_two])
  exact ⟨c, fun _ hz => (root_re_le_maxRealRoot hz).trans hc⟩

end CommonPartitionTests
