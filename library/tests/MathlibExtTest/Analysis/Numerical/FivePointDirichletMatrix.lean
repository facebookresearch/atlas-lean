/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Numerical.FivePointDirichletMatrix
import Mathlib.Tactic.NormNum

open MathlibExt.Analysis.Numerical.FivePointLaplacian

-- At N = 2 there is one interior vertex, with diagonal entry -4 / (1/2)^2.
example : ∃ e : Fin 1 ≃ ↥(interiorMesh 2),
    fivePointLaplacian 2 (fun q => if q.val = (e 0).val then 1 else 0) (e 0) = -16 := by
  classical
  obtain ⟨e, he, _⟩ := exists_rowMajor_dirichletMatrix 2 (by decide)
  refine ⟨e, ?_⟩
  have hp : (e 0).val = (1, 1) := he 0
  rw [fivePointLaplacian_apply]
  norm_num [hp, Prod.mk.injEq]

-- With two interior columns, the first coordinate changes fastest.
example : ∃ e : Fin 4 ≃ ↥(interiorMesh 3), (e 1).val = (2, 1) ∧ (e 2).val = (1, 2) := by
  obtain ⟨e, he, _⟩ := exists_rowMajor_dirichletMatrix 3 (by decide)
  exact ⟨e, he 1, he 2⟩

-- Consecutive linear indices in different rows are not neighbors across the wrap.
example : ∃ e : Fin 4 ≃ ↥(interiorMesh 3),
    fivePointLaplacian 3 (fun q => if q.val = (e 2).val then 1 else 0) (e 1) = 0 := by
  classical
  obtain ⟨e, he, _⟩ := exists_rowMajor_dirichletMatrix 3 (by decide)
  refine ⟨e, ?_⟩
  have hi : (e 1).val = (2, 1) := he 1
  have hj : (e 2).val = (1, 2) := he 2
  rw [fivePointLaplacian_apply]
  norm_num [hi, hj, Prod.mk.injEq]

-- Pin the full former wanted statement through the proved module.
open Classical in
example (N : ℕ) (hN : 2 ≤ N) :
    ∃ e : Fin ((N - 1) ^ 2) ≃ ↥(interiorMesh N),
      (∀ i, (e i).val =
        (((i.val % (N - 1) : ℕ) : ℤ) + 1,
          ((i.val / (N - 1) : ℕ) : ℤ) + 1)) ∧
      (let A : Matrix (Fin ((N - 1) ^ 2)) (Fin ((N - 1) ^ 2)) ℝ :=
        fun i j => fivePointLaplacian N
          (fun q => if q.val = (e j).val then 1 else 0) (e i)
       A.IsSymm ∧ (-A).PosDef ∧
        (∀ i j : Fin ((N - 1) ^ 2),
          i.val / (N - 1) + 1 < j.val / (N - 1) ∨
            j.val / (N - 1) + 1 < i.val / (N - 1) → A i j = 0) ∧
        (∀ i, (Finset.univ.filter (fun j => A i j ≠ 0)).card ≤ 5) ∧
        (∀ (f : ↥(interiorMesh N) → ℝ) (g : ↥(boundaryMesh N) → ℝ)
            (u : ↥(closedMesh N) → ℝ),
          let b : ↥(closedMesh N) → ℝ :=
            fun q => if hq : q.val ∈ boundaryMesh N then g ⟨q.val, hq⟩ else 0
          IsDiscreteDirichletSolution N f g u ↔
            (∀ p : ↥(boundaryMesh N),
              u ⟨p.val, (mem_closedMesh_iff N p.val).mpr (.inr p.property)⟩ = g p) ∧
            A.mulVec
              (fun j => u ⟨(e j).val,
                (mem_closedMesh_iff N (e j).val).mpr (.inl (e j).property)⟩) =
              fun i => f (e i) - fivePointLaplacian N b (e i))) :=
  exists_rowMajor_dirichletMatrix N hN
