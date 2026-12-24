/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.FortKernelSupport
import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dual.Lemmas

open SimpleGraph Matrix Finset

private abbrev star := starGraph (0 : Fin 4)
private def leaves : Finset (Fin 4) := {1, 2, 3}
private lemma leafFort : star.IsForcingFort (leaves : Set (Fin 4)) := by
  refine ⟨⟨1, by decide⟩, ?_⟩
  change ∀ i ∉ leaves, ∀ j ∈ leaves, star.Adj i j → ∃ k ∈ leaves, k ≠ j ∧ star.Adj i k
  decide +kernel

-- All three leaves are a fort. Nonconstant prescribed coordinates on this fort
-- can be realized over F₃ with an exactly symmetric matrix, without a sign hypothesis.
private def ternary (i : Fin 4) : ZMod 3 := if i = 0 then 0 else if i = 2 then 2 else 1

example : ∃ A : Matrix (Fin 4) (Fin 4) (ZMod 3), star.HasOffDiagPattern A ∧ A.IsSymm ∧
    A *ᵥ ternary = 0 := by
  have support : Function.support ternary = (leaves : Set (Fin 4)) := Set.ext
    (by decide +kernel : ∀ i : Fin 4, ternary i ≠ 0 ↔ i ∈ leaves)
  apply (star.fort_iff_symmetric_kernel ⟨2, by decide, by decide⟩ ternary
    (fun e => (by decide : ternary 1 ≠ 0) (congrFun e 1))).mp
  rw [support]; exact leafFort

-- The center sees an odd number of nonzero leaves, so the same support is
-- impossible over F₂. Leaving just two leaves nonzero restores realizability.
private def bin (F : Finset (Fin 4)) (i : Fin 4) : ZMod 2 := if i ∈ F then 1 else 0

example : (¬ ∃ A : Matrix (Fin 4) (Fin 4) (ZMod 2), star.HasOffDiagPattern A ∧ A.IsSymm ∧
      A *ᵥ bin leaves = 0) ∧
    ∃ A : Matrix (Fin 4) (Fin 4) (ZMod 2), star.HasOffDiagPattern A ∧ A.IsSymm ∧
      A *ᵥ bin {1, 2} = 0 := by
  rw [star.binary_symmetric_kernel_iff, star.binary_symmetric_kernel_iff]
  decide +kernel

-- Sharp at a nonzero eigenvalue: I+J on K₃ has eigenvalue 1 with the full
-- sum-zero plane as eigenspace. Two coordinates determine vectors in that plane.
example : let A := (1 : Matrix (Fin 3) (Fin 3) ℚ) + Matrix.of (fun _ _ => (1 : ℚ))
    let E := Module.End.eigenspace A.mulVecLin 1
    Function.Injective (fun x : E =>
      fun i : ({0, 1} : Finset (Fin 3)) => (x.val : Fin 3 → ℚ) i.val) ∧
      Module.finrank ℚ E = 2 := by
  dsimp only
  let J : Matrix (Fin 3) (Fin 3) ℚ := Matrix.of fun _ _ => 1
  let A := 1 + J
  let S : Finset (Fin 3) := {0, 1}
  have pat : (⊤ : SimpleGraph (Fin 3)).HasOffDiagPattern A := by
    intro i j ne; simp [A, J, Matrix.one_apply_ne ne, ne]
  have hit (F : Set (Fin 3)) (hf : (⊤ : SimpleGraph (Fin 3)).IsForcingFort F) :
      ¬Disjoint (S : Set _) F := by
    intro h; have only {i : Fin 3} (hi : i ∈ F) : i = 2 := by
      have notin : i ∉ S := fun inside => Set.disjoint_left.mp h inside hi
      exact (by decide : ∀ i : Fin 3, i ∉ S → i = 2) i notin
    obtain ⟨v, hv⟩ := hf.1
    obtain rfl := only hv
    have outside : (0 : Fin 3) ∉ F := fun m => (by decide : (0 : Fin 3) ≠ 2) (only m)
    obtain ⟨j, hj, ne, _⟩ := hf.2 0 outside 2 hv (by decide)
    exact ne (only hj)
  have cert := pat.eigenspace_bound _ S hit 1
  let sumL : (Fin 3 → ℚ) →ₗ[ℚ] ℚ :=
    { toFun := fun x => ∑ i, x i, map_add' := fun x y => Finset.sum_add_distrib,
      map_smul' := fun t x => (Finset.mul_sum ..).symm }
  have eq : Module.End.eigenspace A.mulVecLin 1 = sumL.ker := by
    ext x; rw [Module.End.mem_eigenspace_iff, LinearMap.mem_ker]
    change A *ᵥ x = (1 : ℚ) • x ↔ ∑ i, x i = 0
    simp only [A, add_mulVec, one_mulVec, one_smul, add_eq_left]; constructor
    · intro h; simpa [J, mulVec, dotProduct] using congrFun h 0
    · intro h; funext i; simp [J, mulVec, dotProduct, h]
  have nz : sumL ≠ 0 := by
    intro h; have e := LinearMap.congr_fun h (fun _ => 1); norm_num [sumL] at e
  have dim := Module.Dual.finrank_ker_add_one_of_ne_zero nz
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at dim
  refine ⟨cert.1, ?_⟩; change Module.finrank ℚ (Module.End.eigenspace A.mulVecLin 1) = 2
  rw [eq]; omega
