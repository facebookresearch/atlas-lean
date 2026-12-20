/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Eigenspace.LateKernelGrowth
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open Matrix LinearMap Module Module.End

private abbrev A : Matrix (Fin 4) (Fin 4) ℚ := !![0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 0; 0, 0, 0, 7]
private abbrev T : End ℚ (Fin 4 → ℚ) := A.mulVecLin

-- The third coordinate vector survives two applications but not three. The nilpotent block
-- and the last coordinate supply eigenvalues 0 and 7, so the bound is attained.
example : Fintype.card T.Eigenvalues = 2 := by
  have hg : ker (T ^ 2) ≠ ker (T ^ 3) := by
    let v : Fin 4 → ℚ := ![0, 0, 1, 0]
    have h₃ : v ∈ ker (T ^ 3) := by change A *ᵥ (A *ᵥ (A *ᵥ v)) = 0; decide +kernel
    have h₂ : v ∉ ker (T ^ 2) := by change A *ᵥ (A *ᵥ v) ≠ 0; decide +kernel
    intro e; exact h₂ (e ▸ h₃)
  have hu := card_eigenvalues_le_two_of_kernel_growth T (by simp) (by simpa using hg)
  have h₀ : T.HasEigenvalue 0 := by
    apply hasEigenvalue_of_hasEigenvector (x := ![1, 0, 0, 0])
    apply hasEigenvector_iff.mpr; rw [mem_eigenspace_iff]; constructor <;> decide +kernel
  have h₇ : T.HasEigenvalue 7 := by
    apply hasEigenvalue_of_hasEigenvector (x := ![0, 0, 0, 1])
    apply hasEigenvector_iff.mpr; rw [mem_eigenspace_iff]; constructor <;> decide +kernel
  have hl : 1 < Fintype.card T.Eigenvalues := Fintype.one_lt_card_iff.mpr
    ⟨⟨0, h₀⟩, ⟨7, h₇⟩, fun h => (by norm_num : (0 : ℚ) ≠ 7) (congrArg Subtype.val h)⟩
  omega

-- One step earlier is insufficient: diag(0, 1, 2) has three distinct eigenvalues. The bound
-- forces equality of its first and second kernels, even though its zeroth and first differ.
private abbrev D : Matrix (Fin 3) (Fin 3) ℚ := diagonal ![0, 1, 2]
private abbrev S : End ℚ (Fin 3 → ℚ) := D.mulVecLin

example : ker (S ^ 0) ≠ ker S ∧ ker S = ker (S ^ 2) := by
  have h (i : Fin 3) : S.HasEigenvalue (i.val : ℚ) := by
    apply hasEigenvalue_of_hasEigenvector (x := Pi.single i 1)
    apply hasEigenvector_iff.mpr; rw [mem_eigenspace_iff]
    fin_cases i <;> constructor <;> decide +kernel
  let f (i : Fin 3) : S.Eigenvalues := ⟨(i.val : ℚ), h i⟩
  have hf : Function.Injective f := by
    intro i j e
    have hval : (i.val : ℚ) = (j.val : ℚ) := congrArg Subtype.val e
    apply Fin.ext; exact_mod_cast hval
  have hc := Fintype.card_le_of_injective f hf
  refine ⟨?_, ?_⟩
  · intro e
    have hm : (Pi.single 0 (1 : ℚ) : Fin 3 → ℚ) ∈ ker S := by
      change D *ᵥ Pi.single 0 1 = 0; decide +kernel
    rw [← e] at hm
    change (Pi.single 0 (1 : ℚ) : Fin 3 → ℚ) = 0 at hm
    exact (by decide : (Pi.single 0 (1 : ℚ) : Fin 3 → ℚ) ≠ 0) hm
  · by_contra he
    have hb := card_eigenvalues_le_two_of_kernel_growth S (by simp) (by simpa using he)
    simp at hc; omega
