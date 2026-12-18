/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Eigenspace.AllGeneralizedEigenvectors
import Mathlib.LinearAlgebra.Prod
import Mathlib.Tactic.NormNum

open Module LinearMap Module.End

private abbrev V := ℚ × ℚ
private abbrev N : End ℚ V := (inl ℚ ℚ ℚ).comp (snd ℚ ℚ ℚ)
private abbrev J : End ℚ V := N + (2 : ℚ) • 1

private lemma eq_of_shift_nilpotent {T : End ℚ V} {a b : ℚ} (h : IsNilpotent (T - a • 1))
    (hb : T.HasEigenvalue b) : b = a := by
  have he : (T - a • LinearMap.id).HasEigenvalue (b - a) :=
    hasEigenvalue_sub_iff.mpr (by simpa using hb)
  exact sub_eq_zero.mp (isNilpotent_iff_eq_zero.mp (HasEigenvalue.isNilpotent_of_isNilpotent h he))

-- The two-dimensional Jordan block has a genuine length-two chain: N(0,1) is nonzero,
-- yet N² is zero. Recover the common scalar from the theorem, not from its choice of witness.
example : N ≠ 0 ∧ ∃ a : ℚ, IsNilpotent (J - a • 1) ∧ a = 2 := by
  have hN : N ^ 2 = 0 := by apply LinearMap.ext; intro x; rfl
  have hJ : J - (2 : ℚ) • 1 = N := add_sub_cancel_right ..
  have cover (x : V) (hx : x ≠ 0) : ∃ (a : ℚ) (k : ℕ), J.HasGenEigenvector a k x := by
    refine ⟨2, 2, mem_genEigenspace_nat.mpr ?_, hx⟩
    rw [hJ, hN, ker_zero]; trivial
  obtain ⟨a, ha⟩ := exists_isNilpotent_sub_smul_one_of_forall_hasGenEigenvector J cover
  have he : J.HasEigenvalue 2 := by
    apply hasEigenvalue_of_hasEigenvector (x := (1, 0))
    exact ⟨mem_eigenspace_iff.mpr (by norm_num [J, N]), by simp⟩
  refine ⟨fun h => ?_, a, ha, (eq_of_shift_nilpotent ha he).symm⟩
  have eq := DFunLike.congr_fun h ((0, 1) : V)
  norm_num [N] at eq

-- Having a basis of eigenvectors is not enough. The coordinate projection has eigenvalues
-- zero and one, so the theorem rules out coverage of all its nonzero vectors.
private abbrev P : End ℚ V := (inl ℚ ℚ ℚ).comp (fst ℚ ℚ ℚ)

example : ¬ (∀ v : V, v ≠ 0 → ∃ (a : ℚ) (k : ℕ), P.HasGenEigenvector a k v) := by
  intro cover
  obtain ⟨a, ha⟩ := exists_isNilpotent_sub_smul_one_of_forall_hasGenEigenvector P cover
  have h₀ : P.HasEigenvalue 0 := by
    apply hasEigenvalue_of_hasEigenvector (x := (0, 1))
    exact ⟨mem_eigenspace_iff.mpr (by simp [P]), by simp⟩
  have h₁ : P.HasEigenvalue 1 := by
    apply hasEigenvalue_of_hasEigenvector (x := (1, 0))
    exact ⟨mem_eigenspace_iff.mpr (by simp [P]), by simp⟩
  exact zero_ne_one ((eq_of_shift_nilpotent ha h₀).trans (eq_of_shift_nilpotent ha h₁).symm)

-- In dimension zero the hypothesis is vacuous; the theorem still produces a scalar.
example (T : End ℚ (Fin 0 → ℚ)) : ∃ a : ℚ, IsNilpotent (T - a • 1) :=
  exists_isNilpotent_sub_smul_one_of_forall_hasGenEigenvector T
    (fun x hx => (hx (Subsingleton.elim x 0)).elim)
