/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.TwoSidedUnitary
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open Module LinearMap

noncomputable section

private abbrev E := EuclideanSpace ℝ (Fin 2)
private abbrev b := EuclideanSpace.basisFun (Fin 2) ℝ
private abbrev P : End ℝ E := (toSpanSingleton ℝ E (b 0)) ∘ₗ PiLp.projₗ 2 (fun _ : Fin 2 => ℝ) 0
private abbrev R := b.equiv b (Equiv.swap 0 1)
private abbrev Q : End ℝ E := P ∘ₗ R.toLinearMap

private lemma p₀ : P (b 0) = b 0 := by simp [P, b, EuclideanSpace.basisFun_apply]
private lemma p₁ : P (b 1) = 0 := by simp [P, b, EuclideanSpace.basisFun_apply]
private lemma q₀ : Q (b 0) = 0 := by
  change P (b.equiv b _ (b 0)) = 0
  rw [b.equiv_apply_basis, Equiv.swap_apply_left]; exact p₁
private lemma q₁ : Q (b 1) = b 0 := by
  change P (b.equiv b _ (b 1)) = b 0
  rw [b.equiv_apply_basis, Equiv.swap_apply_right]; exact p₀

-- The rank-deficient matrix units E₀₀ and E₀₁ have equal singular values but cannot be similar:
-- the former is not square-zero while the latter is.
example : P.singularValues = Q.singularValues ∧ P ^ 2 ≠ 0 ∧ Q ^ 2 = 0 := by
  refine ⟨Eq.symm ((singularValues_eq_iff_exists_unitary_comp Q P).mpr
    ⟨LinearIsometryEquiv.refl ℝ E, R, rfl⟩), ?_, ?_⟩
  · intro h
    have he := DFunLike.congr_fun h (b 0)
    change P (P (b 0)) = 0 at he
    rw [p₀, p₀] at he
    exact (b.toBasis.ne_zero 0) he
  · apply b.toBasis.ext; intro i; change Q (Q (b i)) = 0
    fin_cases i
    · exact (congrArg Q q₀).trans (map_zero Q)
    · exact (congrArg Q q₁).trans q₀

-- In the converse direction, equal singular values would make dilation by 2 a composition of
-- two complex isometries, contradicting its action on the unit vector 1.
example : ((2 : ℂ) • (1 : End ℂ ℂ)).singularValues ≠ (1 : End ℂ ℂ).singularValues := by
  intro h
  obtain ⟨U, V, he⟩ := (singularValues_eq_iff_exists_unitary_comp _ _).mp h
  have hn := congrArg (fun S : End ℂ ℂ => ‖S 1‖) he
  change ‖(2 : ℂ) * 1‖ = ‖U (V 1)‖ at hn
  norm_num [U.norm_map, V.norm_map] at hn

-- Empty singular-value lists also give the asserted equivalence in dimension zero.
example (T S : End ℂ (EuclideanSpace ℂ (Fin 0))) :
    ∃ U V : EuclideanSpace ℂ (Fin 0) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 0),
      T = U.toLinearMap ∘ₗ S ∘ₗ V.toLinearMap :=
  (singularValues_eq_iff_exists_unitary_comp T S).mp (congrArg _ (Subsingleton.elim T S))
