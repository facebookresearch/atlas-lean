/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.JointAdjointResidualBound
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FinCases

namespace ContinuousLinearMap.JointResidualTests

open scoped InnerProduct ComplexConjugate
open InnerProductSpace

-- Constant one already works term by term; in particular it works for commuting normal operators.
example {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] [Fintype ι]
    (A : ι → E →L[ℂ] E) (hn : ∀ k, IsStarNormal (A k)) (x : E) (z : ι → ℂ) :
    jointResidualSq (fun k => (A k)†) (fun k => conj (z k)) x = jointResidualSq A z x :=
  (jointResidualSq_adjoint_sub A z x).2 hn

private abbrev V := EuclideanSpace ℂ (Fin 2)
private noncomputable abbrev e (i : Fin 2) : V := EuclideanSpace.single i 1
private noncomputable abbrev N : V →L[ℂ] V := rankOne ℂ (e 0) (e 1)
private noncomputable def pair : Fin 2 → V →L[ℂ] V := ![N, (2 : ℂ) • N†]

private theorem unit_actions : N (e 0) = 0 ∧ N (e 1) = e 0 ∧
    (N†) (e 0) = e 1 ∧ (N†) (e 1) = 0 := by
  simp [N, e, rankOne_apply, adjoint_rankOne, EuclideanSpace.inner_single_left]

-- The single Jordan block fails: e₀ has zero residual but nonzero adjoint residual.
example : ¬ ∃ C : ℝ, 1 ≤ C ∧ ∀ (x : V) (z : Fin 1 → ℂ),
    jointResidualSq (fun _ : Fin 1 => N†) (fun k => conj (z k)) x ≤
      C * jointResidualSq (fun _ : Fin 1 => N) z x := by
  rintro ⟨C, _, h⟩
  have hh := h (e 0) 0
  norm_num [jointResidualSq, unit_actions.1, unit_actions.2.2.1, e] at hh

-- Compare the weighted pair against the balanced pair (N,N*) at rescaled shifts.
private theorem twice_norm (T : V →L[ℂ] V) (x : V) (s : ℂ) :
    ‖(2 : ℂ) • T x - s • x‖ ^ 2 = 4 * ‖T x - (s / 2) • x‖ ^ 2 := by
  have he : (2 : ℂ) • (T x - (s / 2) • x) = (2 : ℂ) • T x - s • x := by
    rw [smul_sub, smul_smul, show (2 : ℂ) * (s / 2) = s by ring]
  rw [← he, norm_smul]; norm_num; ring

private theorem pair_bound (x : V) (z : Fin 2 → ℂ) :
    jointResidualSq (fun k => (pair k)†) (fun k => conj (z k)) x ≤
      4 * jointResidualSq pair z x := by
  have hb := (jointResidualSq_adjoint_sub (![N, N†] : Fin 2 → V →L[ℂ] V)
    (![z 0, z 1 / 2] : Fin 2 → ℂ) x).1
  simp only [jointResidualSq, Fin.sum_univ_two, pair, Matrix.cons_val_zero, Matrix.cons_val_one,
    adjoint_adjoint, map_smulₛₗ, smul_apply, map_div₀, map_ofNat] at hb ⊢
  rw [twice_norm, twice_norm]
  linarith [sq_nonneg ‖(N†) x - conj (z 0) • x‖, sq_nonneg ‖(N†) x - (z 1 / 2) • x‖]

-- The bound 4 is attained at e₁ and zero shifts; the pair does not commute.
example : (∀ x z, jointResidualSq (fun k => (pair k)†) (fun k => conj (z k)) x ≤
      4 * jointResidualSq pair z x) ∧
    jointResidualSq (fun k => (pair k)†) 0 (e 1) = 4 ∧ jointResidualSq pair 0 (e 1) = 1 ∧
    ¬ Commute (pair 0) (pair 1) := by
  obtain ⟨h0, h1, hd0, hd1⟩ := unit_actions
  refine ⟨pair_bound, ?_, ?_, ?_⟩
  · norm_num [jointResidualSq, Fin.sum_univ_two, pair, map_smulₛₗ, hd1, h1, norm_smul, e,
      EuclideanSpace.inner_single_left]
  · norm_num [jointResidualSq, Fin.sum_univ_two, pair, h1, hd1, norm_smul, e,
      EuclideanSpace.inner_single_left]
  · intro hc; have hh := congrArg (fun T : V →L[ℂ] V => T (e 0)) hc.eq
    simp [pair, h0, h1, e] at hh

-- They have no common eigenline: the two coordinate equations force the vector to be zero.
private theorem no_common {x : V} {z : Fin 2 → ℂ} (h : ∀ k, pair k x = z k • x) : x = 0 := by
  have eqn (k i : Fin 2) := congrArg (fun v : V => v i) (h k)
  have h₀ := eqn 0 0; have h₁ := eqn 1 0; have h₂ := eqn 1 1
  simp [pair, N, e, rankOne_apply, adjoint_rankOne, EuclideanSpace.inner_single_left] at h₀ h₁ h₂
  have hx : x 0 = 0 := by
    rcases h₁ with hz | hx
    · rw [hz] at h₂; simpa using h₂
    · exact hx
  ext i; fin_cases i <;> simp_all

-- The qualitative criterion also applies directly: its eigenline condition is vacuous here.
example : ∃ C : ℝ, 1 ≤ C ∧ ∀ x z, jointResidualSq (fun k => (pair k)†) (fun k => conj (z k)) x ≤
    C * jointResidualSq pair z x := by
  apply (common_eigenlines_iff_jointResidualSq_bound pair).mp
  intro x z hx k; rw [no_common hx]; simp

end ContinuousLinearMap.JointResidualTests
