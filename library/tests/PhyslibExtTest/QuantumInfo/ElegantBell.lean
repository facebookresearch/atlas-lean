/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.QuantumInfo.ElegantBell
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

noncomputable section

open ElegantBell Matrix PauliMatrix HermitianMat Real
open scoped Matrix

namespace ElegantBellExamples

private abbrev Q := Fin 2
private abbrev Pair := Q × Q
private def bell := MState.pure (Ket.MES Q)

-- Add white noise with visibility p; the endpoints p=0 and p=1 are allowed.
private def noisy (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) : MState Pair where
  M := p • bell.M + ((1-p)/4) • 1
  nonneg := add_nonneg (smul_nonneg hp bell.nonneg)
    (smul_nonneg (by linarith : 0 ≤ (1-p)/4) zero_le_one)
  tr := by
    rw [HermitianMat.trace_add, HermitianMat.trace_smul, HermitianMat.trace_smul, bell.tr,
      HermitianMat.trace_one]; norm_num

private lemma alice_trace (i : Fin 3) : (alicePauli i).trace = 0 := by
  rw [HermitianMat.trace_eq_re_trace]
  change (pauliMatrix (.inr (![2,0,1] i))).trace.re = 0
  fin_cases i <;> norm_num [pauliMatrix, Matrix.trace, Fin.sum_univ_two]

private def noisyScore (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) :=
  expression fun i j ↦ (noisy p hp hp').exp_val ((alicePauli i).kronecker (bobTetrahedron j))

-- White noise contributes no Pauli correlations. The sharp settings violate the local bound
-- exactly above visibility √3/2, while attaining that bound at equality.
example (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    noisyScore p hp hp' = 4 * √3 * p ∧ (6 < noisyScore p hp hp' ↔ √3/2 < p) := by
  have hv (i : Fin 3) (j : Fin 4) :
      (noisy p hp hp').exp_val ((alicePauli i).kronecker (bobTetrahedron j)) =
        p * bell.exp_val ((alicePauli i).kronecker (bobTetrahedron j)) := by
    change inner ℝ (p • bell.M + ((1-p)/4) • 1) _ = _
    rw [HermitianMat.inner_add_left, HermitianMat.inner_smul_left, HermitianMat.inner_smul_left,
      HermitianMat.one_inner, HermitianMat.trace_kronecker, alice_trace, zero_mul, mul_zero,
      add_zero]; rfl
  have hs : noisyScore p hp hp' = 4 * √3 * p := by
    unfold noisyScore expression; simp_rw [hv]
    have hc := quantum_maximum.2.2.2
    change ∀ i j, bell.exp_val ((alicePauli i).kronecker (bobTetrahedron j)) = _ at hc
    simp_rw [hc]; norm_num
    have hroot := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    have hpos : 0 < √3 := by positivity
    field_simp; linear_combination -4*p*hroot
  refine ⟨hs, ?_⟩; rw [hs]
  have hroot := Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hpos : 0 < √3 := by positivity
  have hbase : 6 = 4*√3*(√3/2) := by nlinarith
  conv_lhs => lhs; rw [hbase]
  exact mul_lt_mul_iff_right₀ (by positivity)

-- The bound applies to bounded self-adjoint involutions evaluated in a unit vector state on
-- an arbitrary complex Hilbert space. Only cross-party commutativity enters, not commutativity
-- among Alice's settings.
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (x : E) (hx : ‖x‖ = 1) (a : Fin 3 → E →L[ℂ] E) (b : Fin 4 → E →L[ℂ] E)
    (ha : ∀ i, IsSelfAdjoint (a i) ∧ a i * a i = 1)
    (hb : ∀ j, IsSelfAdjoint (b j) ∧ b j * b j = 1) (hc : ∀ i j, Commute (a i) (b j)) :
    expression (fun i j ↦ (inner ℂ x (a i (b j x))).re) ≤ 4 * √3 := by
  let ω : (E →L[ℂ] E) →ₗ[ℝ] ℝ := {
    toFun T := (inner ℂ x (T x)).re
    map_add' A B := by simp
    map_smul' r T := by simp }
  apply quantum_bound ω _ _ a b ha hb hc
  · change (inner ℂ x x).re = 1; simp [inner_self_eq_norm_sq_to_K, hx]
  · intro T; change 0 ≤ (inner ℂ x ((ContinuousLinearMap.adjoint T) (T x))).re
    rw [ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
    exact_mod_cast (sq_nonneg ‖T x‖)

end ElegantBellExamples
