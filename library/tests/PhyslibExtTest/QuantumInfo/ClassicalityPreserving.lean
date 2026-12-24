/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.QuantumInfo.ClassicalityPreserving

noncomputable section
open Matrix PhyslibExt.QuantumInfo.ClassicalityPreserving
open scoped Matrix MatrixOrder ComplexOrder Kronecker
namespace PhyslibExtTest.QuantumInfo.ClassicalityPreserving

private abbrev Q := Fin 2
private abbrev O := Matrix Q Q ℂ
/-- Kraus pair for amplitude damping with survival amplitude 3/5. -/
private abbrev K : Q → O := ![!![1, 0; 0, 3 / 5], !![0, 4 / 5; 0, 0]]
private lemma complete : ∑ i, (K i)ᴴ * K i = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [K, Fin.sum_univ_two, Matrix.mul_apply,
      Matrix.one_apply, conjTranspose_apply, map_ofNat]
/-- The test channel. -/
private def damp := CPTPMap.of_kraus_CPTPMap K complete
private lemma damp_apply (X : O) : damp.map X = K 0 * X * (K 0)ᴴ + K 1 * X * (K 1)ᴴ := by
  change ∑ i, K i * X * (K i)ᴴ = _; rw [Fin.sum_univ_two]
/-- The sign of the second entry distinguishes the orthogonal X-basis kets. -/
private def plusMinus (s : Q) : Ket Q where
  vec := ![(Real.sqrt (1 / 2) : ℂ), (if s = 0 then 1 else - 1 : ℂ) * Real.sqrt (1 / 2)]
  normalized' := by
    fin_cases s <;> norm_num [Fin.sum_univ_two, Complex.norm_real, Real.norm_eq_abs,
      sq_abs, Real.sq_sqrt]
private lemma pm (s : Q) : (MState.pure (plusMinus s)).m=
    !![(1 / 2 : ℂ), if s = 0 then 1 / 2 else - 1 / 2; if s = 0 then 1 / 2 else - 1 / 2, 1 / 2] := by
  have sq : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  ext i j; fin_cases s <;> fin_cases i <;> fin_cases j <;>
    simp [MState.pure_apply, Ket.apply, plusMinus, neg_mul, mul_neg,
      ← _root_.mul_inv_rev, sq, one_div] <;> norm_num
private lemma out (s : Q) : (damp (MState.pure (plusMinus s))).m=
    !![41 / 50, if s = 0 then 3 / 10 else -3 / 10;
      if s = 0 then 3 / 10 else -3 / 10, 9 / 50] := by
  change damp.map (MState.pure (plusMinus s)).m = _; rw [pm, damp_apply]
  ext i j; fin_cases s <;> fin_cases i <;> fin_cases j <;>
    norm_num [K, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
      conjTranspose_apply, map_ofNat]
private lemma noncommute :
    ¬ Commute (damp (MState.pure (plusMinus 0))).m (damp (MState.pure (plusMinus 1))).m := by
  intro h; have e := congrFun₂ h.eq 0 1; rw [out, out] at e
  norm_num [Matrix.mul_apply, Fin.sum_univ_two] at e
private lemma nonunital : ¬ MatrixMap.Unital damp.map := by
  intro h; change damp.map 1 = 1 at h; rw [damp_apply] at h; have e := congrFun₂ h 0 0
  norm_num [K, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
    Matrix.one_apply, conjTranspose_apply, map_ofNat] at e

-- The noncommuting damped sign pair rules out any common output basis. The physical
-- classification then gives a failure witnessed with only a classical bit on Alice.
example : ∃ u : unitaryGroup Q ℂ, ClassicalOnBob (flaggedInput u) ∧
    ¬ ClassicalOnBob (((CPTPMap.id (dIn := Q)).prod damp) (flaggedInput u)) := by
  apply exists_flagged_failure damp nonunital
  rintro ⟨u, h⟩; let X i := (damp (MState.pure (plusMinus i))).m
  let B i := u.valᴴ * X i * u.val; have d (i) : (B i).IsDiag := h _
  have c : B 0 * B 1 = B 1 * B 0 := by
    rw [← (d 0).diagonal_diag, ← (d 1).diagonal_diag,
      diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 1; ext j; exact mul_comm _ _
  have eq := congrArg (fun T ↦ u.val * T * u.valᴴ) c
  have red (i j) : u.val * (B i * B j) * u.valᴴ = X i * X j := by
    let u1 : u.val * u.valᴴ = 1 := mem_unitaryGroup_iff.mp u.2
    simp only [B, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc u.val u.valᴴ, u1, Matrix.one_mul,
      ← Matrix.mul_assoc u.val u.valᴴ, u1, Matrix.one_mul, Matrix.mul_one]
  apply noncommute; exact (red 0 1).symm.trans (eq.trans (red 1 0))

/-- The computational dephasing projectors. -/
private abbrev D : Q → O := ![!![1, 0; 0, 0], !![0, 0; 0, 1]]
private lemma dcomplete : ∑ i, (D i)ᴴ * D i = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [D, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, conjTranspose_apply]
-- Dephasing fixes the identity, so it preserves classicality even for an unrelated Bob basis.
example {A : Type} [Fintype A] [DecidableEq A] [Nonempty A] (ρ : MState (A × Q))
    (hc : ClassicalOnBob ρ) :
    ClassicalOnBob (((CPTPMap.id (dIn := A)).prod (CPTPMap.of_kraus_CPTPMap D dcomplete)) ρ) := by
  apply (preserves_classical_iff _).2 _ A ρ hc
  left; change ∑ i, D i * 1 * (D i)ᴴ = 1
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [D, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, conjTranspose_apply]

private lemma uniform_matrix : (MState.uniform : MState Q).m = (1 / 2 : ℂ) • (1 : O) := by
  ext i j; change diagonal (fun k : Q ↦ ((ProbDistribution.uniform k : ℝ) : ℂ)) i j = _
  by_cases eq : i = j <;> simp [ProbDistribution.uniform_def, eq, one_div]
private lemma replace_one (σ : MState Q) :
    (CPTPMap.replacement (dIn := Q) σ).map 1 = (2 : ℂ) • σ.m := by
  let Λ := CPTPMap.replacement (dIn := Q) σ
  have half := uniform_matrix
  have eq := congrArg MState.m (CPTPMap.replacement_apply σ (MState.uniform : MState Q))
  change Λ.map MState.uniform.m = σ.m at eq; rw [half, map_smul] at eq
  change Λ.map 1 = _; rw [← eq, smul_smul]; norm_num
-- Complete depolarization and a reset both preserve classicality, but only the first is unital.
example : MatrixMap.Unital (CPTPMap.replacement (dIn := Q) (MState.uniform : MState Q)).map := by
  change _ = 1; rw [replace_one]; rw [uniform_matrix, smul_smul]; norm_num
example :
    ¬ MatrixMap.Unital (CPTPMap.replacement (dIn := Q) (MState.pure (Ket.basis (0 : Q)))).map ∧
    ∀ (A : Type) [Fintype A] [DecidableEq A] [Nonempty A] (ρ : MState (A × Q)), ClassicalOnBob ρ →
      ClassicalOnBob (((CPTPMap.id (dIn := A)).prod
        (CPTPMap.replacement (MState.pure (Ket.basis (0 : Q))))) ρ) := by
  constructor
  · intro h; change _ = 1 at h; rw [replace_one] at h; have a := congrFun₂ h 1 1
    norm_num [MState.pure_apply, Ket.basis, Ket.apply] at a
  · apply (preserves_classical_iff _).2; right; refine ⟨1, fun σ ↦ ?_⟩
    simp only [CPTPMap.replacement_apply, OneMemClass.coe_one, conjTranspose_one,
      Matrix.one_mul, Matrix.mul_one]
    intro i j ne; fin_cases i <;> fin_cases j <;> simp_all [MState.pure_apply, Ket.basis, Ket.apply]

end PhyslibExtTest.QuantumInfo.ClassicalityPreserving
