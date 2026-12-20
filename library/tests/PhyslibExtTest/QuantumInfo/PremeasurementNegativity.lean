/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.QuantumInfo.PremeasurementNegativity

noncomputable section
open Matrix PhyslibExt.QuantumInfo.PremeasurementNegativity
open scoped Matrix Kronecker
namespace PhyslibExtTest.QuantumInfo.PremeasurementNegativity

private abbrev bell := MState.pure (Ket.MES Qubit)
private abbrev col (u : unitaryGroup Qubit ℂ) (i : Qubit) : Matrix Qubit Unit ℂ :=
  of fun a _ ↦ star (u.val a i)
private lemma col_iso (u : unitaryGroup Qubit ℂ) (i : Qubit) :
    @Matrix.Isometry _ Unit ℂ _ (fun a b ↦ Classical.propDecidable (a = b)) _ _ (col u i) := by
  let _ : DecidableEq Unit := fun a b ↦ Classical.propDecidable (a = b)
  ext a b
  cases a
  cases b
  rw [Matrix.one_apply_eq]
  change ∑ j, star (star (u.val j i)) * star (u.val j i) = 1
  have e := congrFun₂ (mem_unitaryGroup_iff'.mp u.2) i i
  change (∑ j, star (u.val j i) * u.val j i) = (1 : Matrix Qubit Qubit ℂ) i i at e
  simpa only [star_star, mul_comm, Matrix.one_apply_eq] using e
private lemma bell_entry (i j a b : Qubit) :
    bell.m (i, a) (j, b) = if i = a ∧ j = b then 1 / 2 else 0 := by
  change (Ket.MES Qubit).vec (i, a) * star ((Ket.MES Qubit).vec (j, b)) = _
  by_cases h : i = a <;> by_cases k : j = b <;> simp [Ket.MES, h, k, Qubit, RCLike.star_def]
  rw [← mul_inv, ← Complex.ofReal_mul]; norm_num [Real.mul_self_sqrt]
private lemma bell_block (u : unitaryGroup Qubit ℂ) :
    ((bell.uConj (star (unitary_kron u (1 : unitaryGroup Qubit ℂ)))).m.submatrix
      (Prod.mk (0:Qubit)) (Prod.mk (1:Qubit)))=
        col u 0 * ((1 / 2 : ℂ) • (1 : Matrix Unit Unit ℂ)) * (col u 1)ᴴ := by
  ext a b; let L := unitary_kron u (1 : unitaryGroup Qubit ℂ)
  change (L.valᴴ * bell.m * L.valᴴᴴ) (0, a) (1, b) = _
  rw [conjTranspose_conjTranspose]; simp only [Matrix.mul_apply, Fintype.sum_prod_type,
    L, unitary_kron_apply, conjTranspose_apply, bell_entry]
  fin_cases a <;> fin_cases b <;> simp [col, ite_and, Matrix.one_apply, RCLike.star_def]

-- This is a lower bound as well as an attained value: the answer is independent of the
-- chosen measurement basis, not just a calculation in the computational basis.
example (u : unitaryGroup Qubit ℂ) : apparatusNegativity bell u = 1 / 2 := by
  rw [(basis_identity bell u).2, bell_block, Matrix.traceNorm_isometry_right (col_iso u 1),
    Matrix.traceNorm_isometry_left (col_iso u 0), Matrix.traceNorm_smul]
  have tr : (1 : Matrix Unit Unit ℂ).traceNorm = 1 := by simp [Matrix.traceNorm]
  norm_num [tr]

-- A product with any Bob state and diagonal Alice has zero minimum, even for mixed Bob.
example {B : Type} [Fintype B] [DecidableEq B] (p : ProbDistribution Qubit) (τ : MState B) :
    apparatusNegativity ((MState.ofClassical p).prod τ) 1 = 0 := by
  let ρ := (MState.ofClassical p).prod τ
  rw [(basis_identity ρ 1).2, unitary_kron_one_one, star_one, Matrix.traceNorm_zero_iff]
  ext a b
  change ((1 : Matrix (Qubit × B) (Qubit × B) ℂ) * ρ.m
     * (1 : Matrix (Qubit × B) (Qubit × B) ℂ)ᴴ) (0, a) (1, b) = 0
  rw [conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
  change (diagonal (fun i ↦ (p i : ℂ)) 0 1) * τ.m a b = 0
  simp

end PhyslibExtTest.QuantumInfo.PremeasurementNegativity
