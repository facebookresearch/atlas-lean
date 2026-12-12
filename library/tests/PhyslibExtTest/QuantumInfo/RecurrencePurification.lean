/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.QuantumInfo.RecurrencePurification
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

noncomputable section

open RecurrencePurification Matrix Complex Real HermitianMat
open scoped Matrix ComplexOrder

namespace RecurrencePurificationExamples

private abbrev Q := Fin 2
private abbrev K := Q × Q
private def threeQuarters : Prob := ⟨3/4, by constructor <;> norm_num⟩

-- Explicit accepted density blocks: this uses the computational action on source and target,
-- independently of the scalar recurrence or any Bell-label update table.
private lemma entry (ρ σ : MState K) (a c : K) : (accepted ρ σ).mat a c =
    ∑ b : Q, ρ.m a c * σ.m ((b,b) - a) ((b,b) - c) := by
  let ω := CPTPMap.ofEquiv bilateralCNOT (ρ.prod σ)
  let B (b : Q) : HermitianMat K ℂ := ⟨ω.m.submatrix (fun a ↦ (a, (b,b))) (fun a ↦ (a, (b,b))),
    ω.Hermitian.submatrix _⟩
  change (∑ b, B b).mat a c = _
  rw [mat_finset_sum, Matrix.sum_apply]
  simp only [sub_eq_add_neg] <;> rfl

private def basisState (a : K) := MState.pure (Ket.basis a)

-- The target is certainly unequal for source 00 and target 01. With source 10 and target
-- 10, the bilateral CNOT sends the target to 00 and the source survives unchanged.
example : (accepted (basisState (0,0)) (basisState (0,1))).trace = 0 ∧
    (accepted (basisState (1,0)) (basisState (1,0))).mat = (basisState (1,0)).m := by
  constructor
  · change (accepted _ _).mat.trace.re = _
    simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, Fin.sum_univ_two, entry]
    norm_num [Fin.sum_univ_two, basisState,
      MState.pure_apply, Ket.basis, Ket.apply, Prod.sub_def, Prod.ext_iff]
  · ext ⟨a,b⟩ ⟨c,d⟩; rw [entry]; fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      norm_num [Fin.sum_univ_two, basisState, MState.pure_apply, Ket.basis, Ket.apply,
        Prod.sub_def, Prod.ext_iff]
    split_ifs with h <;> first | rfl | exact False.elim (h (by decide))

private lemma phi_entry (i j : K) : (MState.pure (Ket.MES Q)).m i j =
    (if i.1 = i.2 then 1 else 0) * (if j.1 = j.2 then 1 else 0) / 2 := by
  rcases i with ⟨a,b⟩; rcases j with ⟨c,d⟩
  rw [MState.pure_apply]; simp [Ket.MES, Ket.apply, apply_ite]
  split_ifs <;> simp_all [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt]

private lemma input_entry (a b : K) : (symmetricPair threeQuarters).m a b =
    (3/4 : ℂ) * (MState.pure (Ket.MES Q)).m a b +
    (1/12 : ℂ) * ((if a = b then 1 else 0) - (MState.pure (Ket.MES Q)).m a b) := by
  change (((3/4 : ℝ) • (MState.pure (Ket.MES Q)).m + ((1-3/4)/3 : ℝ) •
    ((1 : Matrix K K ℂ) - (MState.pure (Ket.MES Q)).m)) a b) = _
  norm_num [Matrix.smul_apply, Complex.real_smul, Matrix.one_apply]

-- At F=3/4 the round accepts with probability 13/18 and has conditional fidelity 41/52.
-- The retained 00,11 coherence is 4/13 before re-symmetrization, not the Bell fidelity.
example : let W := symmetricPair threeQuarters
    (accepted W W).trace = 13/18 ∧ ∃ h : 0 < (accepted W W).trace,
      (bellFidelity (retained W W h) : ℝ) = 41/52 ∧ (retained W W h).m (0,0) (1,1) = 4/13 := by
  intro W
  obtain ⟨ha, h, hf⟩ := one_round threeQuarters
  norm_num [threeQuarters] at ha hf
  refine ⟨ha, h, hf, ?_⟩
  change ((accepted W W).trace⁻¹ • (accepted W W).mat) (0,0) (1,1) = _
  rw [Matrix.smul_apply, Complex.real_smul]
  change (accepted W W).trace = _ at ha
  rw [ha, entry]; dsimp only [W]; simp only [Fin.sum_univ_two, input_entry, phi_entry]
  norm_num [Prod.sub_def, Prod.ext_iff, map_ofNat]

-- The threshold itself is a fixed point, rather than a case of strict improvement.
example : let f : Prob := ⟨1/2, by constructor <;> norm_num⟩
    (bellFidelity (step (symmetricPair f)) : ℝ) = 1/2 := by
  intro f; unfold step; rw [resymmetrize_fidelity]
  obtain ⟨_, h, hf⟩ := one_round f; convert hf using 1; norm_num [f]

end RecurrencePurificationExamples
