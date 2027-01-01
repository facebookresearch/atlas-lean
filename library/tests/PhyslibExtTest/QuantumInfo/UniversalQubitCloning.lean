/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.QuantumInfo.UniversalQubitCloning
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open CPTPMap Matrix Complex
open scoped Matrix

noncomputable section
namespace UniversalCloningExamples

private abbrev Q := Fin 2
private def zeroKet := Ket.basis (0 : Q)

-- The symmetric channel retains coherence between |01⟩ and |10⟩ on input |0⟩, even though
-- both single-copy outputs are diagonal. This tests the joint channel, not only its marginals.
example :
    let R := symmetricQubitCloner (MState.pure zeroKet)
    R.m (0,0) (0,0) = 2/3 ∧ R.m (0,1) (1,0) = 1/6 ∧ R.m (1,1) (1,1) = 0 := by
  dsimp only
  let V (j : Q) := Matrix.of fun (p : Q × Q) (i : Q) ↦
    (if p.1 = i ∧ p.2 = j then 1 else 0 : ℂ) + (if p.2 = i ∧ p.1 = j then 1 else 0)
  let S := (1/6 : ℂ) • ∑ j, V j * (MState.pure zeroKet).m * (V j)ᴴ
  change S (0,0) (0,0) = _ ∧ S (0,1) (1,0) = _ ∧ S (1,1) (1,1) = _
  norm_num [S, V, Matrix.mul_apply, Fin.sum_univ_two, zeroKet, MState.pure_apply,
    Ket.basis, Ket.apply, Matrix.smul_apply, smul_eq_mul]

-- A Y eigenstate has an imaginary coherence. Both clones shrink it from −i/2 to −i/3.
private def plusY : Ket Q :=
  ⟨![(1+I)/2, (-1+I)/2], by norm_num [Fin.sum_univ_two, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply]⟩

example : let R := symmetricQubitCloner (MState.pure plusY)
    R.traceLeft.m 0 1 = -I/3 ∧ R.traceRight.m 0 1 = -I/3 := by
  obtain ⟨h, same⟩ := symmetricQubitCloner_spec.1 (MState.pure plusY)
  have e : (symmetricQubitCloner (MState.pure plusY)).traceLeft.m 0 1 = -I/3 := by
    rw [h]
    norm_num [plusY, MState.pure_apply, Ket.apply, Matrix.one_apply, Complex.ext_iff, map_ofNat]
  exact ⟨e, same ▸ e⟩

-- The bound is on a simultaneous guarantee, not an upper bound for every input.
-- A channel ignoring its input and preparing |00⟩ has local fidelities one on |0⟩ and zero on |1⟩.
private def fixed : CPTPMap Q (Q × Q) :=
  CPTPMap.replacement ((MState.pure zeroKet).prod (MState.pure zeroKet))

example : ∀ i : Q, let P := MState.pure (Ket.basis i)
    (fixed P).traceLeft.exp_val P.M = (if i=0 then 1 else 0) ∧
    (fixed P).traceRight.exp_val P.M = (if i=0 then 1 else 0) := by
  intro i; dsimp only
  simp only [fixed, CPTPMap.replacement_apply, MState.traceLeft_prod_eq, MState.traceRight_prod_eq,
    and_self]
  rw [MState.exp_val, HermitianMat.inner_eq_re_trace]
  change (((MState.pure zeroKet).m * (MState.pure (Ket.basis i)).m).trace).re = _
  fin_cases i <;> norm_num [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, MState.pure_apply,
    zeroKet, Ket.basis, Ket.apply]

end UniversalCloningExamples
