/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.QuantumInformation.QuditPauliPauliGroupToMatrixEqQuditPauli

/-!
# Tests for qubit Pauli operators as qudit Pauli operators

These examples use the matrix correspondence for one-qubit `X`, `Z`, and `Y = i XZ`,
all four phase exponents, and a two-qubit operator with both bit and phase flips.
They check supported entries and entries outside the shift support.

## References

* A. Ketkar, A. Klappenecker, S. Kumar and P. K. Sarvepalli, *Nonbinary stabilizer codes over
  finite fields*, IEEE Trans. Inform. Theory 52 (2006), 4892–4914, arXiv:quant-ph/0508070v2,
  Section II, the definitions of `X(a)` and `Z(b)`.
-/

open scoped Matrix

namespace CSLibExtTest.QuantumInformation.QuditPauliPauliGroupToMatrixEqQuditPauli

open Cslib.CodingTheory MathlibExt.QuantumInformation.QuditPauli
open MathlibExt.QuantumInformation.QuditPauliWanted

example : quditPauli 2 (fun _ : Fin 1 => (1 : ZMod 2)) (fun _ => 0)
    (fun _ => 1) (fun _ => 0) = 1 := by
  have h := congrArg (fun M => M (fun _ => 1) (fun _ => 0))
    (pauliGroup_toMatrix_eq_quditPauli 1 ⟨0, fun _ => 1, fun _ => 0⟩)
  simpa [PauliGroup.toMatrix, CSS.pauli, CSS.sign, dotProduct, ZMod.val_one_eq_one_mod,
    funext_iff, CharTwo.add_self_eq_zero] using h.symm

example : quditPauli 2 (fun _ : Fin 1 => (0 : ZMod 2)) (fun _ => 1)
    (fun _ => 1) (fun _ => 1) = -1 := by
  have h := congrArg (fun M => M (fun _ => 1) (fun _ => 1))
    (pauliGroup_toMatrix_eq_quditPauli 1 ⟨0, fun _ => 0, fun _ => 1⟩)
  simpa [PauliGroup.toMatrix, CSS.pauli, CSS.sign, dotProduct, ZMod.val_one_eq_one_mod,
    funext_iff, CharTwo.add_self_eq_zero] using h.symm

example : (Complex.I • quditPauli 2 (fun _ : Fin 1 => (1 : ZMod 2)) (fun _ => 1))
    (fun _ => 0) (fun _ => 1) = -Complex.I := by
  have h := congrArg (fun M => M (fun _ => 0) (fun _ => 1))
    (pauliGroup_toMatrix_eq_quditPauli 1 ⟨1, fun _ => 1, fun _ => 1⟩)
  simpa [PauliGroup.toMatrix, CSS.pauli, CSS.sign, dotProduct, ZMod.val_one_eq_one_mod,
    funext_iff, CharTwo.add_self_eq_zero] using h.symm

example : (Complex.I • quditPauli 2 (fun _ : Fin 1 => (1 : ZMod 2)) (fun _ => 1))
    (fun _ => 1) (fun _ => 0) = Complex.I := by
  have h := congrArg (fun M => M (fun _ => 1) (fun _ => 0))
    (pauliGroup_toMatrix_eq_quditPauli 1 ⟨1, fun _ => 1, fun _ => 1⟩)
  simpa [PauliGroup.toMatrix, CSS.pauli, CSS.sign, dotProduct, ZMod.val_one_eq_one_mod,
    funext_iff, CharTwo.add_self_eq_zero] using h.symm

example (k : ZMod 4) :
    (Complex.I ^ k.val • quditPauli 2 (fun _ : Fin 1 => (1 : ZMod 2)) (fun _ => 1))
      (fun _ => 0) (fun _ => 1) = -(Complex.I ^ k.val) := by
  have h := congrArg (fun M => M (fun _ => 0) (fun _ => 1))
    (pauliGroup_toMatrix_eq_quditPauli 1 ⟨k, fun _ => 1, fun _ => 1⟩)
  simpa [PauliGroup.toMatrix, CSS.pauli, CSS.sign, dotProduct, ZMod.val_one_eq_one_mod,
    funext_iff, CharTwo.add_self_eq_zero] using h.symm

example (k : ZMod 4) :
    (Complex.I ^ k.val • quditPauli 2 (fun _ : Fin 1 => (1 : ZMod 2)) (fun _ => 1))
      (fun _ => 1) (fun _ => 1) = 0 := by
  have h := congrArg (fun M => M (fun _ => 1) (fun _ => 1))
    (pauliGroup_toMatrix_eq_quditPauli 1 ⟨k, fun _ => 1, fun _ => 1⟩)
  simpa [PauliGroup.toMatrix, CSS.pauli, CSS.sign, dotProduct, ZMod.val_one_eq_one_mod,
    funext_iff, CharTwo.add_self_eq_zero] using h.symm

example (k : ZMod 4) :
    (Complex.I ^ k.val • quditPauli 2 (![1, 0] : Fin 2 → ZMod 2) ![1, 1])
      ![0, 1] ![1, 1] = Complex.I ^ k.val := by
  have h := congrArg (fun M => M ![0, 1] ![1, 1])
    (pauliGroup_toMatrix_eq_quditPauli 2 ⟨k, ![1, 0], ![1, 1]⟩)
  simpa [PauliGroup.toMatrix, CSS.pauli, CSS.sign, dotProduct, Fin.sum_univ_two,
    funext_iff, Fin.forall_fin_two, CharTwo.add_self_eq_zero] using h.symm

example (k : ZMod 4) :
    (Complex.I ^ k.val • quditPauli 2 (![1, 0] : Fin 2 → ZMod 2) ![1, 1])
      ![0, 0] ![1, 1] = 0 := by
  have h := congrArg (fun M => M ![0, 0] ![1, 1])
    (pauliGroup_toMatrix_eq_quditPauli 2 ⟨k, ![1, 0], ![1, 1]⟩)
  simpa [PauliGroup.toMatrix, CSS.pauli, CSS.sign, dotProduct, Fin.sum_univ_two,
    funext_iff, Fin.forall_fin_two, CharTwo.add_self_eq_zero] using h.symm

end CSLibExtTest.QuantumInformation.QuditPauliPauliGroupToMatrixEqQuditPauli
