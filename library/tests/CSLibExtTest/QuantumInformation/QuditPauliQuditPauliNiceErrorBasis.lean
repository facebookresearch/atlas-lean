/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.QuantumInformation.QuditPauliQuditPauliNiceErrorBasis
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Tests for the qudit Pauli nice error basis

The examples apply
`MathlibExt.QuantumInformation.QuditPauliWanted.qudit_pauli_nice_error_basis` to two qutrits.
They check unitarity, identity, multiplication with a nontrivial phase, orthogonality for
distinct shifts and distinct clocks, independence, and the representation of arbitrary matrices.

## References

* A. Ketkar, A. Klappenecker, S. Kumar and P. K. Sarvepalli, *Nonbinary stabilizer codes over
  finite fields*, IEEE Trans. Inform. Theory 52 (2006), 4892–4914, arXiv:quant-ph/0508070v2,
  Section II, the definitions of `X(a)` and `Z(b)`, Lemma 1 with eq. (1), Lemma 3 and Corollary 4.
-/

open scoped Matrix

namespace CSLibExtTest.QuantumInformation.QuditPauliQuditPauliNiceErrorBasis

open MathlibExt.QuantumInformation.QuditPauli
open MathlibExt.QuantumInformation.QuditPauliWanted

example : quditPauli 3 (1 : Fin 2 → ZMod 3) 1 ∈ Matrix.unitaryGroup (Fin 2 → ZMod 3) ℂ :=
  (qudit_pauli_nice_error_basis 3 (ZMod 3) 2).1 1 1

example : quditPauli 3 (0 : Fin 2 → ZMod 3) 0 = 1 :=
  (qudit_pauli_nice_error_basis 3 (ZMod 3) 2).2.1

example : quditPauli 3 (0 : Fin 2 → ZMod 3) 1 * quditPauli 3 1 0 =
    omega 3 ^ 2 • quditPauli 3 (1 : Fin 2 → ZMod 3) 1 := by
  have h := (qudit_pauli_nice_error_basis 3 (ZMod 3) 2).2.2.1 0 1 1 0
  have hv : (2 : ZMod 3).val = 2 := by decide
  simpa [dotProduct, Fin.sum_univ_two, hv] using h

example : omega 3 ^ 2 ≠ 1 := by
  have h := Complex.isPrimitiveRoot_exp 3 (by decide)
  change (Complex.exp (2 * Real.pi * Complex.I / 3)) ^ 2 ≠ 1
  exact fun h2 => by
    have := (h.pow_eq_one_iff_dvd 2).mp h2
    norm_num at this

example : ((quditPauli 3 (0 : Fin 2 → ZMod 3) 1)ᴴ * quditPauli 3 1 1).trace = 0 := by
  apply (qudit_pauli_nice_error_basis 3 (ZMod 3) 2).2.2.2.1
  decide

example : ((quditPauli 3 (1 : Fin 2 → ZMod 3) 0)ᴴ * quditPauli 3 1 1).trace = 0 := by
  apply (qudit_pauli_nice_error_basis 3 (ZMod 3) 2).2.2.2.1
  decide

example : Function.Injective
    (fun ab : (Fin 2 → ZMod 3) × (Fin 2 → ZMod 3) => quditPauli 3 ab.1 ab.2) :=
  (qudit_pauli_nice_error_basis 3 (ZMod 3) 2).2.2.2.2.1.injective

example (M : Matrix (Fin 2 → ZMod 3) (Fin 2 → ZMod 3) ℂ) :
    ∃ c : ((Fin 2 → ZMod 3) × (Fin 2 → ZMod 3)) → ℂ,
      M = ∑ ab, c ab • quditPauli 3 ab.1 ab.2 := by
  classical
  have h := (qudit_pauli_nice_error_basis 3 (ZMod 3) 2).2.2.2.2.2
  have hm : M ∈ Submodule.span ℂ
      (Set.range fun ab : (Fin 2 → ZMod 3) × (Fin 2 → ZMod 3) => quditPauli 3 ab.1 ab.2) := by
    rw [h]
    trivial
  simpa only [eq_comm] using (Submodule.mem_span_range_iff_exists_fun ℂ).mp hm

end CSLibExtTest.QuantumInformation.QuditPauliQuditPauliNiceErrorBasis
