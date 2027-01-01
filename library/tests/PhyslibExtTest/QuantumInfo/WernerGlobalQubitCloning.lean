/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.QuantumInfo.WernerGlobalQubitCloning
import Mathlib.Tactic.NormNum

noncomputable section

open Matrix Complex Finset WernerCloning
open scoped Matrix Kronecker

namespace WernerGlobalQubitCloningExamples

/-- One-qubit computational words. -/
private abbrev W := Finset (Fin 1)

/-- Exhaust the two one-qubit words in a matrix product. -/
private lemma sum_one_qubit {A : Type*} [AddCommMonoid A] (f : W → A) :
    ∑ x, f x = f ∅ + f univ := by
  rw [show (univ : Finset W) = {∅,univ} by decide, Finset.sum_insert (by decide),
    Finset.sum_singleton]

/-- Output for a single computational zero sent to the one-to-two cloner. -/
private def output := (symmetricCloner 1 1).map (MState.pure (tensorPower 1 (Ket.basis 0))).m

-- The joint all-zero probability is 2/3, and the weight-one component has a coherence of 1/6.
-- Tracing out the second qubit, on the other hand, gives single-clone fidelity 5/6.
example : output (∅,∅) (∅,∅) = 2/3 ∧ output (∅,univ) (univ,∅) = 1/6 ∧
    (∑ j : W, output (∅,j) (∅,j)) = 5/6 := by
  unfold output; rw [symmetricCloner_on_copies]
  norm_num [Fintype.sum_prod_type, sum_one_qubit, Matrix.mul_apply, kronecker_apply,
    Matrix.one_apply, MState.pure_apply, tensorPower, Ket.basis, Ket.apply]

/-- A nonreal unit qubit, used to test the product amplitudes and a two-to-five cloner. -/
private def tilted : Ket Qubit := ⟨![(3/5 : ℂ)*I, 4/5], by
  norm_num [Fin.sum_univ_two, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.mul_re, Complex.mul_im]⟩

-- The word 1010 has two occurrences of each amplitude. We keep the complex amplitudes
-- rather than their moduli, so the phase is retained.
example : tensorPower 4 tilted ({0,2} : Finset (Fin 4)) = -(144/625 : ℂ) := by
  have hc : ({0,2} : Finset (Fin 4)).card = 2 := by decide
  norm_num [tensorPower, Ket.apply, tilted, hc, mul_pow, Complex.I_sq]

example : globalFidelity (symmetricCloner 2 3) tilted = 1/2 ∧
    worstFidelity (symmetricCloner 2 3) = 1/2 := by
  obtain ⟨_, hw, hs⟩ := optimal_global_cloning 2 5 (by decide)
  exact ⟨by convert hs tilted using 1; norm_num, by convert hw using 1; norm_num⟩

-- With no extra qubits, the channel passes every joint pure-copy test with probability one.
example (p : Ket Qubit) : globalFidelity (symmetricCloner 2 0) p = 1 := by
  have h := (optimal_global_cloning 2 2 le_rfl).2.2 p
  norm_num at h; exact h

/-- A biased machine that always emits the two-qubit all-zero word. -/
private def alwaysZero : CPTPMap W (W × W) := CPTPMap.replacement (MState.pure (Ket.basis (∅,∅)))

-- The optimum is a worst-case bound: an individual input can beat 2/3 for a biased channel.
example : globalFidelity alwaysZero (Ket.basis 0) = 1 ∧
    globalFidelity alwaysZero (Ket.basis 1) = 0 := by
  have fixed (p : Ket Qubit) : alwaysZero.map (MState.pure (tensorPower 1 p)).m =
      (MState.pure (Ket.basis (∅,∅) : Ket (W × W))).m :=
    congrArg MState.m (CPTPMap.replacement_apply _ (MState.pure (tensorPower 1 p)))
  simp only [globalFidelity, fixed]
  norm_num [Matrix.trace, Matrix.mul_apply, Fintype.sum_prod_type, sum_one_qubit,
    MState.pure_apply, Ket.prod, tensorPower, Ket.basis, Ket.apply]

end WernerGlobalQubitCloningExamples
