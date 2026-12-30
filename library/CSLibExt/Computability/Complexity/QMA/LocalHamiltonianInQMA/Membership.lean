/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.QMA.LocalHamiltonianInQMA.Thresholds
import CSLibExt.Computability.Complexity.QMA.LocalHamiltonianInQMA.PauliTestsPolyTime
import CSLibExt.Computability.Complexity.QMA.EnergyTest.PolyTime
import CSLibExt.Complexity.KeyTheorems.QMAErrorReduction

/-!
# The 2-local Hamiltonian problem is in QMA

The verifier for the 2-local Hamiltonian problem is generated in polynomial time
(`lhGates_polyTime`): decoding the input and building the list of weighted Pauli tests is
polynomial-time, the register layout is a polynomial-time function of the input length whose label
and weight registers have linearly many qubits, and the label-controlled energy test circuit is a
polynomial-time function of these data.

With this, the verifier satisfies the QMA promise with completeness
$c(n) = \frac12 + \frac{1}{16 (17 n + 3)(n + 1)}$ and soundness
$s(n) = \frac12 - \frac{1}{16 (17 n + 3)(n + 1)}$, separated by an inverse polynomial. Error
reduction by parallel repetition with $p = 2$ brings the completeness to at least $3/4$ and the
soundness to at most $1/4$, hence the 2-local Hamiltonian problem is in QMA with the standard
thresholds $2/3$ and $1/3$ (`localHam_qmaPromise`).

Sources: A. Y. Kitaev, A. H. Shen and M. N. Vyalyi, Classical and Quantum Computation, American
Mathematical Society, 2002, Sections 14.2 and 14.4; J. Kempe, A. Y. Kitaev and O. Regev, The
complexity of the local Hamiltonian problem, SIAM Journal on Computing 35 (2006), 1070-1097,
Section 1; C. Marriott and J. Watrous, Quantum Arthur-Merlin games, Computational Complexity 14
(2005), 122-152 (arXiv:cs/0506068), Section 3.
-/

@[expose] public section

namespace Cslib.Complexity.Classes.QMA.LocalHamiltonian

set_option autoImplicit false

open Cslib.Complexity.Classes Cslib.Complexity.Classes.QMA Cslib.Complexity.Classes.QMA.EnergyTest
open Cslib.Complexity.Classes.QMA.LocalHamiltonian.Preprocess
open Cslib.Complexity.PolynomialEncoding
open MetaMathlibExt MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.Complexity.KeyTheorems.QMAErrorReduction

/-- **The verifier is generated in polynomial time.** The map sending a bit string $x$ to the
gates of the verifier circuit for the 2-local Hamiltonian problem on input $x$ is polynomial-time
computable.

Source: derived here. -/
theorem lhGates_polyTime : LHGatesPolyTime := by
  have hN : PolyRaw (fun x : List Bool => x.length) := PolyRaw.length (α := Bool)
  have hT : PolyRaw lhPreTotal := PolyRaw.of_bits isPolyTime_lhPreTotal
  have hflag : PolyRaw (fun x : List Bool => (lhPreTotal x).1) := PolyRaw.comp hT PolyRaw.fst
  have hs : PolyRaw (fun d : Bool × ℕ × List PauliTest => d.2.2) :=
    PolyRaw.comp (f := fun d : Bool × ℕ × List PauliTest => d.2)
      (g := fun q : ℕ × List PauliTest => q.2) PolyRaw.snd PolyRaw.snd
  have hL : PolyRaw (fun x : List Bool => (lhPreTotal x).2.2) :=
    PolyRaw.comp (f := lhPreTotal) (g := fun d : Bool × ℕ × List PauliTest => d.2.2) hT hs
  have hKle : ∀ x : List Bool, indexBits x.length ≤
      (Polynomial.C 17 * Polynomial.X + Polynomial.C 3 : Polynomial ℕ).eval
        (bitEncode x).length := fun x => by
    have h1 := indexBits_le x.length
    have h2 := PolyRaw.length_le_encode_list x
    unfold labelBound at h1
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega
  have hRle : ∀ x : List Bool, weightBits x.length ≤
      (Polynomial.C 2 * Polynomial.X + Polynomial.C 7 : Polynomial ℕ).eval
        (bitEncode x).length := fun x => by
    have h2 := PolyRaw.length_le_encode_list x
    unfold weightBits
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega
  have hE := polyRaw_energyTestCircuit_of_le (polyRaw_regSize hN) (polyRaw_indexBits hN)
    (polyRaw_weightBits hN) (polyRaw_ancQubit hN) (polyRaw_flagQubit hN)
    (polyRaw_poolQubits hN PolyRaw.length_le_encode_list) hL _ _ hKle hRle
  have h := PolyRaw.ite hflag hE (PolyRaw.nil (β := QGate))
  exact (h.congr fun x => (lhGates_eq_lhData x).symm).isPolyTime

/-- **The 2-local Hamiltonian problem is in QMA.** The promise problem whose yes-instances are
the 2-local Hamiltonian instances with ground energy at most $a$ and whose no-instances are those
with ground energy at least $b$, where $b - a \ge 1/(T + 1)$ for $T$ terms, has a polynomial-time
generated quantum verifier with polynomial witness and ancilla registers that accepts some unit
witness with probability at least $2/3$ on every yes-instance and every unit witness with
probability at most $1/3$ on every no-instance.

Source: A. Y. Kitaev, A. H. Shen and M. N. Vyalyi, Classical and Quantum Computation, American
Mathematical Society, 2002, Section 14.4; J. Kempe, A. Y. Kitaev and O. Regev, The complexity of
the local Hamiltonian problem, SIAM Journal on Computing 35 (2006), 1070-1097, Section 1. -/
theorem localHam_qmaPromise : QMAPromise LocalHamYes LocalHamNo := by
  have h := qma_error_reduction_by_parallel_repetition LocalHamYes LocalHamNo
    (fun n => ((lhCompleteness n : ℚ) : ℝ)) (fun n => ((lhSoundness n : ℚ) : ℝ))
    (Polynomial.C 2) gapPoly witnessPoly ancillaPoly sizePoly lhGates lhCompleteness_polyTime
    lhSoundness_polyTime lhCompleteness_mem_Icc lhSoundness_mem_Icc gapPoly_pos
    (fun n => (lhCompleteness_sub_lhSoundness n).ge) lhGates_polyTime lhGates_length_le
    lhGates_wellFormed register_pos lhGates_complete lhGates_sound
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hP⟩ := h
  refine qmaPromise_iff_qmaPromiseWith.mpr
    (hP.mono subset_rfl subset_rfl (fun x _ => ?_) (fun x _ => ?_)) <;>
    simp only [Polynomial.eval_C] <;> norm_num

end Cslib.Complexity.Classes.QMA.LocalHamiltonian
