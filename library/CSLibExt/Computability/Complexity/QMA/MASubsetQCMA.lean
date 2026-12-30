/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.Complexity
public import CSLibExt.Computability.Complexity.Classes
public import CSLibExt.Computability.Complexity.QMA.QCMA
import CSLibExt.Computability.Complexity.PolyTime.Combinators
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.QMA.PolyTimeVerifierCircuit
import CSLibExt.Computability.Complexity.QMA.QCMASubsetQMA
import MathlibExt.Computability.TuringMachine.Composition

/-!
# MA ⊆ QCMA ⊆ QMA

The wanted statement is the chain `MA ⊆ QCMA ⊆ QMA` for `QCMAPromise`, with `MA` a class of
decision problems read as promise problems whose no-instances are the complement of the
yes-instances.
-/

@[expose] public section

namespace Cslib.QCMAWanted

open Cslib.Complexity.Classes
open Cslib.Complexity.Classes.QMA
open MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop

private theorem ma_subset_qcma {L : DecisionProblem} (hL : L ∈ MA) :
    QCMAPromise (langOf L) (langOf L)ᶜ := by
  obtain ⟨p, q, R, hR, hL⟩ := hL
  -- The witness register holds a witness in self-delimiting form, padded with zeros.
  have hR' : IsPolyTime fun t : List Bool × List Bool × List Bool =>
      R (t.1, firstFrame t.2.1, t.2.2) :=
    (PolyTime.pair PolyTime.fst (PolyTime.pair ((PolyTime.snd.comp PolyTime.fst).comp
      polyFirstFrame) (PolyTime.snd.comp PolyTime.snd))).comp hR
  obtain ⟨a, s, gates, hpoly, hs, hwf, hacc⟩ := exists_gates_of_isPolyTime hR' (2 * q + 1) p
  have hm : ∀ n, (2 * q + 1).eval n = 2 * q.eval n + 1 := fun n => by simp
  refine ⟨2 * q + 1, a, s, gates, hpoly, hs, hwf, fun x hx => ?_, fun x hx w hw => ?_⟩
  · obtain ⟨w, hwq, hw⟩ := (hL x).1 hx
    have hlen : (delimit w ++ List.replicate (2 * (q.eval x.length - w.length)) false).length =
        (2 * q + 1).eval x.length := by
      rw [List.length_append, length_delimit, List.length_replicate, hm]
      omega
    refine ⟨_, hlen, ?_⟩
    rw [hacc x _ hlen, le_div_iff₀ (by positivity)]
    simp only [firstFrame_delimit]
    have hw' : (2 * 2 ^ p.eval x.length : ℝ) ≤ 3 * (Set.ncard {r : Fin (p.eval x.length) → Bool |
      R (x, w, List.ofFn r) = true} : ℝ) := by exact_mod_cast hw
    linarith
  · have hx' : L x = false := by simpa [langOf] using hx
    have hlen : (firstFrame w).length ≤ q.eval x.length := by
      have := length_frames w
      rw [hw, hm] at this
      omega
    rw [hacc x w hw, div_le_iff₀ (by positivity)]
    have hw' : (3 * (Set.ncard {r : Fin (p.eval x.length) → Bool |
      R (x, firstFrame w, List.ofFn r) = true} : ℝ) : ℝ) ≤ 2 ^ p.eval x.length := by
      exact_mod_cast (hL x).2 hx' _ hlen
    linarith

/-- **MA ⊆ QCMA ⊆ QMA.** Every decision problem $L$ in MA, read as the promise problem whose
yes-instances are the bitstrings $L$ accepts and whose no-instances are those it rejects, is in
QCMA; and every promise problem in QCMA is in QMA.

The first inclusion simulates Arthur's polynomial-time predicate by a quantum circuit with fair
coins; the second has the verifier measure the witness register in the computational basis
before running the QCMA verifier.

Source: P. Wocjan, D. Janzing and T. Beth, "Two QCMA-complete problems", Quantum Information
and Computation 3(6) (2003), Introduction, first paragraph (numbering as in
arXiv:quant-ph/0305090v1); proof: D. Aharonov and T. Naveh, "Quantum NP - A Survey",
arXiv:quant-ph/0210077 (2002), Claim 1, for QCMA of languages (Definition 4 there). -/
theorem ma_subset_qcma_subset_qma_wanted :
    (∀ L ∈ MA, QCMAPromise (langOf L) (langOf L)ᶜ) ∧
    (∀ Yes No : Set (List Bool), QCMAPromise Yes No → QMAPromise Yes No) :=
  ⟨fun _ hL => ma_subset_qcma hL, fun _ _ h => h.qmaPromise⟩

end Cslib.QCMAWanted
