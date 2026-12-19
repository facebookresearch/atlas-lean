/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.O3UnitChainsNoWaitWeightedCompletionMemNP
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation

/-!
# NO-WAIT OPEN SHOP `O3|p_ij=1;chains;no-wait|Σw_iC_i` NP membership tests

The tests extract the polynomial-time verifier provided by
`o3UnitChainsNoWaitWeightedCompletion_mem_NP` and check its behavior on accepted instances
(including the empty job list, zero weights, and a two-job chain), rejected well-formed instances,
malformed instances (duplicate arc, branching out-degree, branching in-degree, cycle, out-of-range
arc), and a truncated bit string.
-/

namespace CSLibExtTest.Complexity.NPComplete.O3UnitChainsNoWaitWeightedCompletionMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete
open MetaMathlibExt.Complexity.NPComplete.F3UnitChainsWeightedCompletion
  (F3UnitChainsWeightedCompletionInstance WellFormed)
open MetaMathlibExt.Complexity.NPComplete.O3UnitChainsNoWaitWeightedCompletion

/-- Arcs that go strictly upward are acyclic. -/
private theorem acyclic_of_increasing (chains : List (ℕ × ℕ)) (h : ∀ a ∈ chains, a.1 < a.2)
    (i : ℕ) : ¬ Relation.TransGen (fun u v => (u, v) ∈ chains) i i := by
  intro hc
  have key : ∀ a b, Relation.TransGen (fun u v => (u, v) ∈ chains) a b → a < b := by
    intro a b hab
    induction hab with
    | single h' => exact h _ h'
    | tail _ hbc ih => exact ih.trans (h _ hbc)
  exact lt_irrefl _ (key _ _ hc)

/-- Empty instance: zero jobs, no arcs, bound `0`. -/
private abbrev emptyInst : F3UnitChainsWeightedCompletionInstance := ([], [], 0)

private theorem emptyInst_accepted :
    o3UnitChainsNoWaitWeightedCompletionDec (bitEncode emptyInst) = true := by
  have hw : WellFormed emptyInst :=
    ⟨List.nodup_nil, by simp, by simp, by simp, acyclic_of_increasing _ (by simp)⟩
  have hf : O3UnitChainsNoWaitWeightedCompletionFeasible emptyInst :=
    ⟨Fin.elim0, fun _ => Fin.elim0,
      ⟨⟨fun _ j => j.elim0, fun j => j.elim0, fun i => i.elim0⟩, fun _ j => j.elim0⟩, by simp⟩
  simp [o3UnitChainsNoWaitWeightedCompletionDec, bitDecode_bitEncode, hw, hf]

/-- Zero-weight two-job chain with bound `0`. -/
private abbrev zeroWeightChain : F3UnitChainsWeightedCompletionInstance := ([0, 0], [(0, 1)], 0)

private theorem zeroWeightChain_accepted :
    o3UnitChainsNoWaitWeightedCompletionDec (bitEncode zeroWeightChain) = true := by
  have hw : WellFormed zeroWeightChain :=
    ⟨by decide, by decide, by decide, by decide, acyclic_of_increasing _ (by decide)⟩
  have hf : O3UnitChainsNoWaitWeightedCompletionFeasible zeroWeightChain := by
    refine ⟨![0, 3], ![![0, 3], ![1, 4], ![2, 5]], ⟨?_, by decide⟩, by decide⟩
    unfold UnitOpenShopOutTreeMaxLateness.IsUnitOpenShopSchedule
      UnitFlowShopPrecedenceMakespan.Prec
    decide
  simp [o3UnitChainsNoWaitWeightedCompletionDec, bitDecode_bitEncode, hw, hf]

/-- Two jobs with chain `0 → 1` and weights `[1, 2]`: optimal total weighted completion time is
`1 * 3 + 2 * 6 = 15`. -/
private abbrev chainAccepted : F3UnitChainsWeightedCompletionInstance := ([1, 2], [(0, 1)], 15)

private theorem chainAccepted_accepted :
    o3UnitChainsNoWaitWeightedCompletionDec (bitEncode chainAccepted) = true := by
  have hw : WellFormed chainAccepted :=
    ⟨by decide, by decide, by decide, by decide, acyclic_of_increasing _ (by decide)⟩
  have hf : O3UnitChainsNoWaitWeightedCompletionFeasible chainAccepted := by
    refine ⟨![0, 3], ![![0, 3], ![1, 4], ![2, 5]], ⟨?_, by decide⟩, by decide⟩
    unfold UnitOpenShopOutTreeMaxLateness.IsUnitOpenShopSchedule
      UnitFlowShopPrecedenceMakespan.Prec
    decide
  simp [o3UnitChainsNoWaitWeightedCompletionDec, bitDecode_bitEncode, hw, hf]

/-- Two jobs with chain `0 → 1` and weights `[1, 1]` cannot finish within total `6`. -/
private abbrev chainRejected : F3UnitChainsWeightedCompletionInstance := ([1, 1], [(0, 1)], 6)

private theorem chainRejected_rejected :
    o3UnitChainsNoWaitWeightedCompletionDec (bitEncode chainRejected) = false := by
  have hf : ¬ O3UnitChainsNoWaitWeightedCompletionFeasible chainRejected := by
    rintro ⟨S, σ, ⟨hS, hw⟩, hc⟩
    have hp : ∀ k k' : Fin 3, σ k ⟨0, by decide⟩ + 1 ≤ σ k' ⟨1, by decide⟩ := fun k k' =>
      hS.2.2 ⟨0, by decide⟩ ⟨1, by decide⟩ (by simp [UnitFlowShopPrecedenceMakespan.Prec]) k k'
    have hj : Function.Injective fun k => σ k ⟨0, by decide⟩ := hS.2.1 ⟨0, by decide⟩
    have h01 : σ 0 ⟨0, by decide⟩ ≠ σ 1 ⟨0, by decide⟩ := hj.ne (by decide)
    have h02 : σ 0 ⟨0, by decide⟩ ≠ σ 2 ⟨0, by decide⟩ := hj.ne (by decide)
    have h12 : σ 1 ⟨0, by decide⟩ ≠ σ 2 ⟨0, by decide⟩ := hj.ne (by decide)
    have p0 := hp 0 0; have p1 := hp 1 0; have p2 := hp 2 0
    have w0 := hw 0 ⟨0, by decide⟩; have w1 := hw 1 ⟨0, by decide⟩
    have w2 := hw 2 ⟨0, by decide⟩; have w3 := hw 0 ⟨1, by decide⟩
    simp [Fin.sum_univ_succ] at h01 h02 h12 p0 p1 p2 w0 w1 w2 w3 hc
    omega
  simp [o3UnitChainsNoWaitWeightedCompletionDec, bitDecode_bitEncode, hf]

/-- Duplicate arc makes an instance malformed. -/
private abbrev dupArc : F3UnitChainsWeightedCompletionInstance := ([1, 1], [(0, 1), (0, 1)], 100)

private theorem dupArc_rejected :
    o3UnitChainsNoWaitWeightedCompletionDec (bitEncode dupArc) = false := by
  have hw : ¬ WellFormed dupArc := fun h => by
    have : ([(0, 1), (0, 1)] : List (ℕ × ℕ)).Nodup := h.1
    exact absurd this (by decide)
  simp [o3UnitChainsNoWaitWeightedCompletionDec, bitDecode_bitEncode, hw]

/-- Two successors of job `0` violate the chain condition. -/
private abbrev branchOut : F3UnitChainsWeightedCompletionInstance :=
  ([1, 1, 1], [(0, 1), (0, 2)], 100)

private theorem branchOut_rejected :
    o3UnitChainsNoWaitWeightedCompletionDec (bitEncode branchOut) = false := by
  have hw : ¬ WellFormed branchOut := fun h => by
    have heq := h.2.2.1 (0, 1) (by simp) (0, 2) (by simp) rfl
    exact absurd heq (by decide)
  simp [o3UnitChainsNoWaitWeightedCompletionDec, bitDecode_bitEncode, hw]

/-- Two predecessors of job `2` violate the chain condition. -/
private abbrev branchIn : F3UnitChainsWeightedCompletionInstance :=
  ([1, 1, 1], [(0, 2), (1, 2)], 100)

private theorem branchIn_rejected :
    o3UnitChainsNoWaitWeightedCompletionDec (bitEncode branchIn) = false := by
  have hw : ¬ WellFormed branchIn := fun h => by
    have heq := h.2.2.2.1 (0, 2) (by simp) (1, 2) (by simp) rfl
    exact absurd heq (by decide)
  simp [o3UnitChainsNoWaitWeightedCompletionDec, bitDecode_bitEncode, hw]

/-- A 2-cycle makes an instance malformed. -/
private abbrev twoCycle : F3UnitChainsWeightedCompletionInstance :=
  ([1, 1], [(0, 1), (1, 0)], 100)

private theorem twoCycle_rejected :
    o3UnitChainsNoWaitWeightedCompletionDec (bitEncode twoCycle) = false := by
  have hw : ¬ WellFormed twoCycle := fun h =>
    h.2.2.2.2 0 (Relation.TransGen.tail (b := 1) (Relation.TransGen.single (by simp)) (by simp))
  simp [o3UnitChainsNoWaitWeightedCompletionDec, bitDecode_bitEncode, hw]

/-- An out-of-range arc makes an instance malformed. -/
private abbrev outOfRangeArc : F3UnitChainsWeightedCompletionInstance := ([1], [(0, 5)], 100)

private theorem outOfRangeArc_rejected :
    o3UnitChainsNoWaitWeightedCompletionDec (bitEncode outOfRangeArc) = false := by
  have hw : ¬ WellFormed outOfRangeArc := fun h =>
    absurd (h.2.1 (0, 5) (by simp)).2 (by decide)
  simp [o3UnitChainsNoWaitWeightedCompletionDec, bitDecode_bitEncode, hw]

/-- A truncated bit string fails decoding and is rejected. -/
private theorem truncated_rejected :
    o3UnitChainsNoWaitWeightedCompletionDec [true] = false := by
  have hd : bitDecode (α := F3UnitChainsWeightedCompletionInstance) [true] = none := rfl
  simp [o3UnitChainsNoWaitWeightedCompletionDec, hd]

/-- Extracting the polynomial-time verifier from `o3UnitChainsNoWaitWeightedCompletion_mem_NP`
accepts yes-instances (including empty and zero-weight instances) and rejects no-instances,
malformed instances, and truncated bit strings. -/
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode emptyInst).length ∧
      R (bitEncode emptyInst, w) = true) ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode zeroWeightChain).length ∧
      R (bitEncode zeroWeightChain, w) = true) ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode chainAccepted).length ∧
      R (bitEncode chainAccepted, w) = true) ∧
    (∀ x ∈ [bitEncode chainRejected, bitEncode dupArc, bitEncode branchOut, bitEncode branchIn,
        bitEncode twoCycle, bitEncode outOfRangeArc, [true]],
      ∀ w : List Bool, w.length ≤ p.eval x.length → R (x, w) = false) := by
  obtain ⟨p, R, hR, h⟩ := o3UnitChainsNoWaitWeightedCompletion_mem_NP
  refine ⟨p, R, hR, (h _).mp emptyInst_accepted, (h _).mp zeroWeightChain_accepted,
    (h _).mp chainAccepted_accepted, fun x hx w hw => ?_⟩
  have hfalse : o3UnitChainsNoWaitWeightedCompletionDec x = false := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact chainRejected_rejected
    · exact dupArc_rejected
    · exact branchOut_rejected
    · exact branchIn_rejected
    · exact twoCycle_rejected
    · exact outOfRangeArc_rejected
    · exact truncated_rejected
  cases hr : R (x, w) with
  | false => rfl
  | true =>
    have ha := (h x).mpr ⟨w, hw, hr⟩
    rw [hfalse] at ha
    contradiction

end CSLibExtTest.Complexity.NPComplete.O3UnitChainsNoWaitWeightedCompletionMemNP
