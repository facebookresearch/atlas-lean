/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.StorageTimeSequencingMemNP
import Mathlib.Tactic.IntervalCases

/-!
# STORAGE-TIME SEQUENCING belongs to NP: tests

The theorem in the form stated for the problem, together with concrete decision probes covering
feasible instances (a weighted three-task instance, an empty instance, a zero-edge instance, and a
zero-weight edge), an infeasible well-formed instance, malformed instances (zero bound on empty
tasks, zero task length, out-of-range arc endpoint, cyclic precedence digraph, and a repeated arc
with distinct weights and a non-canonical encoding of 2), an undecodable bit string, and the
verifier that NP membership provides.
-/

namespace CSLibExtTest.Complexity.NPComplete.StorageTimeSequencingMemNP

open MetaMathlibExt.BitstringEncoding Computability
open MetaMathlibExt.Complexity.NPComplete.StorageTimeSequencing

-- The theorem in the form stated for the problem.
example : storageTimeSequencingDec ∈ Cslib.Complexity.NP :=
  storageTimeSequencing_mem_NP

-- Three tasks of lengths 1, 2, 3 and one arc `0 → 2` of weight 3, with bound `K`.
private abbrev weighted (K : ℕ) : StorageTimeSequencingInstance := ([1, 2, 3], [(0, 2, 3)], K)

private theorem weighted_wellFormed {K : ℕ} (hK : 0 < K) : WellFormed (weighted K) := by
  refine ⟨by dsimp only; decide, by dsimp only; decide, by dsimp only; decide, fun v h => ?_, hK⟩
  have hv : ∀ u w, (Graph (weighted K)).Adj u w → (u : ℕ) = 0 ∧ (w : ℕ) = 2 := by
    rintro u w ⟨e, he, h1, h2⟩
    simp only [List.mem_singleton] at he
    subst he
    dsimp only at h1 h2
    omega
  have hpath : ∀ u w, Relation.TransGen (Graph (weighted K)).Adj u w →
      (u : ℕ) = 0 ∧ (w : ℕ) = 2 := by
    intro u w huw
    induction huw with
    | single h => exact hv _ _ h
    | tail _ h ih => exact ⟨ih.1, (hv _ _ h).2⟩
  have := hpath v v h
  omega

-- Order `0, 2, 1` has tasks `0` and `2` adjacent, giving interval length `1 + 3 = 4` and
-- storage-time product `3 * 4 = 12`.
private theorem weighted12_accepted :
    storageTimeSequencingDec (bitEncode (weighted 12)) = true := by
  have hperm : ([0, 2, 1] : List ℕ).Perm (List.range 3) := by
    change ([0, 2, 1] : List ℕ).Perm [0, 1, 2]
    exact List.Perm.cons 0 (List.Perm.swap 1 2 [])
  have hf : StorageTimeSequencingFeasible (weighted 12) :=
    ⟨[0, 2, 1], hperm, by decide, by decide⟩
  simp [storageTimeSequencingDec, bitDecode_bitEncode, weighted_wellFormed (K := 12) (by decide), hf]

-- Every valid order puts `0` before `2`, so the interval includes both `0` and `2` (total length
-- at least `1 + 3 = 4`), giving product at least `12 > 11`.
private theorem weighted11_rejected :
    storageTimeSequencingDec (bitEncode (weighted 11)) = false := by
  have hf : ¬ StorageTimeSequencingFeasible (weighted 11) := by
    rintro ⟨perm, hp, hprec, hK⟩
    have hlen : perm.length = 3 := by simpa using hp.length_eq
    rcases perm with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, l⟩⟩⟩⟩ <;> simp at hlen
    have ha : a < 3 := by simpa using hp.mem_iff.mp (by simp : a ∈ [a, b, c])
    have hb : b < 3 := by simpa using hp.mem_iff.mp (by simp : b ∈ [a, b, c])
    have hc : c < 3 := by simpa using hp.mem_iff.mp (by simp : c ∈ [a, b, c])
    have hnd : ([a, b, c] : List ℕ).Nodup := hp.nodup_iff.mpr List.nodup_range
    have hpr := hprec (0, 2, 3) (by simp)
    interval_cases a <;> interval_cases b <;> interval_cases c <;>
      first
      | exact absurd hnd (by decide)
      | exact absurd hpr (by decide)
      | exact absurd hK (by decide)
  simp [storageTimeSequencingDec, bitDecode_bitEncode, hf]

-- Degenerate yes-instances: empty task list, zero edges, and zero-weight edge.
private abbrev emptyInst : StorageTimeSequencingInstance := ([], [], 1)

private theorem emptyInst_accepted : storageTimeSequencingDec (bitEncode emptyInst) = true := by
  have hw : WellFormed emptyInst := ⟨by simp, by simp, by simp, fun v => Fin.elim0 v, by decide⟩
  have hf : StorageTimeSequencingFeasible emptyInst :=
    ⟨[], List.Perm.refl _, by simp, by decide⟩
  simp [storageTimeSequencingDec, bitDecode_bitEncode, hw, hf]

private abbrev noEdges : StorageTimeSequencingInstance := ([2, 3], [], 1)

private theorem noEdges_accepted : storageTimeSequencingDec (bitEncode noEdges) = true := by
  have hw : WellFormed noEdges := by
    refine ⟨by dsimp only; decide, by simp, by simp, fun v h => ?_, by decide⟩
    cases h with
    | single h => obtain ⟨_, he, _⟩ := h; simp at he
    | tail _ h => obtain ⟨_, he, _⟩ := h; simp at he
  have hf : StorageTimeSequencingFeasible noEdges :=
    ⟨[0, 1], List.Perm.refl _, by simp, by decide⟩
  simp [storageTimeSequencingDec, bitDecode_bitEncode, hw, hf]

private abbrev zeroWeight : StorageTimeSequencingInstance := ([1, 2], [(0, 1, 0)], 1)

private theorem zeroWeight_accepted : storageTimeSequencingDec (bitEncode zeroWeight) = true := by
  have hw : WellFormed zeroWeight := by
    refine ⟨by dsimp only; decide, by dsimp only; decide, by dsimp only; decide, fun v h => ?_,
      by decide⟩
    have hv : ∀ u w, (Graph zeroWeight).Adj u w → (u : ℕ) = 0 ∧ (w : ℕ) = 1 := by
      rintro u w ⟨e, he, h1, h2⟩
      simp only [List.mem_singleton] at he
      subst he
      dsimp only at h1 h2
      omega
    have hpath : ∀ u w, Relation.TransGen (Graph zeroWeight).Adj u w →
        (u : ℕ) = 0 ∧ (w : ℕ) = 1 := by
      intro u w huw
      induction huw with
      | single h => exact hv _ _ h
      | tail _ h ih => exact ⟨ih.1, (hv _ _ h).2⟩
    have := hpath v v h
    omega
  have hf : StorageTimeSequencingFeasible zeroWeight :=
    ⟨[0, 1], List.Perm.refl _, by decide, by decide⟩
  simp [storageTimeSequencingDec, bitDecode_bitEncode, hw, hf]

-- Degenerate and malformed no-instances: zero bound on empty tasks, zero task length,
-- out-of-range arc endpoint, cyclic precedence digraph, a repeated arc with distinct weights and a
-- non-canonical encoding of `2`, and a truncated encoding.
private theorem zeroBound_rejected :
    storageTimeSequencingDec (bitEncode (([], [], 0) : StorageTimeSequencingInstance)) = false := by
  have hw : ¬ WellFormed (([], [], 0) : StorageTimeSequencingInstance) := fun h => by
    simpa using h.2.2.2.2
  simp [storageTimeSequencingDec, bitDecode_bitEncode, hw]

private theorem zeroLength_rejected :
    storageTimeSequencingDec (bitEncode (([0], [], 1) : StorageTimeSequencingInstance)) = false := by
  have hw : ¬ WellFormed (([0], [], 1) : StorageTimeSequencingInstance) := fun h => by
    simpa using h.1
  simp [storageTimeSequencingDec, bitDecode_bitEncode, hw]

private theorem outOfRangeEndpoint_rejected :
    storageTimeSequencingDec
      (bitEncode (([1], [(0, 1, 0)], 1) : StorageTimeSequencingInstance)) = false := by
  have hw : ¬ WellFormed (([1], [(0, 1, 0)], 1) : StorageTimeSequencingInstance) := fun h => by
    simpa using h.2.1
  simp [storageTimeSequencingDec, bitDecode_bitEncode, hw]

private theorem cycle_rejected :
    storageTimeSequencingDec
      (bitEncode (([1, 1], [(0, 1, 1), (1, 0, 1)], 10) : StorageTimeSequencingInstance)) =
      false := by
  have hw : ¬ WellFormed (([1, 1], [(0, 1, 1), (1, 0, 1)], 10) : StorageTimeSequencingInstance) := by
    intro h
    apply h.2.2.2.1 ⟨0, by decide⟩
    exact Relation.TransGen.tail (b := ⟨1, by decide⟩)
      (Relation.TransGen.single ⟨(0, 1, 1), by simp, rfl, rfl⟩)
      ⟨(1, 0, 1), by simp, rfl, rfl⟩
  simp [storageTimeSequencingDec, bitDecode_bitEncode, hw]

-- Arc `(0, 2)` repeated with different weights and non-canonical coding of `2` (`[false]` vs
-- `[false, true]`).
private def rawRepeatedArc : List Bool :=
  delimit (bitEncode ([1, 1, 1] : List ℕ)) ++
    delimit (delimit (delimit [] ++ delimit [false, true] ++ [true]) ++
      delimit (delimit [] ++ delimit [false] ++ [false, true])) ++
    encodeNat 20

private theorem decode_rawRepeatedArc :
    bitDecode (α := StorageTimeSequencingInstance) rawRepeatedArc =
      some ([1, 1, 1], [(0, 2, 1), (0, 2, 2)], 20) := by
  decide +kernel

private theorem rawRepeatedArc_rejected :
    storageTimeSequencingDec rawRepeatedArc = false := by
  have hw : ¬ WellFormed (([1, 1, 1], [(0, 2, 1), (0, 2, 2)], 20) :
      StorageTimeSequencingInstance) := fun h => by
    simpa using h.2.2.1
  simp [storageTimeSequencingDec, decode_rawRepeatedArc, hw]

private theorem truncated_rejected : storageTimeSequencingDec [true] = false := by
  have h : bitDecode (α := StorageTimeSequencingInstance) [true] = none := rfl
  simp [storageTimeSequencingDec, h]

-- The polynomial-time verifier supplied by NP membership accepts bounded certificates for the
-- feasible instances (weighted, empty, zero-edge, and zero-weight edge) and rejects every bounded
-- certificate for the infeasible well-formed instance, the malformed instances (zero bound on empty
-- tasks, zero task length, out-of-range arc endpoint, directed cycle, and a repeated arc with
-- distinct weights and a non-canonical encoding of `2`), and the truncated input.
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode (weighted 12)).length ∧
      R (bitEncode (weighted 12), w) = true) ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode emptyInst).length ∧
      R (bitEncode emptyInst, w) = true) ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode noEdges).length ∧
      R (bitEncode noEdges, w) = true) ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode zeroWeight).length ∧
      R (bitEncode zeroWeight, w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode (weighted 11)).length →
      R (bitEncode (weighted 11), w) = false) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode (([], [], 0) :
      StorageTimeSequencingInstance)).length →
      R (bitEncode (([], [], 0) : StorageTimeSequencingInstance), w) = false) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode (([0], [], 1) :
      StorageTimeSequencingInstance)).length →
      R (bitEncode (([0], [], 1) : StorageTimeSequencingInstance), w) = false) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode (([1], [(0, 1, 0)], 1) :
      StorageTimeSequencingInstance)).length →
      R (bitEncode (([1], [(0, 1, 0)], 1) : StorageTimeSequencingInstance), w) = false) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode (([1, 1], [(0, 1, 1), (1, 0, 1)], 10) :
      StorageTimeSequencingInstance)).length →
      R (bitEncode (([1, 1], [(0, 1, 1), (1, 0, 1)], 10) :
        StorageTimeSequencingInstance), w) = false) ∧
    (∀ w : List Bool, w.length ≤ p.eval rawRepeatedArc.length →
      R (rawRepeatedArc, w) = false) ∧
    (∀ w : List Bool, w.length ≤ p.eval ([true] : List Bool).length →
      R ([true], w) = false) := by
  obtain ⟨p, R, hR, h⟩ := storageTimeSequencing_mem_NP
  have rej : ∀ x, storageTimeSequencingDec x = false →
      ∀ w : List Bool, w.length ≤ p.eval x.length → R (x, w) = false := by
    intro x hx w hw
    cases hr : R (x, w) with
    | false => rfl
    | true =>
      have ha := (h x).mpr ⟨w, hw, hr⟩
      rw [hx] at ha
      contradiction
  exact ⟨p, R, hR, (h _).mp weighted12_accepted, (h _).mp emptyInst_accepted,
    (h _).mp noEdges_accepted, (h _).mp zeroWeight_accepted,
    rej _ weighted11_rejected, rej _ zeroBound_rejected, rej _ zeroLength_rejected,
    rej _ outOfRangeEndpoint_rejected, rej _ cycle_rejected,
    rej _ rawRepeatedArc_rejected, rej _ truncated_rejected⟩

end CSLibExtTest.Complexity.NPComplete.StorageTimeSequencingMemNP
