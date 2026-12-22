/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.CyclicBandwidthMemNP

/-!
# Tests for CYCLIC BANDWIDTH membership in NP
-/

namespace CSLibExtTest.Complexity.NPComplete.CyclicBandwidthMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete Bandwidth CyclicBandwidth

-- The closing edge of the cycle uses the shorter arc across position zero.
example : cyclicBandwidthDec (bitEncode
    ((4, [(0, 1), (1, 2), (2, 3), (3, 0)], 1) : BandwidthInstance)) = true := by
  simp only [cyclicBandwidthDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨?_, List.range 4, List.Perm.refl _, ?_⟩
  · unfold CyclicBandwidth.WellFormed Bandwidth.WellFormed
    decide
  · decide

-- A well-formed claw cannot fit its three leaves next to its center on a four-cycle.
example : cyclicBandwidthDec (bitEncode
    ((4, [(0, 1), (0, 2), (0, 3)], 1) : BandwidthInstance)) = false := by
  simp only [cyclicBandwidthDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, l, hl, h⟩
  have mem : ∀ v : Fin 4, v.val ∈ l := fun v => hl.mem_iff.mpr (List.mem_range.mpr v.isLt)
  let pos : Fin 4 → Fin 4 := fun v => ⟨l.idxOf v.val, by
    simpa only [hl.length_eq, List.length_range] using List.idxOf_lt_length_of_mem (mem v)⟩
  have hi : Function.Injective pos := fun a _ h =>
    Fin.ext ((List.idxOf_inj (mem a)).mp (congrArg Fin.val h))
  have impossible : ∀ a b c d : Fin 4, b ≠ c → b ≠ d → c ≠ d → a ≠ b → a ≠ c → a ≠ d →
      cyclicDist 4 a b ≤ 1 → cyclicDist 4 a c ≤ 1 → cyclicDist 4 a d ≤ 1 → False := by decide
  exact impossible (pos 0) (pos 1) (pos 2) (pos 3) (hi.ne (by decide)) (hi.ne (by decide))
    (hi.ne (by decide)) (hi.ne (by decide)) (hi.ne (by decide)) (hi.ne (by decide))
    (h (0, 1) (by simp)) (h (0, 2) (by simp)) (h (0, 3) (by simp))

-- An empty edge list is valid at the upper bound, even with many isolated vertices.
example : cyclicBandwidthDec (bitEncode ((2 ^ 30, [], 2 ^ 30) : BandwidthInstance)) = true := by
  simp only [cyclicBandwidthDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨by simp [CyclicBandwidth.WellFormed, Bandwidth.WellFormed], List.range _,
    List.Perm.refl _, by simp⟩

example : cyclicBandwidthDec (bitEncode ((3, [], 0) : BandwidthInstance)) = false := by
  simp [cyclicBandwidthDec, bitDecode_bitEncode, CyclicBandwidth.WellFormed]

example : cyclicBandwidthDec (bitEncode ((3, [], 4) : BandwidthInstance)) = false := by
  simp [cyclicBandwidthDec, bitDecode_bitEncode, CyclicBandwidth.WellFormed]

-- Neither a reversed duplicate nor an undecodable string can pass the NP verifier.
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∀ x, cyclicBandwidthDec x = true ↔ ∃ w : List Bool, w.length ≤ p.eval x.length ∧
      R (x, w) = true) ∧
    ∀ x ∈ [bitEncode ((3, [(0, 1), (1, 0)], 1) : BandwidthInstance), []],
      ∀ w : List Bool, w.length ≤ p.eval x.length → R (x, w) = false := by
  obtain ⟨p, R, hR, h⟩ := cyclicBandwidth_mem_NP
  refine ⟨p, R, hR, h, fun x hx w hw => ?_⟩
  have hno : cyclicBandwidthDec x = false := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · simp [cyclicBandwidthDec, bitDecode_bitEncode, CyclicBandwidth.WellFormed,
        Bandwidth.WellFormed]
    · rfl
  cases hv : R (x, w) with
  | false => rfl
  | true => exact Bool.noConfusion (hno.symm.trans ((h x).mpr ⟨w, hw, hv⟩))

end CSLibExtTest.Complexity.NPComplete.CyclicBandwidthMemNP
