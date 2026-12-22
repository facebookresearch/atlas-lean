/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.DirectedBandwidthMemNP

/-!
# DIRECTED BANDWIDTH membership tests

An edgeless graph admits the identity order, while two distinct out-neighbours cannot
both occupy the position immediately following their common predecessor.
-/

namespace CSLibExtTest.Complexity.NPComplete.DirectedBandwidthMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.DirectedBandwidth

-- The verifier supplies a short witness even if the vertex count is large in binary.
example (n : ℕ) (hn : 0 < n) :
    ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
      MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
      ∃ w : List Bool,
        w.length ≤ p.eval (bitEncode ((n, [], 1) : DirectedBandwidthInstance)).length ∧
        R (bitEncode ((n, [], 1) : DirectedBandwidthInstance), w) = true := by
  obtain ⟨p, R, hR, h⟩ := directedBandwidth_mem_NP
  refine ⟨p, R, hR, (h _).mp ?_⟩
  simp only [directedBandwidthDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨⟨by simp, ?_, Nat.zero_lt_one, hn⟩, List.range n, .refl _, by simp⟩
  intro v hv
  cases hv <;> simp_all

-- Vertex 2 precedes vertex 0, with the isolated vertex 1 between them.
example : directedBandwidthDec
    (bitEncode ((3, [(2, 0)], 2) : DirectedBandwidthInstance)) = true := by
  simp only [directedBandwidthDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨⟨by decide, ?_, by decide, by decide⟩, [2, 1, 0], by decide, by decide⟩
  intro v hv
  have h : ∀ a b : ℕ, Relation.TransGen (fun u w => (u, w) ∈ [(2, 0)]) a b → a = 2 ∧ b = 0 := by
    intro a b hab
    induction hab with
    | single he => simpa using he
    | tail _ he ih => simp at he; omega
  obtain ⟨h₂, h₀⟩ := h v v hv
  omega

example : directedBandwidthDec
    (bitEncode ((3, [(0, 1), (0, 2)], 1) : DirectedBandwidthInstance)) = false := by
  simp only [directedBandwidthDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, l, hp, ha⟩
  have h₁ : l.idxOf 0 < l.idxOf 1 ∧ l.idxOf 1 - l.idxOf 0 ≤ 1 := ha (0, 1) (by simp)
  have h₂ : l.idxOf 0 < l.idxOf 2 ∧ l.idxOf 2 - l.idxOf 0 ≤ 1 := ha (0, 2) (by simp)
  have hm : 1 ∈ l := hp.mem_iff.mpr (by simp)
  have : (1 : ℕ) = 2 := (List.idxOf_inj hm).mp (by omega)
  contradiction

-- Repetition invalidates an otherwise feasible arc list.
example : directedBandwidthDec
    (bitEncode ((2, [(0, 1), (0, 1)], 1) : DirectedBandwidthInstance)) = false := by
  simp [directedBandwidthDec, WellFormed]

example : directedBandwidthDec [true] = false := rfl

end CSLibExtTest.Complexity.NPComplete.DirectedBandwidthMemNP
