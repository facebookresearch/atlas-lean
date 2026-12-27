/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.BandwidthMemNP

/-!
# Tests for BANDWIDTH membership in NP

Test a nonidentity ordering, a triangle that cannot fit at bandwidth one, and degenerate and
malformed inputs.
-/

namespace CSLibExtTest.Complexity.NPComplete.BandwidthMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.Bandwidth

-- The vertices 0 and 2 must be brought together. Vertex 3 is isolated.
private abbrev path : BandwidthInstance := (4, [(0, 2), (1, 2)], 1)

private theorem path_accepted : bandwidthDec (bitEncode path) = true := by
  simp only [bandwidthDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨by unfold WellFormed; decide, [0, 2, 1, 3], by decide, by decide⟩

-- Three distinct positions cannot all be within one of each other.
private abbrev triangle : BandwidthInstance := (3, [(0, 1), (1, 2), (2, 0)], 1)

private theorem triangle_rejected : bandwidthDec (bitEncode triangle) = false := by
  simp only [bandwidthDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, l, hp, hd⟩
  have h₀ := List.idxOf_inj (l := l) (x := 0) (y := 1) (hp.mem_iff.mpr (by decide))
  have h₁ := List.idxOf_inj (l := l) (x := 1) (y := 2) (hp.mem_iff.mpr (by decide))
  have h₂ := List.idxOf_inj (l := l) (x := 2) (y := 0) (hp.mem_iff.mpr (by decide))
  simp [Nat.dist] at hd h₀ h₁ h₂
  omega

-- Even with a binary vertex count and bound zero, edgeless instances always pass.
example (n : ℕ) : bandwidthDec (bitEncode ((n, [], 0) : BandwidthInstance)) = true := by
  simp only [bandwidthDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨by simp [WellFormed], List.range n, .refl _, by simp⟩

example : bandwidthDec (bitEncode ((2, [(0, 1), (1, 0)], 1) : BandwidthInstance)) = false := by
  simp [bandwidthDec, WellFormed]

example : bandwidthDec [true] = false := rfl

-- The same polynomial-time verifier separates the two well-formed examples.
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode path).length ∧ R (bitEncode path, w) = true) ∧
    ¬ ∃ w : List Bool, w.length ≤ p.eval (bitEncode triangle).length ∧
      R (bitEncode triangle, w) = true := by
  obtain ⟨p, R, hR, h⟩ := bandwidth_mem_NP
  refine ⟨p, R, hR, (h _).mp path_accepted, ?_⟩
  rw [← h, triangle_rejected]
  decide

end CSLibExtTest.Complexity.NPComplete.BandwidthMemNP
