/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.PartiallyOrderedKnapsackMemNP

/-!
# PARTIALLY ORDERED KNAPSACK NP membership tests

The tests take the polynomial-time verifier that NP membership provides and show, from the
membership theorem and from the decision problem's values on a chain of two elements (checked with
`decide` and `simp`), that it accepts a short certificate when the bounds allow both elements,
rejects every short certificate when the order forces an element that does not fit, and accepts a
short certificate on a bit string that writes a size in a non-canonical binary form. The verifier
itself is private, so the tests do not evaluate it.
-/

namespace CSLibExtTest.Complexity.NPComplete.PartiallyOrderedKnapsackMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.PartiallyOrderedKnapsack

-- The theorem, in the form stated for the problem.
example : partiallyOrderedKnapsackDec ∈ Cslib.Complexity.NP := partiallyOrderedKnapsack_mem_NP

-- Two elements of (size, value) `(1, 1)` and `(2, 3)`, with `u₀ < u₁`, and bounds `B` and `K`.
private abbrev chain (B K : ℕ) : PartiallyOrderedKnapsackInstance :=
  ([(1, 1), (2, 3)], [(0, 1)], B, K)

private theorem chain_wellFormed (B K : ℕ) (hB : 0 < B) (hK : 0 < K) :
    WellFormed (chain B K) := by
  refine ⟨by simp, ?_, by simp, hB, hK⟩
  exact
    { irrefl := fun a h => by
        simp only [Precedes, List.mem_singleton, Prod.mk.injEq] at h
        omega
      trans := fun a b c h₁ h₂ => by
        simp only [Precedes, List.mem_singleton, Prod.mk.injEq] at h₁ h₂
        omega }

-- With `B = 3` and `K = 4`, both elements fit.
private theorem chain_accepted : partiallyOrderedKnapsackDec (bitEncode (chain 3 4)) = true := by
  have hf : PartiallyOrderedKnapsackFeasible (chain 3 4) := by
    unfold PartiallyOrderedKnapsackFeasible Precedes size value
    decide
  simp [partiallyOrderedKnapsackDec, chain_wellFormed 3 4 (by decide) (by decide), hf]

-- With `B = 2` and `K = 3`, the element `u₁` needs `u₀`, and the two do not fit together.
private theorem chain_rejected : partiallyOrderedKnapsackDec (bitEncode (chain 2 3)) = false := by
  have hf : ¬PartiallyOrderedKnapsackFeasible (chain 2 3) := by
    unfold PartiallyOrderedKnapsackFeasible Precedes size value
    decide
  simp [partiallyOrderedKnapsackDec, hf]

-- The verifier accepts a short certificate of the first instance and no short certificate of the
-- second.
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode (chain 3 4)).length ∧
      R (bitEncode (chain 3 4), w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode (chain 2 3)).length →
      R (bitEncode (chain 2 3), w) = false) := by
  obtain ⟨p, R, hR, h⟩ := partiallyOrderedKnapsack_mem_NP
  refine ⟨p, R, hR, (h _).mp chain_accepted, fun w hw => ?_⟩
  cases hr : R (bitEncode (chain 2 3), w) with
  | false => rfl
  | true =>
    have ha := (h _).mpr ⟨w, hw, hr⟩
    rw [chain_rejected] at ha
    contradiction

-- The first instance with the size `2` written as the non-canonical binary string `0`, which also
-- denotes `2`.
private def chainRaw : List Bool :=
  delimit (delimit (bitEncode ((1, 1) : ℕ × ℕ)) ++
      delimit (delimit [false] ++ bitEncode (3 : ℕ))) ++
    bitEncode (([(0, 1)], 3, 4) : List (ℕ × ℕ) × ℕ × ℕ)

example : chainRaw ≠ bitEncode (chain 3 4) := by decide

private theorem decode_chainRaw :
    bitDecode (α := PartiallyOrderedKnapsackInstance) chainRaw = some (chain 3 4) := by
  decide

-- The verifier accepts a short certificate on the non-canonical bit string too.
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    ∃ w : List Bool, w.length ≤ p.eval chainRaw.length ∧ R (chainRaw, w) = true := by
  obtain ⟨p, R, hR, h⟩ := partiallyOrderedKnapsack_mem_NP
  refine ⟨p, R, hR, (h _).mp ?_⟩
  have he : partiallyOrderedKnapsackDec chainRaw =
      partiallyOrderedKnapsackDec (bitEncode (chain 3 4)) := by
    simp only [partiallyOrderedKnapsackDec, decode_chainRaw, bitDecode_bitEncode]
  rw [he, chain_accepted]

end CSLibExtTest.Complexity.NPComplete.PartiallyOrderedKnapsackMemNP
