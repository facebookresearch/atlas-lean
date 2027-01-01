/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.ZeroForcingNumberMemNP

/-!
# ZERO FORCING NUMBER NP membership tests

The tests decide an instance with a thousand vertices, all but two of them isolated, which is a
yes-instance with bound `999`: the isolated vertices and one end of the edge start black, and that
end forces the other. They decide a one-vertex instance with bound `0`, a no-instance, and they
extract the verifier that NP membership provides, which accepts a short certificate of the first
instance and none of the second.
-/

namespace CSLibExtTest.Complexity.NPComplete.ZeroForcingNumberMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.GraphColoring (GraphColoringInstance Graph)
open MetaMathlibExt.Complexity.NPComplete.ZeroForcingNumber

-- A thousand vertices and the single edge `0 - 1`, bound `999`.
private abbrev sparse : GraphColoringInstance := (1000, [(0, 1)], 999)

private theorem sparse_accepted : zeroForcingNumberDec (bitEncode sparse) = true := by
  classical
  simp only [zeroForcingNumberDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by simp [MetaMathlibExt.Complexity.NPComplete.GraphColoring.WellFormed],
    Finset.univ.erase 1, by simp, fun v => ?_⟩
  by_cases hv : v = 1
  · subst hv
    have hadj : (Graph sparse).Adj 0 1 :=
      (SimpleGraph.fromRel_adj _ _ _).mpr ⟨by decide, Or.inl (by simp)⟩
    exact Forced.force (Forced.init (by simp)) hadj fun w _ hw1 => Forced.init (by simpa using hw1)
  · exact Forced.init (by simpa using hv)

-- One vertex without edges, bound `0`: the vertex must start black, which the bound forbids.
private abbrev single : GraphColoringInstance := (1, [], 0)

private theorem single_rejected : zeroForcingNumberDec (bitEncode single) = false := by
  classical
  simp only [zeroForcingNumberDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, S, hS, h⟩
  have hS0 : S = ∅ := Finset.card_eq_zero.mp (by simpa using hS)
  have h0 := h 0
  rw [hS0] at h0
  cases h0 with
  | init hv => simp at hv
  | force _ hadj _ => simp [Graph, Cslib.Complexity.Karp.edgeGraph] at hadj

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode sparse).length ∧
      R (bitEncode sparse, w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode single).length →
      R (bitEncode single, w) = false) := by
  obtain ⟨p, R, hR, h⟩ := zeroForcingNumber_mem_NP
  refine ⟨p, R, hR, (h _).mp sparse_accepted, fun w hw => ?_⟩
  cases hr : R (bitEncode single, w) with
  | false => rfl
  | true =>
    have ha := (h _).mpr ⟨w, hw, hr⟩
    rw [single_rejected] at ha
    contradiction

end CSLibExtTest.Complexity.NPComplete.ZeroForcingNumberMemNP
