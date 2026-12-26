/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Complexity.KeyTheorems.PHCollapse

/-!
# Pairing polynomially bounded certificates

A certificate for a conjunction consists of a delimited first witness followed by
a second witness. Each verifier receives its own witness. Checking the two original
length bounds makes the combined verifier sound even if either verifier accepts
some oversized witnesses.
-/

namespace Cslib.Complexity

private theorem checkPart {f : List Bool → List Bool} (hf : IsPolyTime f)
    (p : Polynomial ℕ) {R : List Bool × List Bool → Bool} (hR : IsPolyTime R) :
    IsPolyTime (fun q : List Bool × List Bool =>
      decide ((f q.2).length ≤ p.eval q.1.length) && R (q.1, f q.2)) := by
  have bound := (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polySize p).map_fst.comp
    MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyLengthLe
  have test := PolynomialEncoding.StreamScan.polyCombinePair bound hR
  have swap := MetaMathlibExt.ComplexityTheory.isPolyTime_swap
  have project := (swap.comp hf.map_fst).comp swap
  simpa only [Function.comp_def, Prod.swap, List.length_replicate] using project.comp test

/-- If two decision problems belong to NP in the canonical bitstring model, then
their pointwise Boolean conjunction belongs to NP. -/
public theorem and_mem_NP {L M : DecisionProblem} (hL : L ∈ NP) (hM : M ∈ NP) :
    (fun x => L x && M x) ∈ NP := by
  obtain ⟨p, R, hR, hr⟩ := hL
  obtain ⟨q, S, hS, hs⟩ := hM
  refine ⟨p + p + 1 + q, _, PolynomialEncoding.StreamScan.polyCombinePair
    (checkPart PolynomialEncoding.FrameLoop.polyFirstFrame p hR)
    (checkPart PolynomialEncoding.FrameLoop.polyAfterFrame q hS), fun x => ?_⟩
  simp only [Bool.and_eq_true, hr, hs, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨u, hu, hru⟩, ⟨v, hv, hsv⟩⟩
    refine ⟨MetaMathlibExt.BitstringEncoding.delimit u ++ v, ?_, ?_⟩
    · simp only [List.length_append, MetaMathlibExt.BitstringEncoding.length_delimit,
        Polynomial.eval_add, Polynomial.eval_one]
      omega
    · rw [PolynomialEncoding.FrameLoop.firstFrame_delimit,
        PolynomialEncoding.FrameLoop.afterFrame_delimit]
      exact ⟨⟨hu, hru⟩, hv, hsv⟩
  · rintro ⟨w, _, h₁, h₂⟩
    exact ⟨⟨_, h₁⟩, ⟨_, h₂⟩⟩

end Cslib.Complexity
