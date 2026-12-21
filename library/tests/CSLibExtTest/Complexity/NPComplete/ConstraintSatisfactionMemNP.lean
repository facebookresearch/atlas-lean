/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.ConstraintSatisfactionMemNP

/-!
# CSP(A) NP membership tests

The tests decide instances of `CSP(K₂)`, for the template `K₂` of a single edge: an edge is
accepted, a triangle is rejected (it has no proper 2-coloring), and a structure with an entry
outside its domain, a structure over another signature and an undecodable bit string are rejected.
They extract the verifier that NP membership provides, and apply the statement for every triple to
a triple that is not a well-formed template.
-/

namespace CSLibExtTest.Complexity.NPComplete.ConstraintSatisfactionMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.CSP

-- The template `K₂`: the domain `{0, 1}` and one binary relation, the edge in both orientations.
private def K2 : FinRelStruct := graphTemplate 2 [(0, 1)]

private theorem K2_wellFormed : TemplateWellFormed K2 := by
  unfold TemplateWellFormed StructWellFormed SigWellFormed K2 graphTemplate
  decide

-- A single edge maps to `K₂`.
private def edge : FinRelStruct := ([2], 2, [[[0, 1]]])

private theorem edge_accepted : cspDec K2 (bitEncode edge) = true := by
  classical
  simp only [cspDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by unfold StructWellFormed SigWellFormed edge; decide, by decide, rfl, fun x => x, ?_⟩
  unfold IsHom edge K2 graphTemplate
  decide

-- A triangle has no homomorphism to `K₂`.
private def triangle : FinRelStruct := ([2], 3, [[[0, 1], [1, 2], [2, 0]]])

private theorem triangle_rejected : cspDec K2 (bitEncode triangle) = false := by
  classical
  simp only [cspDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, -, -, f, -, -, h⟩
  have h₀ := h 0 (by decide) [0, 1] (by decide)
  have h₁ := h 0 (by decide) [1, 2] (by decide)
  have h₂ := h 0 (by decide) [2, 0] (by decide)
  simp [K2, graphTemplate] at h₀ h₁ h₂
  omega

-- An entry outside the domain makes the structure malformed.
example : cspDec K2 (bitEncode (([2], 2, [[[0, 2]]]) : FinRelStruct)) = false := by
  classical
  simp only [cspDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨⟨-, -, -, h⟩, -⟩
  have := (h 0 (by decide) [0, 2] (by decide)).2 2 (by decide)
  exact absurd this (by decide)

-- A structure over another signature is rejected.
example : cspDec K2 (bitEncode (([1], 1, [[[0]]]) : FinRelStruct)) = false := by
  classical
  simp only [cspDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, -, h, -⟩
  simp [K2, graphTemplate] at h

example : cspDec K2 [true] = false := by
  have hd : bitDecode (α := FinRelStruct) [true] = none := rfl
  simp [cspDec, hd]

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode edge).length ∧ R (bitEncode edge, w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode triangle).length →
      R (bitEncode triangle, w) = false) := by
  obtain ⟨p, R, hR, h⟩ := csp_mem_NP K2 K2_wellFormed
  refine ⟨p, R, hR, (h _).mp edge_accepted, fun w hw => ?_⟩
  cases hr : R (bitEncode triangle, w) with
  | false => rfl
  | true =>
    have ha := (h _).mpr ⟨w, hw, hr⟩
    rw [triangle_rejected] at ha
    contradiction

-- `K₂` with a second relation listed beyond its one-symbol signature is not a well-formed
-- template; the statement for every triple still applies, and the extra relation is ignored.
private def K2extra : FinRelStruct := ([2], 2, [[[0, 1], [1, 0]], [[5]]])

example : ¬ TemplateWellFormed K2extra := by
  rintro ⟨-, -, h, -⟩
  simp [K2extra] at h

example : cspDec K2extra ∈ Cslib.Complexity.NP := cspDec_mem_NP K2extra

example : cspDec K2extra (bitEncode edge) = true := by
  classical
  simp only [cspDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by unfold StructWellFormed SigWellFormed edge; decide, by decide, rfl, fun x => x, ?_⟩
  unfold IsHom edge K2extra
  decide

end CSLibExtTest.Complexity.NPComplete.ConstraintSatisfactionMemNP
