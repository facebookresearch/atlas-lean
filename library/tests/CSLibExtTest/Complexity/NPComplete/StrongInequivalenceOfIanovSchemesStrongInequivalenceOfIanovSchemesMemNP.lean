/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.StrongInequivalenceOfIanovSchemesStrongInequivalenceOfIanovSchemesMemNP

namespace CSLibExtTest.Complexity.NPComplete
namespace StrongInequivalenceOfIanovSchemesStrongInequivalenceOfIanovSchemesMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.Complexity.NPComplete.StrongInequivalenceOfIanovSchemes

private def assignHalt (r : ℕ) : IanovScheme := [(0, r, 0, 0), (2, 0, 0, 0)]

private def testLoop : IanovScheme := [(1, 0, 1, 1)]

private def applySymbol (r x : ℕ) : ℕ := x + r + 1

private def observe (_ _ : ℕ) : Bool := false

private theorem assignHalt_scheme {r : ℕ} (hr : r < 2) : IsScheme 2 1 (assignHalt r) := by
  refine ⟨by simp [assignHalt], fun j hj => ?_⟩
  have h : j = 0 ∨ j = 1 := by
    simp only [assignHalt, List.length_cons, List.length_nil] at hj
    omega
  rcases h with rfl | rfl
  · exact Or.inl ⟨r, hr, rfl, by simp [assignHalt]⟩
  · exact Or.inr (Or.inr rfl)

private theorem testLoop_scheme : IsScheme 2 1 testLoop := by
  refine ⟨by simp [testLoop], fun j hj => ?_⟩
  have h : j = 0 := by
    simp only [testLoop, List.length_cons, List.length_nil] at hj
    omega
  subst j
  exact Or.inr (Or.inl ⟨0, by decide, 1, 1, rfl, by decide, by decide, by decide, by decide⟩)

private theorem assignHalt_stops (r : ℕ) :
    HaltsWith (assignHalt r) applySymbol observe 0 (r + 1) := by
  refine ⟨1, rfl, ?_⟩
  simp [step, assignHalt, applySymbol]

private theorem testLoop_runs : ¬ ∃ v, HaltsWith testLoop applySymbol observe 0 v := by
  rintro ⟨v, n, hn, -⟩
  have h : step testLoop applySymbol observe (0, 0) = (0, 0) := rfl
  rw [Function.iterate_fixed h] at hn
  simp [testLoop] at hn

private theorem accepts {i : StrongInequivalenceOfIanovSchemesInstance}
    (hw : WellFormed i) (hf : StrongInequivalenceOfIanovSchemesFeasible i) :
    strongInequivalenceOfIanovSchemesDec (bitEncode i) = true := by
  classical
  simp [strongInequivalenceOfIanovSchemesDec, hw, hf]

private def differentValues : StrongInequivalenceOfIanovSchemesInstance :=
  (2, 1, assignHalt 0, assignHalt 1)

private def leftHalts : StrongInequivalenceOfIanovSchemesInstance :=
  (2, 1, assignHalt 0, testLoop)

private def rightHalts : StrongInequivalenceOfIanovSchemesInstance :=
  (2, 1, testLoop, assignHalt 0)

example : ∃ p : Polynomial ℕ, ∃ R : (List Bool × List Bool) → Bool, IsPolyTime R ∧
    ∀ i ∈ [differentValues, leftHalts, rightHalts],
      ∃ w : List Bool, w.length ≤ p.eval (bitEncode i).length ∧ R (bitEncode i, w) := by
  obtain ⟨p, R, hR, h⟩ := strongInequivalenceOfIanovSchemes_mem_NP
  refine ⟨p, R, hR, fun i hi => (h (bitEncode i)).mp ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl
  · exact accepts ⟨assignHalt_scheme (by decide), assignHalt_scheme (by decide)⟩
      ⟨ℕ, applySymbol, observe, 0,
        Or.inl ⟨1, 2, assignHalt_stops 0, assignHalt_stops 1, by decide⟩⟩
  · exact accepts ⟨assignHalt_scheme (by decide), testLoop_scheme⟩
      ⟨ℕ, applySymbol, observe, 0, Or.inr (Or.inl ⟨⟨1, assignHalt_stops 0⟩, testLoop_runs⟩)⟩
  · exact accepts ⟨testLoop_scheme, assignHalt_scheme (by decide)⟩
      ⟨ℕ, applySymbol, observe, 0, Or.inr (Or.inr ⟨testLoop_runs, 1, assignHalt_stops 0⟩)⟩

end StrongInequivalenceOfIanovSchemesStrongInequivalenceOfIanovSchemesMemNP
end CSLibExtTest.Complexity.NPComplete
