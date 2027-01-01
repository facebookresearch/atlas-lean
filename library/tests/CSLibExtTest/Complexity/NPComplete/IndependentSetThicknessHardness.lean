/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.IndependentSetThicknessHardness
import CSLibExtTest.Complexity.NPComplete.CompleteGraphFourPlanar

/-! # Tests for INDEPENDENT SET on graphs of bounded thickness -/

open MetaMathlibExt.BitstringEncoding MetaMathlibExt.Complexity.NPComplete
open IndependentSetThickness
open TriangleFreeIndependentSet (TriangleFreeIndependentSetInstance)

example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec (independentSetThicknessDec 1) :=
  satDec_polyManyOneRed_independentSetThickness 1 le_rfl

-- Neither cubicity nor triangle-freeness is required. Extra layers may be empty.
example (k : ℕ) (hk : 1 ≤ k) : independentSetThicknessDec k
    (bitEncode ((3, [(0, 1), (1, 2), (0, 2)], 1) : TriangleFreeIndependentSetInstance)) = true := by
  simp only [independentSetThicknessDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨⟨by decide, GraphThickness.GraphThicknessFeasible.of_isPlanar hk
    CompleteGraphFour.triangle_isPlanar, by decide, by decide⟩, ⟨{0}, by simp, by simp⟩⟩

-- Even allowing more layers cannot make both endpoints of an edge independent.
example (k : ℕ) : independentSetThicknessDec k
    (bitEncode ((2, [(0, 1)], 2) : TriangleFreeIndependentSetInstance)) = false := by
  simp only [independentSetThicknessDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨_, s, hs, hind⟩
  have hu : s = Finset.univ := s.eq_univ_of_card (le_antisymm s.card_le_univ
    (by rw [Fintype.card_fin]; exact hs))
  subst s
  exact hind (x := 0) (y := 1) (by simp) (by simp) (by decide) ⟨by decide, Or.inl (by decide)⟩

-- With no layers there is nowhere to put even one edge.
example : ¬ WellFormed 0 (2, [(0, 1)], 1) := by
  rintro ⟨_, ⟨f, _⟩, _⟩
  exact Fin.elim0 (f ⟨0, by decide⟩)

-- The layer count does not replace the independent set threshold.
example (k : ℕ) : independentSetThicknessDec k
    (bitEncode ((2, [(0, 1)], 0) : TriangleFreeIndependentSetInstance)) = false := by
  simp [independentSetThicknessDec, WellFormed]

example (k : ℕ) : independentSetThicknessDec k [true] = false := by
  have h : bitDecode (α := TriangleFreeIndependentSetInstance) [true] = none := rfl
  simp [independentSetThicknessDec, h]
