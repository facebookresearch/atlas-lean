/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Topology.Category.TopPair.Closure
import Mathlib.Tactic

/-! Tests at a dense nonclosed marking and a closed target. -/

open TopPair.ClosedMark CategoryTheory Set Topology Metric
noncomputable section
namespace ClosedMarkTest

private abbrev X := TopCat.of ℝ
private abbrev A : Set ℝ := range ((↑) : ℚ → ℝ)
private abbrev P := TopPair.ofSubset (X := X) A
private abbrev Q := TopPair.ofSubset (X := X) (Icc 0 1)
private lemma denseA : Dense A := Rat.denseRange_cast

-- Requiring a continuous real map to take rational points into the closed interval already
-- forces its entire ambient image to lie there. No point of the target is chosen arbitrarily.
example (f : P ⟶ Q) : ∀ x : ℝ, (TopPair.Hom.fst f x : ℝ) ∈ Icc (0 : ℝ) 1 := by
  have hQ : IsClosed (range Q.map) := by
    change IsClosed (range (Subtype.val : Icc (0 : ℝ) 1 → ℝ))
    rw [Subtype.range_coe]; exact isClosed_Icc
  obtain ⟨g, hg, _⟩ := existsUnique_extension hQ f
  intro x
  have hx : x ∈ mark P := by
    change x ∈ closure (range (Subtype.val : A → ℝ))
    rw [Subtype.range_coe, denseA.closure_eq]; trivial
  let y : mark P := ⟨x, hx⟩
  have val := ConcreteCategory.congr_hom g.w y
  have ag := congrArg (@TopPair.Hom.fst P Q) hg
  change TopPair.Hom.fst (inclusion.app P) ≫ TopPair.Hom.fst g = TopPair.Hom.fst f at ag
  rw [inclusion_fst] at ag
  have ambient := ConcreteCategory.congr_hom ag x
  change ((TopPair.Hom.snd g y).val : ℝ) = TopPair.Hom.fst g x at val
  exact (val.trans ambient) ▸ (TopPair.Hom.snd g y).property

-- A dense marking that misses even one real number does not make the unit an isomorphism.
example : ¬ IsIso (inclusion.app P) := by
  rw [inclusion_isIso_iff]; change ¬ IsClosed (range (Subtype.val : A → ℝ)); rw [Subtype.range_coe]
  intro hc
  have e : A = univ := hc.closure_eq.symm.trans denseA.closure_eq
  exact irrational_sqrt_two (show Real.sqrt 2 ∈ A from e ▸ mem_univ _)

end ClosedMarkTest
