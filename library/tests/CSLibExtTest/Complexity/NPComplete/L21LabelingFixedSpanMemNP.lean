/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.L21LabelingFixedSpanMemNP
import Mathlib.Data.Fin.VecNotation

/-!
# Certificates for fixed-span L(2,1)-labeling

At span four a triangle admits the labels `0, 2, 4`. Listing one of its edges again in
reverse makes the input malformed, even though the underlying graph has not changed.
-/

namespace CSLibExtTest.Complexity.NPComplete.L21LabelingFixedSpanMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.L21LabelingFixedSpan

example :
    let t : L21LabelingFixedSpanInstance := (3, [(0, 1), (2, 1), (2, 0)])
    let bad : L21LabelingFixedSpanInstance := (3, (1, 0) :: t.2)
    ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
      MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
      (∃ w : List Bool, w.length ≤ p.eval (bitEncode t).length ∧ R (bitEncode t, w) = true) ∧
      ∀ w : List Bool, w.length ≤ p.eval (bitEncode bad).length → R (bitEncode bad, w) = false := by
  intro t bad
  obtain ⟨p, R, hp, h⟩ := l21LabelingFixedSpan_mem_NP 4 le_rfl
  refine ⟨p, R, hp, (h _).mp ?_, fun w hw => ?_⟩
  · let : DecidableRel (Graph t).Adj := fun u v =>
      decidable_of_iff _ (SimpleGraph.fromRel_adj _ u v).symm
    simp only [l21LabelingFixedSpanDec, bitDecode_bitEncode, decide_eq_true_eq]
    exact ⟨by unfold WellFormed; decide, ![0, 2, 4], by unfold IsL21Labeling; decide⟩
  · have hm : ¬ WellFormed bad := by unfold WellFormed; decide
    apply Bool.eq_false_iff.mpr
    intro hr
    have ha := (h _).mpr ⟨w, hw, hr⟩
    simp [l21LabelingFixedSpanDec, bitDecode_bitEncode, hm] at ha

-- The four leaves of a star need distinct labels. Together with the center they exhaust
-- all five labels, leaving no gap next to the center's label.
example :
    let star : L21LabelingFixedSpanInstance := (5, [(0, 1), (2, 0), (0, 3), (4, 0)])
    ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
      MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧ WellFormed star ∧
      ∀ w : List Bool, w.length ≤ p.eval (bitEncode star).length →
        R (bitEncode star, w) = false := by
  intro star
  obtain ⟨p, R, hp, h⟩ := l21LabelingFixedSpan_mem_NP 4 le_rfl
  refine ⟨p, R, hp, by unfold WellFormed; decide, fun w hw => Bool.eq_false_iff.mpr ?_⟩
  intro hr
  have ha := (h _).mpr ⟨w, hw, hr⟩
  simp only [l21LabelingFixedSpanDec, bitDecode_bitEncode, decide_eq_true_eq] at ha
  obtain ⟨-, f, hedges, htwo⟩ := ha
  let : DecidableRel (Graph star).Adj := fun u v =>
    decidable_of_iff _ (SimpleGraph.fromRel_adj _ u v).symm
  have edge : ∀ u : Fin 5, u ≠ 0 → (Graph star).Adj 0 u := by decide
  have sep (u : Fin 5) (hu : u ≠ 0) := hedges 0 u (edge u hu)
  have inj : Function.Injective f := by
    intro u v he
    by_cases hu : u = 0
    · subst u
      by_contra hv
      have := sep v (Ne.symm hv)
      rw [he] at this
      omega
    by_cases hv : v = 0
    · subst v
      have := sep u hu
      rw [he] at this
      omega
    exact by_contra fun hne => htwo u v 0 hne (edge u hu).symm (edge v hv) he
  obtain ⟨a, ha⟩ := Finite.surjective_of_injective inj (if f 0 = 0 then 1 else f 0 - 1)
  have near : (f a).val + 1 = (f 0).val ∨ (f 0).val + 1 = (f a).val := by
    rw [ha]
    generalize f 0 = j
    revert j
    decide
  have hn : a ≠ 0 := by rintro rfl; omega
  have := sep a hn
  omega

end CSLibExtTest.Complexity.NPComplete.L21LabelingFixedSpanMemNP
