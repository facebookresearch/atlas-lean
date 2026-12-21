/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.KoetheConjecture

/-! # Consequences of the negation of Köthe's conjecture -/

namespace MathlibExtTest.Algebra.KoetheConjecture

open MathlibExt.Algebra.KoetheConjectureWanted

example :
    ∃ (R : Type) (_ : Ring R) (L : AddSubgroup R), L ≠ ⊥ ∧
      (∀ x ∈ L, IsNilpotent x) ∧
      (((∀ r x : R, x ∈ L → r * x ∈ L) ∧ ∃ r x : R, x ∈ L ∧ x * r ∉ L) ∨
        ((∀ r x : R, x ∈ L → x * r ∈ L) ∧ ∃ r x : R, x ∈ L ∧ r * x ∉ L)) ∧
      ∀ I : TwoSidedIdeal R, (∀ x ∈ I, IsNilpotent x) → I = ⊥ := by
  classical
  by_contra h
  apply conjecture_refuted
  intro R inst I L hside hnil
  by_contra hL
  have hproper (hl : ∀ r x : R, x ∈ L → r * x ∈ L)
      (hr : ∀ r x : R, x ∈ L → x * r ∈ L) : False := by
    let K := TwoSidedIdeal.mk' (L : Set R) L.zero_mem L.add_mem L.neg_mem
      (fun {_ _} hx => hl _ _ hx) (fun {_ _} hx => hr _ _ hx)
    have hK : K = ⊥ := I K fun x hx => hnil x ((TwoSidedIdeal.mem_mk' ..).mp hx)
    apply hL
    apply eq_bot_iff.mpr
    intro x hx
    have hx' : x ∈ K := (TwoSidedIdeal.mem_mk' ..).mpr hx
    simpa [hK] using hx'
  refine h ⟨R, inst, L, hL, hnil, ?_, I⟩
  rcases hside with hl | hr
  · refine Or.inl ⟨hl, ?_⟩
    by_contra hn
    exact hproper hl fun r x hx => Classical.byContradiction fun hxr => hn ⟨r, x, hx, hxr⟩
  · refine Or.inr ⟨hr, ?_⟩
    by_contra hn
    exact hproper (fun r x hx => Classical.byContradiction fun hrx => hn ⟨r, x, hx, hrx⟩) hr

end MathlibExtTest.Algebra.KoetheConjecture
