/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.SetTheory.DushnikMiller

/-!
# Tests for the Dushnik–Miller theorem

Star colourings force each of the two outcomes. The colour-zero outcome is tested
at `ℵ₁`, and the countable colour-one outcome at the singular cardinal `ℵ_ω`.

## References

* J. D. Monk, *Notes on Set Theory*, University of Colorado Boulder,
  July 22, 2024 edition, Chapter 12, Theorem 12.58 (Dushnik, Miller).
-/

open Cardinal Set MetaMathlibExt

namespace MathlibExtTest.SetTheory.DushnikMiller

private noncomputable def color (b : Bool) : (2 : Cardinal.{0}).ord.ToType :=
  Ordinal.ToType.mk ⟨if b then 1 else 0, by cases b <;> simp⟩

private noncomputable def star (κ : Cardinal.{0}) (p : κ.ord.ToType) (b : Bool)
    (s : {s : Set κ.ord.ToType // #s = 2}) : (2 : Cardinal.{0}).ord.ToType := by
  classical
  exact if p ∈ s.val then color b else color (!b)

private theorem star_outcome (κ : Cardinal.{0}) (hκ : ℵ₀ ≤ κ)
    (p : κ.ord.ToType) (b : Bool) :
    ∃ H : Set κ.ord.ToType, #H = (if b then κ else ℵ₀) ∧ p ∉ H ∧
      ∀ s : {s : Set κ.ord.ToType // #s = 2}, s.val ⊆ H →
        star κ p b s = color (!b) := by
  classical
  let c := star κ p b
  obtain ⟨a, H, hH, hc⟩ := (dushnik_miller κ hκ).2.2 c
  have hHi : H.Infinite := aleph0_le_mk_set.mp (by
    rw [hH]
    dsimp only
    split_ifs
    · exact hκ
    · exact le_rfl)
  obtain ⟨x, hx, y, hy, hxy⟩ := (hHi.sdiff (finite_singleton p)).nontrivial
  have hxp : x ≠ p := by simpa using hx.2
  have hyp : y ≠ p := by simpa using hy.2
  let s : {s : Set κ.ord.ToType // #s = 2} :=
    ⟨{x, y}, by simp [hxy, one_add_one_eq_two]⟩
  have hs : s.val ⊆ H := by simpa [s, insert_subset_iff] using And.intro hx.1 hy.1
  have ha : color (!b) = a := by
    simpa [c, star, s, Ne.symm hxp, Ne.symm hyp] using hc s hs
  have hne : color b ≠ color (!b) := by
    intro he
    have hi := congrArg (fun a ↦ a.toOrd.val) he
    cases b <;> simp [color, Ordinal.ToType.toOrd] at hi
  refine ⟨H, ?_, ?_, fun s hs ↦ (hc s hs).trans ha.symm⟩
  · rw [← ha] at hH
    cases b <;> simpa [color, Ordinal.ToType.toOrd] using hH
  · intro hp
    obtain ⟨z, hz, hzp⟩ := hHi.nontrivial.exists_ne p
    let t : {s : Set κ.ord.ToType // #s = 2} :=
      ⟨{p, z}, by simp [Ne.symm hzp, one_add_one_eq_two]⟩
    have ht : t.val ⊆ H := by simpa [t, insert_subset_iff] using And.intro hp hz
    have hh : color b = a := by simpa [c, star, t] using hc t ht
    exact hne (hh.trans ha.symm)

example (p : (ℵ₁ : Cardinal.{0}).ord.ToType) :
    ∃ H : Set (ℵ₁ : Cardinal.{0}).ord.ToType, #H = ℵ₁ ∧ p ∉ H ∧
      ∀ s : {s : Set (ℵ₁ : Cardinal.{0}).ord.ToType // #s = 2}, s.val ⊆ H →
        star ℵ₁ p true s = color false := by
  simpa using star_outcome ℵ₁ (aleph0_le_aleph 1) p true

example (p : (ℵ_ Ordinal.omega0 : Cardinal.{0}).ord.ToType) :
    ∃ H : Set (ℵ_ Ordinal.omega0 : Cardinal.{0}).ord.ToType, #H = ℵ₀ ∧ p ∉ H ∧
      ∀ s : {s : Set (ℵ_ Ordinal.omega0 : Cardinal.{0}).ord.ToType // #s = 2}, s.val ⊆ H →
        star (ℵ_ Ordinal.omega0) p false s = color true := by
  simpa using star_outcome (ℵ_ Ordinal.omega0) (aleph0_le_aleph _) p false

end MathlibExtTest.SetTheory.DushnikMiller
