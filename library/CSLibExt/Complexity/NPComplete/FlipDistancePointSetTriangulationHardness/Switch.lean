/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FlipDistancePointSetTriangulationHardness.HubSide

/-!
# Traversal geometry in a lens

Two consecutive bridges have no numbered point strictly between them: a local index
would have to be strictly between two consecutive integers, and an exterior point is
on the same side of both. The selected hub is across each bridge from the next point.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Hardness.Model

open Internal.Geometry
open Cslib.Algorithms.Lean.Geometry (Straddles)

variable {n : ℕ} {t : Coeff n} {I : Instance} (M : Model t I) (e : Slot n)

/-- The row in the order starting at the specified end. -/
abbrev rail (s r : Bool) (i : Step n) := M.atStep e r (travel s i)

private theorem adjacent_blank (ht : Clean t) (r : Bool) (j : Step n) (i : Fin (span n)) :
    Blank (pts I) (M.atStep e (!r) j) (M.atStep e r i.castSucc) (M.atStep e r i.succ) := by
  apply blank_of_sides
  · rw [← orient_cyclic]
    have ha := M.across e ht r (Fin.castSucc_lt_succ (i := i)) j
    cases r
    · exact ne_of_gt ha
    · exact ne_of_lt ha
  intro x h
  by_cases hx : x ∈ M.chain e
  · obtain ⟨s,k,rfl⟩ := M.chain_cases e hx
    cases r
    · simp only [Bool.not_false, Straddles, (M.bridge_sign e ht _ _ _ _).1,
        (M.bridge_sign e ht _ _ _ _).2] at h
      cases s <;> simp only [Bool.false_eq_true, ↓reduceIte, Fin.lt_def, Fin.val_castSucc,
        Fin.val_succ] at h <;> omega
    · rw [orient_swap_ab _ (M.atStep e true i.castSucc),
        orient_swap_ab _ (M.atStep e true i.succ)] at h
      simp only [Bool.not_true, Straddles, neg_pos, neg_neg_iff_pos, (M.bridge_sign e ht _ _ _ _).1,
        (M.bridge_sign e ht _ _ _ _).2] at h
      cases s <;> simp only [Bool.false_eq_true, ↓reduceIte, Fin.lt_def, Fin.val_castSucc,
        Fin.val_succ] at h <;> omega
  · obtain ⟨s,hs⟩ := M.exterior_sign e ht hx
    cases r
    · have h₁ := hs j i.castSucc
      have h₂ := hs j i.succ
      cases s <;>
        simp only [Lens.Side, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at h₁ h₂ h <;>
        rcases h with h | h <;> linarith
    · have h₁ := hs i.castSucc j
      have h₂ := hs i.succ j
      rw [orient_swap_ab _ (M.atStep e true i.castSucc),
        orient_swap_ab _ (M.atStep e true i.succ)] at h
      cases s <;>
        simp only [Lens.Side, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h₁ h₂ h <;>
        rcases h with h | h <;> linarith

private theorem switch (ht : Clean t) (s r : Bool) (j : Step n) (i : Fin (span n)) :
    Crosses (pts I) (M.atStep e (!r) j) (M.rail e s r i.castSucc)
      (M.apex e s) (M.rail e s r i.succ) := by
  let p := M.atStep e (!r) j
  let a := M.rail e s r i.castSucc
  let b := M.rail e s r i.succ
  let x := M.apex e s
  have side (k : Step n) : Lens.Side (s == r)
      (Orient (pts I) p (M.atStep e r k) x) := by
    unfold p x
    cases r
    · have h := M.apex_bridge e s ht j k
      cases s <;> exact h
    · rw [orient_swap_ab]
      have h := M.apex_bridge e s ht k j
      cases s <;> simpa [Lens.Side] using h
  have rows : Lens.Side (!(s == r)) (Orient (pts I) a b p) ∧
      Lens.Side (!(s == r)) (Orient (pts I) a b x) := by
    unfold a b rail p x
    cases s
    · have h := Fin.castSucc_lt_succ (i := i)
      cases r <;> exact ⟨M.across e ht _ h j,M.apex_chord e false _ h⟩
    · have h := Fin.rev_lt_rev.mpr (Fin.castSucc_lt_succ (i := i))
      have h₁ := M.across e ht r h j
      have h₂ := M.apex_chord e true r h
      rw [orient_swap_ab,orient_swap_ab _ (M.atStep e r (travel true i.succ)) _ (M.apex e true)]
      cases r
      · exact ⟨neg_neg_iff_pos.mpr h₁,neg_neg_iff_pos.mpr h₂⟩
      · exact ⟨neg_pos.mpr h₁,neg_pos.mpr h₂⟩
  have h₁ : Lens.Side (s == r) (Orient (pts I) p a x) := side _
  have h₂ : Lens.Side (s == r) (Orient (pts I) p b x) := side _
  change Crosses (pts I) p a x b
  rw [Crosses,orient_cyclic _ p x b,orient_cyclic _ a x b,orient_swap_bc _ p b x,
    orient_swap_bc _ a b x,← orient_cyclic _ p a b]
  cases h : s == r <;> simp only [h, Lens.Side, Bool.not_true, Bool.not_false,
    Bool.false_eq_true, ↓reduceIte] at h₁ h₂ rows <;>
    simp only [Straddles,neg_pos,neg_neg_iff_pos] <;> tauto

/-- In clean coordinates the geometric conditions of `Leg` hold for either row from
the selected end, with any opposite row point as old pivot and the incident hub as new pivot. -/
theorem leg (ht : Clean t) (s r : Bool) (j : Step n) :
    Leg I (M.rail e s r) (M.atStep e (!r) j) (M.apex e s) := by
  constructor
  · intro i k h
    apply (travel_bij n s).1
    simpa [rail,atStep,rowPt] using M.idx.injective h
  · simp [apex,atStep,rowPt]
  · intro i; cases r <;> simp [rail,atStep,rowPt]
  · intro i; simp [rail,atStep,rowPt,apex]
  · intro i
    cases s
    · exact M.adjacent_blank e ht r j i
    · simp only [rail, travel, ↓reduceIte, Fin.rev_castSucc, Fin.rev_succ]
      exact (M.adjacent_blank e ht r j i.rev).last
  · exact M.switch e ht s r j

end MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Hardness.Model
