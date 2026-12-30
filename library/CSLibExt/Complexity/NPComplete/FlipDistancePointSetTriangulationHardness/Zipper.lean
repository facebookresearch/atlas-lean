/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FlipDistancePointSetTriangulationHardness.BridgePath
public import CSLibExt.Complexity.NPComplete.FlipDistancePointSetTriangulationHardness.Expose

/-!
# Changing one path in a drawing

For fixed cap thresholds and a fixed exterior, changing one bit removes only bridges
on that path. When the hub is joined to both near corners, traverse the two paths to
their common fan.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Hardness.Model

open Internal.Geometry

variable {n : ℕ} {I : Instance} {t : Coeff n} (M : Model t I) (e : Slot n)
  (w : Option (Fin n)) (q : Fin n → Pos n) (G : Graph I) {b c : Slot n → Bool}

/-- In clean coordinates and general position the drawing contains each directed edge
of the selected local lens filling. -/
theorem contains (ht : Clean t) (gp : GeneralPosition (pts I)) (x y : Fin I.1)
    (h : M.filled e (b e) x y) : (M.draw w q b G).Adj x y := by
  exact .inl (to_bundle (E := M.piece w q b) (r := .inr e)
    ((M.tiling e (b e) ht gp).ends _ _ h).1 h)

private theorem diff (h : ∀ f, f ≠ e → b f = c f) (z : Sym2 (Fin I.1))
    (hz : z ∈ (M.draw w q b G).edgeSet) (hn : z ∉ (M.draw w q c G).edgeSet) :
    ∃ i j, PathPair (b e) i j ∧ z = s(M.atStep e true i, M.atStep e false j) := by
  have lost {x y} (r) (he : M.piece w q b r x y) (hh : ¬ M.piece w q c r x y) :
      M.Middle e (b e) x y := by
    cases r with
    | inl => exact (hh he).elim
    | inr f =>
      by_cases hf : f = e
      · subst f; exact he.resolve_left (fun h' => hh (.inl h'))
      · rw [piece,h _ hf] at he
        exact (hh he).elim
  induction z using Sym2.inductionOn with
  | _ x y =>
    have ha := (M.draw w q b G).mem_edgeSet.mp hz
    have hs := ha.ne
    have hn' : ¬ (M.draw w q c G).Adj x y := hn
    rcases ha with hi | ha
    · obtain ⟨r,he|he⟩ := from_bundle hi
      · obtain ⟨i,j,hp,rfl,rfl⟩ := lost r he (fun h' => hn' (.inl (to_bundle hs h')))
        exact ⟨i,j,hp,rfl⟩
      · obtain ⟨i,j,hp,rfl,rfl⟩ := lost r he
          (fun h' => hn' (.inl (to_bundle hs.symm h').symm))
        exact ⟨i,j,hp,Sym2.eq_swap⟩
    · exact (hn' (.inr ha)).elim

/-- Two triangulated drawings in clean coordinates and general position differing only
at `e` can be joined in at most four row lengths if both contain the two spokes at the
selected end. This uses the two traversals of `Ready.join`. -/
theorem zipper (s : Bool) (ht : Clean t) (gp : GeneralPosition (pts I))
    (h : ∀ f, f ≠ e → b f = c f) (hb : IsTriangulation I (M.draw w q b G))
    (hc : IsTriangulation I (M.draw w q c G)) (jb : M.Joined e s (M.draw w q b G))
    (jc : M.Joined e s (M.draw w q c G)) :
    Moves I (M.draw w q b G) (M.draw w q c G) (4 * span n) := by
  by_cases he : b e = c e
  · have eq : b = c := funext fun f => by
      by_cases hf : f = e
      · exact hf.symm ▸ he
      · exact h f hf
    subst c
    exact ⟨.nil,Nat.zero_le _⟩
  have r := M.ready e s (b e) ht jb (M.contains e w q G ht gp)
  have r' := M.ready e s (c e) ht jc (M.contains e w q G ht gp)
  have hr : (s == c e) = !(s == b e) := by
    revert he
    cases s <;> cases b e <;> cases c e <;> decide
  rw [hr,Bool.not_not] at r'
  apply Ready.join gp hb hc r r'
  exact fun z hz hn => (M.path_order e s (b e) z).mp (M.diff e w q G h z hz hn)

end MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Hardness.Model
