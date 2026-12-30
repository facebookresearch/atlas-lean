/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FlipDistancePointSetTriangulationHardness.CapCell
public import CSLibExt.Complexity.NPComplete.FlipDistancePointSetTriangulationHardness.Ladder
public import CSLibExt.Complexity.NPComplete.FlipDistancePointSetTriangulationHardness.Patch

/-!
# The small point set for a protected walk

Retain the two ends of every cap and the four corners of every lens. At most one
additional vertex is retained, the hub being processed. No particular enumeration is
needed for intermediate walks: only the coordinate list and the two size bounds matter.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Hardness

open Internal.Geometry

variable {n : ℕ} {t : Coeff n} {I : Instance} {u : Fin n} {w : Option (Fin n)}

/-- The points retained with the optional exposed hub `w`. -/
def Keep (w : Option (Fin n)) (p : Vertex n) :=
  (∃ u, p = tip u 0 ∨ p = tip u (lastPos n) ∨ (w = some u ∧ p = tip u 1)) ∨
    ∃ e, Corner e p

/-- A cap point is retained exactly at an end or at the exposed hub. -/
theorem keep_tip (w : Option (Fin n)) (u : Fin n) (i : Pos n) : Keep w (tip u i) ↔
    i = 0 ∨ i = lastPos n ∨ (w = some u ∧ i = 1) := by
  have hn (e : Slot n) : ¬ Corner e (tip u i) := by simp [Corner, tip, corner, rowPt]
  simp only [Keep, tip_eq, hn, exists_false, or_false]
  constructor
  · rintro ⟨v,⟨rfl,h⟩ | ⟨rfl,h⟩ | ⟨hw,rfl,h⟩⟩
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr ⟨hw,h⟩)
  · rintro (h | h | ⟨hw,h⟩)
    · exact ⟨u,.inl ⟨rfl,h⟩⟩
    · exact ⟨u,.inr (.inl ⟨rfl,h⟩)⟩
    · exact ⟨u,.inr (.inr ⟨hw,rfl,h⟩)⟩

/-- A row point is retained exactly when it is at an end. -/
theorem keep_row (w : Option (Fin n)) (e : Slot n) (r : Bool) (i : Step n) :
    Keep w (rowPt e r i) ↔ ∃ s, i = endAt n s := by
  simp [Keep, Corner, corner, tip, rowPt]

private theorem keep_card (w : Option (Fin n)) (hn : 2 ≤ n) [Fintype {p // Keep w p}] :
    3 ≤ Fintype.card {p // Keep w p} ∧ Fintype.card {p // Keep w p} ≤ coreBound n := by
  let f : Fin n × Bool → {p // Keep w p} := fun x =>
    ⟨tip x.1 (if x.2 then lastPos n else 0), (keep_tip _ _ _).mpr (by split <;> simp)⟩
  have hi : Function.Injective f := by
    rintro ⟨u,r⟩ ⟨v,s⟩ h
    have h' := congrArg Subtype.val h
    have hne : lastPos n ≠ 0 := by unfold lastPos; simp
    cases r <;> cases s <;> simp [f,hne,Ne.symm hne] at h' <;> simp [h']
  have hlo := Fintype.card_le_of_injective _ hi
  rw [Fintype.card_prod,Fintype.card_bool,Fintype.card_fin] at hlo
  refine ⟨by omega,?_⟩
  let extra : Vertex n := match w with
    | none => tip ⟨0,by omega⟩ 0
    | some u => tip u 1
  have hextra : Keep w extra := by
    unfold extra
    split
    · exact .inl ⟨_,.inl rfl⟩
    · exact .inl ⟨_,.inr (.inr ⟨rfl,rfl⟩)⟩
  let g : (Fin n × Bool) ⊕ (Slot n × Bool × Bool) ⊕ Unit → {p // Keep w p} :=
    Sum.elim f (Sum.elim (fun x => ⟨corner x.1 x.2.1 x.2.2,.inr ⟨x.1,x.2.1,x.2.2,rfl⟩⟩)
      (fun _ => ⟨extra,hextra⟩))
  have onto : Function.Surjective g := by
    rintro ⟨p,hp⟩
    rcases hp with ⟨u,rfl | rfl | ⟨hw,rfl⟩⟩ | ⟨e,r,s,rfl⟩
    · exact ⟨.inl (u,false),rfl⟩
    · exact ⟨.inl (u,true),rfl⟩
    · refine ⟨.inr (.inr ()),Subtype.ext ?_⟩
      simp [g, extra, hw]
    · exact ⟨.inr (.inl (e,r,s)),rfl⟩
  have hu := Fintype.card_le_of_surjective _ onto
  simp only [Fintype.card_sum,Fintype.card_prod,Slot,Fintype.card_fin,Fintype.card_bool,
    Fintype.card_unit] at hu
  unfold coreBound
  omega

/-- A numbered core with exactly the retained points in their original positions,
containing at least three vertices and at most `coreBound n`. -/
structure Core (M : Model t I) (w : Option (Fin n)) where
  small : Instance
  embed : Fin small.1 ↪ Fin I.1
  coords : ∀ a, pts I (embed a) = pts small a
  image : ∀ p, M.idx p ∈ Set.range embed ↔ Keep w p
  three : 3 ≤ small.1
  size : small.1 ≤ coreBound n

/-- Every model with at least two source vertices admits a core for each exposure
state, using `Fintype.equivFin` to enumerate the retained points. -/
theorem Model.has_core (M : Model t I) (w : Option (Fin n)) (hn : 2 ≤ n) :
    Nonempty (Core M w) := by
  classical
  let A := {p // Keep w p}
  let m := Fintype.card A
  let f := (Fintype.equivFin A).symm
  let g : Fin m ↪ Fin I.1 := ⟨fun i => M.idx (f i).val,
    fun _ _ h => f.injective (Subtype.ext (M.idx.injective h))⟩
  let xy (i : Fin m) := I.2.1.getD (g i).val ((0,0),(0,0))
  have h := keep_card w hn
  refine ⟨⟨(m,List.ofFn xy,[],[],0),g,?_,?_,h.1,h.2⟩⟩
  · intro a
    have ha : a.val < (List.ofFn xy).length := by rw [List.length_ofFn]; exact a.isLt
    have he : (List.ofFn xy).getD a.val ((0,0),(0,0)) = xy a := by
      rw [List.getD_eq_getElem _ _ ha,List.getElem_ofFn]
    simp only [pts, ConstrainedTriangulation.point, ConstrainedTriangulation.coord, pointSet, he]
    rfl
  · intro p
    constructor
    · rintro ⟨a,ha⟩
      exact M.idx.injective ha ▸ (f a).property
    · intro hp
      obtain ⟨a,ha⟩ := f.surjective ⟨p,hp⟩
      exact ⟨a,congrArg M.idx (congrArg Subtype.val ha)⟩

namespace Core

variable {M : Model t I} (C : Core M w)

include C in
/-- A full configuration admitting a core has at least three points. -/
theorem three_full : 3 ≤ I.1 := by
  have h := Fintype.card_le_of_injective _ C.embed.injective
  rw [Fintype.card_fin, Fintype.card_fin] at h
  exact C.three.trans h

/-- General position is inherited by a numbered core. -/
theorem gp (h : GeneralPosition (pts I)) : GeneralPosition (pts C.small) := by
  constructor
  · intro a b he
    rw [← C.coords, ← C.coords] at he
    exact C.embed.injective (h.1 he)
  · intro a b c hab hbc hac
    rw [← C.coords, ← C.coords, ← C.coords]
    exact h.2 _ _ _ (C.embed.injective.ne hab) (C.embed.injective.ne hbc)
      (C.embed.injective.ne hac)

end Core

end MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Hardness
