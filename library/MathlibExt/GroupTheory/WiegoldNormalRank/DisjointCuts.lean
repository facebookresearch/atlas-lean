/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.WiegoldNormalRank.RimTurns

/-!
# Disjoint vertices for the cuts along smoothed turns

Contract the ear chords, not every edge of label one. In the resulting map a true rim corner is
on the same vertex as its mate and as no third rim corner. Thus cutting one pair does not split
a vertex needed for another pair. Closed components of the ear interfaces do not touch a rim.
-/

namespace MathlibExt.GroupTheory.WiegoldNormalRank

open Ribbon Equiv.Perm MetaMathlibExt

variable {n : ℕ} {s r : Fin n → ℕ} {A : Type*} [Group A]

private theorem fixed_pair {D : Type*} [DecidableEq D] {arcs : List (Band D)} (h : Separate arcs)
    (cov : ∀ d, ∃ e ∈ arcs, d ∈ ends e) : Function.Involutive (pairing arcs) := by
  intro d
  obtain ⟨e, he, hm⟩ := cov d
  obtain ⟨hl, hr⟩ := pairing_pair h he
  simp only [ends, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl <;> simp only [hl, hr]

/-- The class at a vertex after contracting the ear chords. -/
@[expose] public noncomputable def chordVertex (s r : Fin n → ℕ)
    (arcs : List (Band (CutDart s r))) :
    Setoid (PatchDart (stemBands s r)) :=
  let ss := stemBands s r
  let _dec := patchDecEq ss
  (sew (disks (namedVertexPerm s r arcs)) (patchChords ss arcs)).cc

/-- Two exterior rim corners agree after chord contraction exactly when they are the same
corner or the two ends of the specified turn matching. -/
public theorem chordVertex_pair {lab : CutDart s r → Syllable A} {arcs : List (Band (CutDart s r))}
    {fs : List (List (CutDart s r))} (layout : EarLayout lab (cutDarts s r) arcs fs) (hn : 0 < n)
    (hs : ∀ i, 0 < s i) (hr : ∀ i, 0 < r i) (m : Equiv.Perm (RimJunctures r))
    (rt : ∀ x, TurnRoute (pairing arcs) (joinCorners s r hr) (rimCorner s x) (rimCorner s (m x)))
    {x y : RimJunctures r} :
    chordVertex s r arcs (exteriorCorner s x) (exteriorCorner s y) ↔ y = x ∨ y = m x := by
  let ss := stemBands s r
  let dec : DecidableEq (PatchDart ss) := patchDecEq ss
  let a := pairing arcs
  let j := joinCorners s r hr
  let V := namedVertexPerm s r arcs
  let R := chordVertex s r arcs
  let S := Relation.EqvGen.setoid (fun u v ↦ v = a u ∨ v = j u)
  have cov (d : CutDart s r) := List.mem_flatMap.mp (layout.cover.mem_iff.mpr (mem_cutDarts _ _ d))
  have ha := layout.separate (cutDarts_nodup ..)
  have sq := fixed_pair ha cov
  obtain ⟨v, vc, ve⟩ := vertex_bijection layout hn hs hr
  let readV (d : PatchDart ss) := v (Quotient.mk _ d)
  let name (d : PatchDart ss) := Quotient.mk S (atVertex (readV d))
  have bridge (d : CutDart s r) : S (atVertex (sourceV hs hr d)) d := by
    rcases atVertex_source hs hr d with eq | eq
    · rw [eq]
    · rw [eq]; exact S.symm' (Relation.EqvGen.rel _ _ (Or.inr rfl))
  have lift : R ≤ Setoid.ker name := by
    apply sew_cc_le.mpr
    refine ⟨fun {d e} h ↦ congrArg (fun t ↦ Quotient.mk S (atVertex (v t))) (Quotient.sound h), ?_⟩
    apply (patchChords_forall (R := Setoid.ker name)).mpr
    intro e he
    obtain ⟨h₁, h₂⟩ := pairing_pair ha he
    apply Quotient.sound
    change S (atVertex (v (Quotient.mk _ (.inr (.inl e.val.1)))))
      (atVertex (v (Quotient.mk _ (.inr (.inl e.val.2)))))
    rw [vc, vc, h₁, h₂]
    exact S.trans' (bridge _)
      (S.trans' (Relation.EqvGen.rel _ _ (Or.inl h₂.symm)) (S.symm' (bridge _)))
  have exV (t : RimJunctures r) : readV (exteriorCorner s t) = sourceV hs hr (rimCorner s t) :=
    (ve _).trans (congrArg (sourceV hs hr) (borderNames_rim s r t.1 t.2.val))
  have readEx (t : RimJunctures r) : name (exteriorCorner s t) = Quotient.mk S (rimCorner s t) :=
    Quotient.sound (show S (atVertex (readV (exteriorCorner s t))) (rimCorner s t) by
      rw [exV]; exact bridge _)
  have inj : Function.Injective (rimCorner s (r := r)) := by
    rintro ⟨i, u⟩ ⟨k, z⟩ eq
    obtain rfl : i = k := congrArg Sigma.fst eq
    exact congrArg (Sigma.mk i) (Subtype.ext (by simpa [rimCorner] using eq))
  constructor
  · intro same
    have eq : name (exteriorCorner s x) = name (exteriorCorner s y) := lift same
    rw [readEx, readEx] at eq
    have h := (rt x).only_terminals sq (joinCorners_involutive hr) (joinCorners_rim hr x)
      (joinCorners_rim hr (m x)) (joinCorners_rim hr y) (Quotient.exact eq)
    exact h.imp (fun e ↦ inj e) (fun e ↦ inj e)
  · rintro (rfl | rfl)
    · exact R.refl' _
    obtain ⟨old, app⟩ := (sew_cc_le (S := disks V) (es := patchChords ss arcs)).mp le_rfl
    have equal (u z : PatchDart ss) (h : readV u = readV z) : R u z :=
      old (Quotient.exact (v.injective h))
    let corner (d : CutDart s r) : PatchDart ss := .inr (.inl (a d))
    have value (d : CutDart s r) : readV (corner d) = sourceV hs hr d :=
      (vc _).trans (congrArg (sourceV hs hr) (sq d))
    have step (d : CutDart s r) : R (corner d) (corner (a d)) := by
      obtain ⟨e, he, hd⟩ := cov d
      have cross := (patchChords_forall (ss := ss) (arcs := arcs) (R := R)).mp app e he
      obtain ⟨h₁, h₂⟩ := pairing_pair ha he
      simp only [ends, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl <;> simp only [corner, a, h₁, h₂]
      · exact R.symm' cross
      · exact cross
    have run {d t} (w : TurnRoute a j d t) : R (corner d) (corner t) := by
      induction w with
      | one d => exact step d
      | cons d _ _ ih =>
        refine R.trans' (step _) (R.trans' (equal _ _ ?_) ih)
        rw [value, value, joinCorners_source]
    exact R.trans' (equal _ _ ((exV x).trans (value _).symm))
      (R.trans' (run (rt x)) (equal _ _ ((value _).trans (exV _).symm)))

end MathlibExt.GroupTheory.WiegoldNormalRank
