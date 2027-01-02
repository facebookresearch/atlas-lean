/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.WiegoldNormalRank.CutMatching
public import MathlibExt.GroupTheory.WiegoldNormalRank.SignedRimIndex

/-!
# The Euler count of the pieces obtained by cutting all true rim turns

Instead of counting monochromatic regions before smoothing, cut only along arcs whose ends are
on the relator rims. A closed interface is not a cut and makes no extra disk contribution. Every
resulting component meets the exterior. Edges removed in contracting the chosen arcs carry the
identity on both sides. The original interior-face words remain unchanged.
-/

namespace MathlibExt.GroupTheory.WiegoldNormalRank.Ribbon

open Equiv.Perm MetaMathlibExt

variable {D T G : Type*} [Fintype D] [DecidableEq D] [Fintype T] [Group G]

/-- The residual labelled map after opening the chosen terminals. Its unchanged face circuits
away from the terminals are controlled by `off_terminal`; its new total Euler count is exact. -/
public structure Opened (p q : Equiv.Perm D) (old es : List (Band D)) (lab : D → G)
    (endAt : T → D) (m : Equiv.Perm T) (boundary : D → Prop) (polygons holes : ℕ) : Prop where
  /-- Remaining edges are a partial matching. -/
  separate : Separate es
  /-- Residual edges retain inverse labels. -/
  inverse : ∀ e ∈ es, lab e.val.1 * lab e.val.2 = 1
  /-- Marks not attached to an edge carry the identity. -/
  gap : ∀ d, (∀ e ∈ es, d ∉ ends e) → lab d = 1
  /-- Only original edges remain. -/
  sublist : es.Sublist old
  /-- At an incoming rim corner continue just after its mate. -/
  at_terminal (t : T) : q (endAt t) = p (endAt (m t))
  /-- All other face steps are literally unchanged. -/
  off_terminal (d : D) : d ∉ Set.range endAt → q d = p d
  /-- No closed component was created in cutting. -/
  touches (d : D) : ∃ z, boundary z ∧ (sew (disks q) es).cc d z
  /-- Sum of the Euler contributions after cutting one arc per pair, before capping any holes. -/
  euler : 2 * (cycleQuotientCount (pairing es * q) + polygons + holes) =
    2 * (es.length + 1) + Fintype.card T

private theorem open_chosen (p : Equiv.Perm D) (es cs : List (Band D)) (lab : D → G)
    (hd : Separate es) (hp : ∀ e ∈ es, lab e.val.1 * lab e.val.2 = 1)
    (gap : ∀ d, (∀ e ∈ es, d ∉ ends e) → lab d = 1) (sub : cs.Sublist es)
    (neutral : ∀ e ∈ cs, lab e.val.1 = 1 ∧ lab e.val.2 = 1)
    (f : T → D) (inj : Function.Injective f) (m : Equiv.Perm T) (inv : Function.Involutive m)
    (nf : ∀ x, m x ≠ x)
    (mates : ∀ x y, (sew (disks (pairing es * p)) cs).cc (f x) (f y) ↔ y = x ∨ y = m x)
    (boundary : D → Prop) (hb : ∃ d, boundary d) (hb' : ∀ d, boundary d → boundary (p d))
    (ht : ∀ x, boundary (f x)) (hc : (sew (disks p) es).cc = ⊤) (polygons holes : ℕ)
    (hχ : cycleQuotientCount (pairing es * p) + polygons + holes = es.length + 1) :
    ∃ q rr, Opened p q es rr lab f m boundary polygons holes := by
  obtain ⟨rr, hi, hg, cc, hv, hclass⟩ := contract_chosen p lab es cs hd (hd.nodup.sublist sub)
    sub.subset neutral
  have same (x y : T) : (pairing rr * p).SameCycle (f x) (f y) ↔ y = x ∨ y = m x := by
    change SameCycle.setoid (pairing rr * p) _ _ ↔ _
    rw [hclass]; exact mates x y
  obtain ⟨q, hq, fix, he⟩ := cut_matching p rr f inj m inv nf same
  refine ⟨q, rr, hd.sublist hi, fun e h ↦ hp e (hi.subset h), ?_, hi, hq, fix, ?_, by omega⟩
  · intro d ho
    by_cases h : ∃ e ∈ es, d ∈ ends e
    · obtain ⟨e, he, hm⟩ := h
      have hh := hg e he (fun hc ↦ ho e hc hm)
      simp only [ends, List.mem_cons, List.not_mem_nil, or_false] at hm
      exact hm.elim (fun h ↦ h ▸ hh.1) (fun h ↦ h ▸ hh.2)
    · exact gap d (fun e he hd ↦ h ⟨e, he, hd⟩)
  · exact every_piece_meets_boundary p q rr boundary hb hb'
      (fun d hd ↦ fix d (fun ⟨t, ht'⟩ ↦ hd (ht' ▸ ht t))) (cc.trans hc)

/-- A patch dart is exterior precisely when it is a copy on the outer or relator circles. -/
@[expose] public def exteriorDart {D : Type*} (ss : List (Band D)) : PatchDart ss → Prop
  | .inr (.inr _) => True
  | _ => False

/-- The cut-open piece data, packaged before specialization to a dependent occurrence type. -/
@[expose] public def OpenPatch {D : Type*} [Fintype D] [DecidableEq D] {A : Type*} [Group A]
    (ss arcs : List (Band D)) (bs : List (Border ss)) (b : Equiv.Perm D)
    (out : Equiv.Perm (Border ss))
    (lab : D → Syllable A) (f : T → PatchDart ss) (m : Equiv.Perm T) (polygons holes : ℕ) : Prop :=
  ∃ q rr, Opened (patchSuccessor ss arcs b out) q (patchEdges ss arcs bs) rr (patchLabel ss lab) f m
    (exteriorDart ss) polygons holes

private theorem open_patch {D : Type*} [Fintype D] [DecidableEq D] {A : Type*} [Group A]
    (ss arcs : List (Band D)) (bs : List (Border ss)) (hs : Separate ss) (ha : Separate arcs)
    (hb : bs.Nodup) (hall : ∀ o, o ∈ bs) (b : Equiv.Perm D) (out : Equiv.Perm (Border ss))
    (lab : D → Syllable A) (seams : ∀ e ∈ ss, (lab e.val.1).1 = (lab e.val.2).1 ∧
      (lab e.val.1).2 * (lab e.val.2).2 = 1) (f : T → PatchDart ss) (inj : Function.Injective f)
    (m : Equiv.Perm T) (inv : Function.Involutive m) (nf : ∀ x, m x ≠ x)
    (mates : ∀ x y, (sew (disks (patchVertexPerm ss arcs bs b out)) (patchChords ss arcs)).cc
      (f x) (f y) ↔ y = x ∨ y = m x) (nonempty : Nonempty (Border ss))
    (hf : ∀ x, exteriorDart ss (f x))
    (hc : (sew (disks (patchSuccessor ss arcs b out)) (patchEdges ss arcs bs)).cc = ⊤) (faces k : ℕ)
    (hχ : patchVertexCount ss arcs bs b out + faces + k = (patchEdges ss arcs bs).length + 1) :
    OpenPatch ss arcs bs b out lab f m faces k := by
  apply open_chosen _ _ (patchChords ss arcs) _ (patchEdges_separate ss arcs bs hs ha hb)
    (patch_edges_inverse ss arcs bs lab seams) (patch_gap _ _ _ hall _) (patchChords_sublist ..)
    _ f inj m inv nf mates _ _ _ hf hc _ _ hχ
  · apply (patchChords_forall (ss := ss) (arcs := arcs)
      (R := fun u v ↦ patchLabel ss lab u = 1 ∧ patchLabel ss lab v = 1)).mpr
    exact fun _ _ ↦ ⟨rfl, rfl⟩
  · exact ⟨.inr (.inr (Classical.choice nonempty)), trivial⟩
  · rintro (d | (d | d)) h <;> exact h

end MathlibExt.GroupTheory.WiegoldNormalRank.Ribbon

namespace MathlibExt.GroupTheory.WiegoldNormalRank

open Ribbon Monoid.Coprod

variable {A : Type*} [Group A] {n : ℕ} {s r : Fin n → ℕ}

/-- Open the named ear layout along a matching realized by its true rim turns. No condition on
zero-degree unnormalized color regions is imposed. -/
public theorem open_named {lab : CutDart s r → Syllable A} {arcs : List (Band (CutDart s r))}
    {fs : List (List (CutDart s r))} (layout : EarLayout lab (cutDarts s r) arcs fs) (hn : 0 < n)
    (hs : ∀ i, 0 < s i) (hr : ∀ i, 0 < r i)
    (seams : ∀ e ∈ stemBands s r, (lab e.val.1).1 = (lab e.val.2).1 ∧
      (lab e.val.1).2 * (lab e.val.2).2 = 1) (m : Equiv.Perm (RimJunctures r))
    (inv : Function.Involutive m) (nf : ∀ x, m x ≠ x) (routes : ∀ x,
      TurnRoute (pairing arcs) (joinCorners s r hr) (rimCorner s x) (rimCorner s (m x))) :
    OpenPatch (stemBands s r) arcs (borderList s r) (cutDarts s r).formPerm (borderOrder s r) lab
      (exteriorCorner s) m fs.length n := by
  have inj : Function.Injective (exteriorCorner s (r := r)) := by
    rintro ⟨i, u⟩ ⟨k, z⟩ h
    have eq := Sum.inr_injective ((borderNames s r).symm.injective
      (Sum.inr_injective (Sum.inr_injective h)))
    obtain rfl : i = k := congrArg Sigma.fst eq
    exact congrArg (Sigma.mk i) (Subtype.ext (by simpa using eq))
  have nonempty : Nonempty (Border (stemBands s r)) := ⟨outerAt s r ⟨0, hn⟩⟩
  apply open_patch _ _ _ (separate_stemBands s r) (layout.separate (cutDarts_nodup ..))
    (borderList_nodup ..) (borderList_full s r) _ _ _ seams _ inj m inv nf
    (fun x y ↦ chordVertex_pair layout hn hs hr m routes (x := x) (y := y)) nonempty
    (fun _ ↦ trivial) (named_connected s r layout hn)
  obtain ⟨_, hf, he⟩ := named_euler s r lab arcs fs layout hn hs hr
  omega

/-- Signed primitive-word index realized by a true rim juncture, as an element of the *finite*
set on which the stacking values are injective. -/
@[expose] public def traceIndex (r : Fin n → ℕ) (k : Fin n → ℤ) (N : ℕ) (h : 0 < N)
    (x : RimJunctures r) : Fin N := ⟨rimIndex N (k x.1) x.2.val.val, by
      unfold rimIndex; split <;> exact Nat.mod_lt _ h⟩

/-- On the minimum expression the same matching simultaneously admits the cut count, has
strictly different stacking values at every pair, and runs between the actual exterior corners. -/
public theorem strict_open_matching (w : List (Syllable A)) (hw : Phase false w false)
    (pw : 0 < w.length) (even : w.length % 2 = 0) (a : A) (k : Fin n → ℤ)
    (st : Fin n → List (Syllable A)) (hst : ∀ i, Phase true (st i) false)
    (hn : 0 < n) (hs : ∀ i, 0 < (st i).length)
    (hm : ∀ ds : List (ConjugateFactor (A ∗ A)),
      (ds.map (factorValue (spellingValue w))).prod = inl a → n ≤ ds.length)
    {X : Type*} (height : Fin w.length → X) (hinj : Function.Injective height) :
    let ri (i : Fin n) := paddedRim w (k i)
    let s (i : Fin n) := (st i).length
    let r (i : Fin n) := (ri i).length
    let lab := cutLabel (fun i ↦ if i.val = 0 then a⁻¹ else 1) st ri
    let idx := traceIndex r k w.length pw
    ∀ arcs fs, EarLayout lab (cutDarts s r) arcs fs → ∃ m : Equiv.Perm (RimJunctures r),
      Function.Involutive m ∧ (∀ x, height (idx x) ≠ height (idx (m x))) ∧
      OpenPatch (stemBands s r) arcs (borderList s r) (cutDarts s r).formPerm (borderOrder s r) lab
        (exteriorCorner s) m fs.length n := by
  intro ri s r lab idx arcs fs layout
  have hr (i : Fin n) : 0 < r i := by unfold r ri paddedRim; split <;> simp
  obtain ⟨m, inv, route, path⟩ := neutral_rim_matching layout hn hs hr
  let outer (i : Fin n) := if i.val = 0 then a⁻¹ else 1
  have col (d : CutDart s r) : (lab ((pairing arcs) d)).1 ≠ (lab d).1 := by
    obtain ⟨e, he, hd⟩ := List.mem_flatMap.mp (layout.cover.mem_iff.mpr (mem_cutDarts _ _ d))
    obtain ⟨h₁, h₂⟩ := pairing_pair (layout.separate (cutDarts_nodup ..)) he
    simp only [ends, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · rw [h₁]; exact (layout.opposite e he).symm
    · rw [h₂]; exact layout.opposite e he
  have neq (x : RimJunctures r) : idx x ≠ idx (m x) := by
    intro h
    have hc := (route x).opposite (fun d ↦ (lab d).1) col
      (joinCorners_opposite outer st ri hst (fun i ↦ rim_phase hw (k i)) hr)
    exact matched_indices_ne w hw pw even a k st hn hs hm arcs fs layout x (m x) hc.symm
      (path x) (congrArg Fin.val h)
  exact ⟨m, inv, fun x ↦ hinj.ne (neq x), open_named layout hn hs hr
    (fun _ he ↦ stemBand_labels outer st ri he) m inv (fun x h ↦ neq x (congrArg idx h.symm)) route⟩

end MathlibExt.GroupTheory.WiegoldNormalRank
