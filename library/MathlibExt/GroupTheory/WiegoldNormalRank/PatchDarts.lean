/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.WiegoldNormalRank.ColorTurns
public import MathlibExt.GroupTheory.WiegoldNormalRank.CutDarts

/-!
# Putting syllables, neutral arcs and exterior darts in one map

Each original syllable gives a segment dart. Each juncture gives a chord dart; both orientations
of a chord have label one. A segment is paired either to its inverse on a returning stem or to
an exterior dart. The three kinds of edges are disjoint by construction.
-/

namespace MathlibExt.GroupTheory.WiegoldNormalRank.Ribbon

open Monoid.Coprod Equiv.Perm

variable {D A : Type*} [DecidableEq D] [Group A]

/-- Occurrences not on a conjugator stem. -/
public abbrev Border (seams : List (Band D)) := {d : D // ∀ e ∈ seams, d ∉ ends e}

/-- The interior segment darts, interior chord darts, and exterior darts, respectively. -/
public abbrev PatchDart (seams : List (Band D)) := D ⊕ (D ⊕ Border seams)

private abbrev seg {seams : List (Band D)} (d : D) : PatchDart seams := .inl d
private abbrev turn {seams : List (Band D)} (d : D) : PatchDart seams := .inr (.inl d)
private abbrev extD {seams : List (Band D)} (d : Border seams) : PatchDart seams := .inr (.inr d)

private def liftBand {Y : Type*} (f : D → Y) (h : Function.Injective f) (e : Band D) : Band Y :=
  ⟨(f e.val.1, f e.val.2), h.ne e.property⟩

private def segBand {ss : List (Band D)} : Band D → Band (PatchDart ss) :=
  liftBand seg Sum.inl_injective

private def turnBand {ss : List (Band D)} : Band D → Band (PatchDart ss) :=
  liftBand turn (Sum.inr_injective.comp Sum.inl_injective)

private def borderBand {ss : List (Band D)} (d : Border ss) : Band (PatchDart ss) :=
  ⟨(seg d.val, extD d), Sum.inl_ne_inr⟩

/-- The ear edges that may be contracted without identifying unrelated rim turns. Stem and
exterior edges, including identity-labelled ones, are not selected. -/
public def patchChords (ss arcs : List (Band D)) : List (Band (PatchDart ss)) := arcs.map turnBand

omit [DecidableEq D] in
/-- A relation on patch darts contains all chord identifications exactly when it contains the
pair of oriented chord darts for each original band. -/
public theorem patchChords_forall {ss arcs : List (Band D)}
    {R : PatchDart ss → PatchDart ss → Prop} :
    (∀ e ∈ patchChords ss arcs, R e.val.1 e.val.2) ↔
      ∀ e ∈ arcs, R (.inr (.inl e.val.1)) (.inr (.inl e.val.2)) := by
  constructor
  · intro h e he; exact h (turnBand e) (List.mem_map_of_mem he)
  · intro h e he
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp he
    exact h a ha

/-- All edges in the assembled map: sewn stems, neutral chords, and paired exterior edges. -/
public def patchEdges (ss arcs : List (Band D)) (bs : List (Border ss)) :
    List (Band (PatchDart ss)) :=
  ss.map segBand ++ arcs.map turnBand ++ bs.map borderBand

omit [DecidableEq D] in
/-- The selected chords form a sublist of the full edge matching. -/
public theorem patchChords_sublist (ss arcs : List (Band D)) (bs : List (Border ss)) :
    (patchChords ss arcs).Sublist (patchEdges ss arcs bs) :=
  (List.sublist_append_right _ _).trans (List.sublist_append_left _ _)

omit [DecidableEq D] in
/-- A dart-disjoint band list cannot contain a repeated edge. -/
public theorem Separate.nodup {es : List (Band D)} (h : Separate es) : es.Nodup := h.imp (by
  intro a b dis eq
  subst b
  exact List.disjoint_left.mp dis List.mem_cons_self List.mem_cons_self)

omit [DecidableEq D] in
/-- Counting the edge list counts each conjugator seam and chord once, and each exposed
syllable once. No two exterior copies are counted as a separate edge. -/
public theorem patchEdges_length (ss arcs : List (Band D)) (bs : List (Border ss)) :
    (patchEdges ss arcs bs).length = ss.length + arcs.length + bs.length := by
  simp [patchEdges, Nat.add_assoc]

/-- The labels on the exterior copies read the inverses of the interior-edge labels. -/
@[expose] public def patchLabel (ss : List (Band D)) (lab : D → Syllable A) : PatchDart ss → A ∗ A
  | .inl d => syllableValue (lab d)
  | .inr (.inl _) => 1
  | .inr (.inr d) => (syllableValue (lab d.val))⁻¹

/-- A chord starting at `j` leads into the polygon containing the segment at its mate. -/
public def patchColor (ss arcs : List (Band D)) (lab : D → Syllable A) : PatchDart ss → Option Bool
  | .inl d => some (lab d).1
  | .inr (.inl j) => some (lab (pairing arcs j)).1
  | .inr (.inr _) => none

/-- The successor around an interior polygon alternates between an original syllable and a
neutral chord. The exterior successor is supplied separately and cannot affect interior turns. -/
@[expose] public def patchSuccessor (ss arcs : List (Band D)) (boundary : Equiv.Perm D)
    (external : Equiv.Perm (Border ss)) : Equiv.Perm (PatchDart ss) where
  toFun
    | .inl d => .inr (.inl (boundary d))
    | .inr (.inl j) => .inl (pairing arcs j)
    | .inr (.inr d) => .inr (.inr (external d))
  invFun
    | .inl d => .inr (.inl ((pairing arcs).symm d))
    | .inr (.inl j) => .inl (boundary.symm j)
    | .inr (.inr d) => .inr (.inr (external.symm d))
  left_inv := by rintro (d | (d | d)) <;> simp
  right_inv := by rintro (d | (d | d)) <;> simp

section Disjointness
omit [DecidableEq D]

private theorem separate_lift {Y : Type*} (f : D → Y) (hf : Function.Injective f)
    {es : List (Band D)} (hs : Separate es) : Separate (es.map (liftBand f hf)) := by
  apply List.pairwise_map.mpr
  refine hs.imp fun {a b} h ↦ List.disjoint_left.mpr ?_
  intro z hz hm
  change z ∈ (ends a).map f at hz
  change z ∈ (ends b).map f at hm
  obtain ⟨a', ha', rfl⟩ := List.mem_map.mp hz
  obtain ⟨b', hb', hh⟩ := List.mem_map.mp hm
  exact List.disjoint_left.mp h ha' ((hf hh) ▸ hb')

/-- The edge list really is a partial matching: it never uses a dart twice. -/
public theorem patchEdges_separate (ss arcs : List (Band D)) (bs : List (Border ss))
    (hs : Separate ss) (ha : Separate arcs) (hb : bs.Nodup) : Separate (patchEdges ss arcs bs) := by
  have h₁ := separate_lift (seg (seams := ss)) Sum.inl_injective hs
  have h₂ := separate_lift (turn (seams := ss)) (Sum.inr_injective.comp Sum.inl_injective) ha
  have h₃ : Separate (bs.map borderBand) := List.pairwise_map.mpr (hb.imp (by
    intro a b hab
    simp [ends, borderBand, List.disjoint_left, Subtype.coe_ne_coe.mpr hab, hab]))
  apply List.pairwise_append.mpr
  refine ⟨List.pairwise_append.mpr ⟨h₁, h₂, ?_⟩, h₃, ?_⟩
  · rintro _ hx _ hy
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hy
    simp [segBand, turnBand, liftBand, ends, List.disjoint_left]
  · rintro _ hx _ hy
    obtain ⟨d, _, rfl⟩ := List.mem_map.mp hy
    rcases List.mem_append.mp hx with h | h
    · obtain ⟨a, hm, rfl⟩ := List.mem_map.mp h
      have hn := d.property a hm
      simp [ends] at hn
      simp [segBand, liftBand, borderBand, ends, List.disjoint_left, Ne.symm hn.1, Ne.symm hn.2]
    · obtain ⟨a, _, rfl⟩ := List.mem_map.mp h
      simp [turnBand, liftBand, borderBand, ends, List.disjoint_left]

/-- Inverting a segment at a stem or exterior edge gives inverse labels; chords are neutral. -/
public theorem patch_edges_inverse (ss arcs : List (Band D)) (bs : List (Border ss))
    (lab : D → Syllable A) (hstem : ∀ e ∈ ss, (lab e.val.1).1 = (lab e.val.2).1 ∧
      (lab e.val.1).2 * (lab e.val.2).2 = 1) : ∀ e ∈ patchEdges ss arcs bs,
    patchLabel ss lab e.val.1 * patchLabel ss lab e.val.2 = 1 := by
  intro e he
  rcases List.mem_append.mp he with hin | hb
  · rcases List.mem_append.mp hin with h | h
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp h
      obtain ⟨hcol, hh⟩ := hstem s hs
      change syllableValue (lab s.val.1) * syllableValue (lab s.val.2) = 1
      unfold syllableValue
      rw [hcol]
      split <;> rw [← map_mul, hh, map_one]
    · obtain ⟨s, _, rfl⟩ := List.mem_map.mp h
      exact one_mul _
  · obtain ⟨d, _, rfl⟩ := List.mem_map.mp hb
    exact mul_inv_cancel _

end Disjointness

private theorem patchPair {ss arcs : List (Band D)} {bs : List (Border ss)}
    (hs : Separate ss) (ha : Separate arcs) (hb : bs.Nodup) :
    ∀ e ∈ patchEdges ss arcs bs, pairing (patchEdges ss arcs bs) e.val.1 = e.val.2 ∧
      pairing (patchEdges ss arcs bs) e.val.2 = e.val.1 :=
  fun _ h ↦ pairing_pair (patchEdges_separate _ _ _ hs ha hb) h

private theorem chord_step {ss arcs : List (Band D)} {bs : List (Border ss)}
    (hs : Separate ss) (ha : Separate arcs) (hb : bs.Nodup) (d : D) (hm : ∃ e ∈ arcs, d ∈ ends e) :
    pairing (patchEdges ss arcs bs) (turn d) = turn (pairing arcs d) := by
  obtain ⟨e, he, hm⟩ := hm
  have edge : turnBand (ss := ss) e ∈ patchEdges ss arcs bs :=
    List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem he))
  have h := patchPair hs ha hb _ edge
  have hv := pairing_pair ha he
  simp only [ends, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact h.1.trans (congrArg turn hv.1.symm)
  · exact h.2.trans (congrArg turn hv.2.symm)

/-- The sewn map is connected whenever the cut boundary is a single cycle. From the end of a
segment one can traverse a chord and cross to its mate to reach the next original segment.
This argument does not assume that the individual colored pieces are connected. -/
public theorem patch_connected {l : List D} {arcs ss : List (Band D)} {bs : List (Border ss)}
    (ha : Separate arcs) (hbs : ∀ o, o ∈ bs)
    (hcover : ∀ d, ∃ e ∈ arcs, d ∈ ends e) (hc : ∀ x y, l.formPerm.SameCycle x y)
    (out : Equiv.Perm (Border ss)) :
    (sew (disks (patchSuccessor ss arcs l.formPerm out)) (patchEdges ss arcs bs)).cc = ⊤ := by
  let es := patchEdges ss arcs bs
  let p := patchSuccessor ss arcs l.formPerm out
  let R := (sew (disks p) es).cc
  obtain ⟨hP, hE⟩ := (sew_cc_le (S := disks p) (es := es)).mp le_rfl
  have succ (d : PatchDart ss) : R d (p d) := hP ((SameCycle.refl p d).apply_right)
  have join (j : D) : R (turn j) (turn (pairing arcs j)) := by
    obtain ⟨e, he, hm⟩ := hcover j
    have hem : turnBand (ss := ss) e ∈ es :=
      List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem he))
    have hv := pairing_pair ha he
    simp only [ends, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · exact hv.1 ▸ hE _ hem
    · exact hv.2 ▸ R.symm' (hE _ hem)
  have square (j : D) : pairing arcs (pairing arcs j) = j := by
    obtain ⟨e, he, hm⟩ := hcover j
    obtain ⟨hx, hy⟩ := pairing_pair ha he
    simp only [ends, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl <;> simp only [hx, hy]
  have hseg : SameCycle.setoid l.formPerm ≤ Setoid.comap (seg (seams := ss)) R := by
    apply MetaMathlibExt.sameCycle_setoid_le_iff.mpr
    intro d
    have s := R.trans' (succ (seg d))
      (R.trans' (join (l.formPerm d)) (succ (turn (pairing arcs (l.formPerm d)))))
    change R (seg d) (seg (pairing arcs (pairing arcs (l.formPerm d)))) at s
    rwa [square] at s
  have toSeg (a : PatchDart ss) : ∃ d : D, R a (seg d) := by
    rcases a with d | (j | o)
    · exact ⟨d, R.refl' _⟩
    · exact ⟨_, succ (turn j)⟩
    · exact ⟨o.val, R.symm' (hE _ (List.mem_append_right _ (List.mem_map_of_mem (hbs o))))⟩
  apply Setoid.eq_top_iff.mpr
  intro x y
  obtain ⟨i, hi⟩ := toSeg x
  obtain ⟨j, hj⟩ := toSeg y
  exact R.trans' hi (R.trans' (hseg (hc i j)) (R.symm' hj))

/-- Decidable equality on the three kinds of dart, inherited from their occurrence names. -/
@[expose] public def patchDecEq (ss : List (Band D)) : DecidableEq (PatchDart ss) := inferInstance

/-- Neutral-path relation with the edge, label and successor permutations of one patch. -/
@[expose] public def patchPath (ss arcs : List (Band D)) (bs : List (Border ss))
    (b : Equiv.Perm D) (out : Equiv.Perm (Border ss)) (lab : D → Syllable A) :
    PatchDart ss → PatchDart ss → Prop :=
  NeutralPath (patchSuccessor ss arcs b out) (patchEdges ss arcs bs) (patchLabel ss lab)

/-- Opposite orientations of an ear chord are joined by that actual neutral edge. -/
public theorem patch_chord_path (ss arcs : List (Band D)) (bs : List (Border ss))
    (b : Equiv.Perm D) (out : Equiv.Perm (Border ss)) (lab : D → Syllable A) (ha : Separate arcs)
    (d : D) (h : ∃ e ∈ arcs, d ∈ ends e) :
    NeutralPath (patchSuccessor ss arcs b out) (patchEdges ss arcs bs) (patchLabel ss lab)
      (.inr (.inl d)) (.inr (.inl (pairing arcs d))) := by
  obtain ⟨e, he, hm⟩ := h
  have hh : turnBand (ss := ss) e ∈ patchEdges ss arcs bs :=
    List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem he))
  have route := NeutralPath.edge (p := patchSuccessor ss arcs b out) (lab := patchLabel ss lab)
    _ hh (by rfl)
  obtain ⟨h₁, h₂⟩ := pairing_pair ha he
  simp only [ends, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · rw [h₁]; exact route
  · rw [h₂]; exact route.symm

/-- One rotation about the terminal vertex of a patch dart. -/
@[expose] public def patchVertexPerm (ss arcs : List (Band D)) (bs : List (Border ss))
    (b : Equiv.Perm D) (out : Equiv.Perm (Border ss)) : Equiv.Perm (PatchDart ss) :=
  pairing (patchEdges ss arcs bs) * patchSuccessor ss arcs b out

/-- Every vertex cycle has a well-defined name. The exterior dart and the arriving end of a
chord read the same name as the corresponding start of an original segment. -/
public theorem patch_vertex_projection {V : Type*} (ss arcs : List (Band D))
    (hs : Separate ss) (ha : Separate arcs) (bs : List (Border ss)) (hb : bs.Nodup)
    (hbs : ∀ o, o ∈ bs) (hcov : ∀ d, ∃ e ∈ arcs, d ∈ ends e) (b : Equiv.Perm D)
    (out : Equiv.Perm (Border ss)) (v : D → V) (hv : Function.Surjective v)
    (hstem : ∀ e ∈ ss, v (b e.val.1) = v e.val.2 ∧ v (b e.val.2) = v e.val.1)
    (hrim : ∀ o : Border ss, v (b (out o).val) = v o.val) :
    let q := pairing (patchEdges ss arcs bs) * patchSuccessor ss arcs b out
    ∃ proj : Quotient (SameCycle.setoid q) → V, Function.Surjective proj ∧
      (∀ j, proj (Quotient.mk _ (.inr (.inl j))) = v (pairing arcs j)) ∧
      ∀ o, proj (Quotient.mk _ (.inr (.inr o))) = v o.val := by
  let es := patchEdges ss arcs bs
  let p := patchSuccessor ss arcs b out
  let m := pairing arcs
  let tip : PatchDart ss → V := Sum.elim (fun d ↦ v (b d))
    (Sum.elim (fun j ↦ v (m j)) (v ∘ Subtype.val))
  have square (j : D) : m (m j) = j := by
    obtain ⟨e, he, hm⟩ := hcov j
    obtain ⟨hx, hy⟩ := pairing_pair ha he
    simp only [ends, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl <;> simp only [m, hx, hy]
  have hB (o : Border ss) : pairing es (seg o.val) = extD o ∧ pairing es (extD o) = seg o.val :=
    patchPair hs ha hb _ (List.mem_append_right _ (List.mem_map_of_mem (hbs o)))
  have hS (d : D) : tip (pairing es (seg d)) = v d := by
    by_cases h : ∃ e ∈ ss, d ∈ ends e
    · obtain ⟨e, he, hm⟩ := h
      have he' : segBand (ss := ss) e ∈ es :=
        List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem he))
      obtain ⟨h₁, h₂⟩ := patchPair hs ha hb _ he'
      simp only [ends, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl
      · exact (congrArg tip h₁).trans (hstem e he).2
      · exact (congrArg tip h₂).trans (hstem e he).1
    · let o : Border ss := ⟨d, fun e he hm ↦ h ⟨e, he, hm⟩⟩
      exact congrArg tip (hB o).1
  have H : SameCycle.setoid (pairing es * p) ≤ Setoid.ker tip :=
    MetaMathlibExt.sameCycle_setoid_le_iff.mpr (by
      rintro (d | (j | o))
      · change v (b d) = tip (pairing es (turn (b d)))
        rw [chord_step hs ha hb _ (hcov _)]
        exact congrArg v (square _).symm
      · exact (hS (m j)).symm
      · change v o.val = tip (pairing es (extD (out o)))
        rw [(hB (out o)).2]
        exact (hrim o).symm)
  let proj := Quotient.lift tip (fun _ _ h ↦ H h)
  refine ⟨proj, ?_, fun _ ↦ rfl, fun _ ↦ rfl⟩
  intro y
  obtain ⟨d, rfl⟩ := hv y
  exact ⟨Quotient.mk _ (turn (m.symm d)), congrArg v (m.apply_symm_apply d)⟩

private theorem patch_interface (ss arcs : List (Band D)) (bs : List (Border ss))
    (lab : D → Syllable A) (hstem : ∀ e ∈ ss, (lab e.val.1).1 = (lab e.val.2).1) :
    let c := patchColor ss arcs lab
    ∀ e ∈ patchEdges ss arcs bs, (c e.val.1).isSome → (c e.val.2).isSome →
      c e.val.1 ≠ c e.val.2 → patchLabel ss lab e.val.1 = 1 := by
  intro c e he _ hy hn
  rcases List.mem_append.mp he with hin | hb
  · rcases List.mem_append.mp hin with h | h
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp h
      exact (hn (congrArg some (hstem s hs))).elim
    · obtain ⟨s, _, rfl⟩ := List.mem_map.mp h
      rfl
  · obtain ⟨d, _, rfl⟩ := List.mem_map.mp hb
    contradiction

omit [DecidableEq D] in
/-- A dart not covered by the patch edge list has the identity label. -/
public theorem patch_gap (ss arcs : List (Band D)) (bs : List (Border ss))
    (hb : ∀ o, o ∈ bs) (lab : D → Syllable A) (d : PatchDart ss)
    (h : ∀ e ∈ patchEdges ss arcs bs, d ∉ ends e) : patchLabel ss lab d = 1 := by
  rcases d with x | (j | o)
  · by_cases hseam : ∃ s ∈ ss, x ∈ ends s
    · obtain ⟨s, hs, hx⟩ := hseam
      have hsup : segBand (ss := ss) s ∈ patchEdges ss arcs bs :=
        List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem hs))
      have hm : seg x ∈ (ends s).map (seg (seams := ss)) := List.mem_map_of_mem hx
      exact (h _ hsup hm).elim
    · let o : Border ss := ⟨x, fun s hs hx ↦ hseam ⟨s, hs, hx⟩⟩
      have hm : borderBand o ∈ patchEdges ss arcs bs :=
        List.mem_append_right _ (List.mem_map_of_mem (hb o))
      exact (h _ hm List.mem_cons_self).elim
  · rfl
  · have hm : borderBand o ∈ patchEdges ss arcs bs :=
      List.mem_append_right _ (List.mem_map_of_mem (hb o))
    exact (h _ hm (by simp [ends, borderBand])).elim

/-- Interior runs on this specific sewn permutation give neutral paths. The only hypothesis
about labels concerns the stem partners, not paths or turns. A run avoiding the exterior edges
may pass through arbitrarily many nonidentity stem syllables. -/
public theorem patch_turn_path (ss arcs : List (Band D)) (hs : Separate ss) (ha : Separate arcs)
    (bs : List (Border ss)) (hb : bs.Nodup) (hfull : ∀ o, o ∈ bs) (lab : D → Syllable A)
    (hstem : ∀ e ∈ ss, (lab e.val.1).1 = (lab e.val.2).1 ∧ (lab e.val.1).2 * (lab e.val.2).2 = 1)
    (boundary : Equiv.Perm D) (out : Equiv.Perm (Border ss)) (d : PatchDart ss) (n : ℕ) :
    let p := patchSuccessor ss arcs boundary out
    let es := patchEdges ss arcs bs
    let c := patchColor ss arcs lab
    let piece := pairing (colorSeams es c) * p
    (∀ i < n, ∀ o : Border ss, p ((piece ^ i) d) ≠ .inl o.val ∧
      p ((piece ^ i) d) ≠ .inr (.inr o)) →
      NeutralPath p es (patchLabel ss lab) d ((piece ^ n) d) := by
  intro p es c piece h
  apply neutral_color_turn p es (patchEdges_separate _ _ _ hs ha hb) c _
    (patch_edges_inverse ss arcs bs lab hstem) (patch_gap ss arcs bs hfull lab)
    (patch_interface ss arcs bs lab fun e he ↦ (hstem e he).1)
  intro i hi e he hm
  rcases List.mem_append.mp he with hin | hout
  · rcases List.mem_append.mp hin with h | h
    · obtain ⟨s, _, rfl⟩ := List.mem_map.mp h
      exact ⟨rfl, rfl⟩
    · obtain ⟨s, _, rfl⟩ := List.mem_map.mp h
      exact ⟨rfl, rfl⟩
  · obtain ⟨o, _, rfl⟩ := List.mem_map.mp hout
    change _ ∈ [seg o.val, extD o] at hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    exact (hm.elim (h i hi o).1 (h i hi o).2).elim

/-- The neutral-path assertion for every interior stretch of the assembled colored piece
perimeters. The excluded darts are exactly the two copies of the exposed boundary segments. -/
@[expose] public def InteriorTurnsNeutral (ss arcs : List (Band D)) (bs : List (Border ss))
    (lab : D → Syllable A) (boundary : Equiv.Perm D) (out : Equiv.Perm (Border ss)) : Prop :=
  let p := patchSuccessor ss arcs boundary out
  let es := patchEdges ss arcs bs
  let piece := pairing (colorSeams es (patchColor ss arcs lab)) * p
  ∀ (d : PatchDart ss) (n : ℕ),
    (∀ i < n, ∀ o : Border ss, p ((piece ^ i) d) ≠ .inl o.val ∧ p ((piece ^ i) d) ≠ .inr (.inr o)) →
    NeutralPath p es (patchLabel ss lab) d ((piece ^ n) d)

/-- The two halves of the expanded face successor preserve the color of every dart. -/
public theorem patch_face_color {lab : D → Syllable A} {l : List D} {arcs : List (Band D)}
    {fs : List (List D)} (layout : EarLayout lab l arcs fs) (hn : l.Nodup) (hd : ∀ d, d ∈ l)
    (ss : List (Band D)) (o : Equiv.Perm (Border ss)) (d : PatchDart ss) :
    patchColor ss arcs lab (patchSuccessor ss arcs l.formPerm o d) = patchColor ss arcs lab d := by
  rcases d with d | (j | x)
  · exact congrArg some (layout.next_color hn (hd d))
  · rfl
  · rfl

/-- Classifying the actual assembled edges by the colors of their two faces recovers precisely
the conjugator seams. No ear chord or exterior edge passes the same-color filter. -/
public theorem actual_color_seams {lab : D → Syllable A} {l : List D} {arcs : List (Band D)}
    {fs : List (List D)} (layout : EarLayout lab l arcs fs) (hn : l.Nodup) (ss : List (Band D))
    (hs : ∀ e ∈ ss, (lab e.val.1).1 = (lab e.val.2).1) (bs : List (Border ss)) :
    colorSeams (patchEdges ss arcs bs) (patchColor ss arcs lab) = ss.map
      (fun e ↦ (⟨(.inl e.val.1, .inl e.val.2), Sum.inl_injective.ne e.property⟩ :
        Band (PatchDart ss))) := by
  let c := patchColor ss arcs lab
  let keep (e : Band (PatchDart ss)) := (c e.val.1).isSome && decide (c e.val.1 = c e.val.2)
  have fst : (ss.map segBand).filter keep = ss.map segBand := List.filter_eq_self.mpr (by
    intro e he
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp he
    simp [keep, c, segBand, liftBand, patchColor, hs a ha])
  have snd : (arcs.map turnBand).filter keep = [] := List.filter_eq_nil_iff.mpr (by
    intro e he
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp he
    obtain ⟨h₁, h₂⟩ := pairing_pair (layout.separate hn) ha
    simpa [keep, c, patchColor, turnBand, liftBand, h₁, h₂] using
      Ne.symm (layout.opposite a ha))
  have thd : (bs.map borderBand).filter keep = [] := List.filter_eq_nil_iff.mpr (by
    intro e he
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp he
    simp [keep, c, patchColor, borderBand])
  change ((ss.map segBand ++ arcs.map turnBand ++ bs.map borderBand).filter keep) = _
  rw [List.filter_append, List.filter_append, fst, snd, thd, List.append_nil, List.append_nil]
  rfl

/-- Number of vertex cycles of the fully paired dart map. -/
@[expose] public noncomputable def patchVertexCount [Fintype D] (ss arcs : List (Band D))
    (bs : List (Border ss)) (b : Equiv.Perm D) (out : Equiv.Perm (Border ss)) : ℕ :=
  MetaMathlibExt.cycleQuotientCount (pairing (patchEdges ss arcs bs) * patchSuccessor ss arcs b out)

/-- The cycle count for the face successor before edge gluings. -/
@[expose] public noncomputable def patchFaceCount [Fintype D] (ss arcs : List (Band D))
    (b : Equiv.Perm D) (out : Equiv.Perm (Border ss)) : ℕ :=
  MetaMathlibExt.cycleQuotientCount (patchSuccessor ss arcs b out)

/-- A surjective naming of the inner and outer face cycles gives a lower bound on their
number. On original segments the relevant successor is perimeter followed by the ear matching. -/
public theorem patch_face_bound [Fintype D] {I O : Type*} (ss arcs : List (Band D))
    (b : Equiv.Perm D) (out : Equiv.Perm (Border ss)) (inner : D → I) (outer : Border ss → O)
    (hin : Function.Surjective inner) (hout : Function.Surjective outer)
    (hi : ∀ d, inner (pairing arcs (b d)) = inner d) (ho : ∀ d, outer (out d) = outer d) :
    Nat.card (I ⊕ O) ≤ patchFaceCount ss arcs b out := by
  let p := patchSuccessor ss arcs b out
  let idFace : PatchDart ss → I ⊕ O := Sum.elim (Sum.inl ∘ inner)
    (Sum.elim (fun j ↦ Sum.inl (inner (pairing arcs j))) (Sum.inr ∘ outer))
  have H : SameCycle.setoid p ≤ Setoid.ker idFace := MetaMathlibExt.sameCycle_setoid_le_iff.mpr (by
    rintro (d | (j | o))
    · exact congrArg Sum.inl (hi d).symm
    · rfl
    · exact congrArg Sum.inr (ho o).symm)
  let proj := Quotient.lift idFace (fun _ _ h ↦ H h)
  apply Nat.card_le_card_of_surjective proj
  rintro (i | o)
  · obtain ⟨d, rfl⟩ := hin i
    exact ⟨Quotient.mk _ (seg d), rfl⟩
  · obtain ⟨d, rfl⟩ := hout o
    exact ⟨Quotient.mk _ (extD d), rfl⟩

/-- Connected band sewing has capped Euler characteristic at most two. -/
public theorem patch_euler_le [Fintype D] [Nonempty D] (ss arcs : List (Band D))
    (bs : List (Border ss))
    (b : Equiv.Perm D) (out : Equiv.Perm (Border ss))
    (hc : (sew (disks (patchSuccessor ss arcs b out)) (patchEdges ss arcs bs)).cc = ⊤) :
    patchVertexCount ss arcs bs b out + patchFaceCount ss arcs b out ≤
      (patchEdges ss arcs bs).length + 2 := by
  let p := patchSuccessor ss arcs b out
  let es := patchEdges ss arcs bs
  have hcard : Nat.card (Quotient (sew (disks p) es).cc) = 1 := by
    apply Nat.card_eq_one_iff_unique.mpr
    exact ⟨⟨fun a b ↦ Quotient.inductionOn₂ a b fun _ _ ↦ Quotient.sound (hc ▸ trivial)⟩,
      ⟨Quotient.mk _ (seg (Classical.arbitrary D))⟩⟩
  have h := euler_of_bands p es
  rw [hcard, Nat.cast_one, mul_one, sew_next] at h
  simp only [disks] at h
  change MetaMathlibExt.cycleQuotientCount (pairing es * p) +
    MetaMathlibExt.cycleQuotientCount p ≤ es.length + 2
  omega

end MathlibExt.GroupTheory.WiegoldNormalRank.Ribbon
