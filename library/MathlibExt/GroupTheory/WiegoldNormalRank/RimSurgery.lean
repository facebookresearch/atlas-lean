/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.WiegoldNormalRank.IndexedSurgery

/-!
# Rim-word surgery in the named colored diagram

All cap words are read in the same successor permutation as the neutral paths. The two rim cuts
may be chosen independently, and their exact based words, not their original conjugating stems,
determine whether their powers can be merged.
-/

namespace MathlibExt.GroupTheory.WiegoldNormalRank

open Ribbon Equiv.Perm Monoid.Coprod

variable {A : Type*} [Group A] {n : ℕ} {s r : Fin n → ℕ}

/-- A capped map in patch coordinates, with interior polygons expanded and exterior faces
copied. All three parts of the patch dart type use their occurrence equality. -/
@[expose] public def PatchCapped {D : Type*} [DecidableEq D] [Fintype D] (lab : D → Syllable A)
    (ss arcs : List (Band D)) (bs : List (Border ss)) (b : Equiv.Perm D)
    (out : Equiv.Perm (Border ss))
    (fs : List (List D)) (outer : List (Border ss)) (rims : Fin n → List (Border ss)) : Prop :=
  Capped (patchSuccessor ss arcs b out) (patchEdges ss arcs bs) (patchLabel ss lab)
    (fs.map (expandFace ss b)) (outsideCopy outer) (fun i ↦ outsideCopy (rims i))

private theorem patchCapped_of_lists {D : Type*} [DecidableEq D] [Fintype D] (lab : D → Syllable A)
    (ss arcs : List (Band D)) (bs : List (Border ss)) (b : Equiv.Perm D)
    (out : Equiv.Perm (Border ss))
    (fs : List (List D)) (outer : List (Border ss)) (rims : Fin n → List (Border ss))
    (hi : FaceList fs) (ho : FaceList (outer :: (List.finRange n).map rims))
    (he : facePerm fs = pairing arcs * b)
    (hout : facePerm (outer :: (List.finRange n).map rims) = out)
    (hd : Separate ss) (harc : Separate arcs) (hb : bs.Nodup) (hall : ∀ o, o ∈ bs)
    (seams : ∀ e ∈ ss, (lab e.val.1).1 = (lab e.val.2).1 ∧ (lab e.val.1).2 * (lab e.val.2).2 = 1)
    (hc : (sew (disks (patchSuccessor ss arcs b out)) (patchEdges ss arcs bs)).cc = ⊤)
    (heuler : patchVertexCount ss arcs bs b out + fs.length + n =
      (patchEdges ss arcs bs).length + 1)
    (flat : ∀ g ∈ fs, ColorFlat lab g) : PatchCapped lab ss arcs bs b out fs outer rims := by
  have h := patchFaces_list ss b hi ho
  have eq := patchFaces_successor ss b hi ho he out hout
  refine ⟨?_, ?_, patchEdges_separate _ _ _ hd harc hb, patch_edges_inverse _ _ _ _ seams,
    patch_gap _ _ _ hall _, hc, ?_, ?_⟩
  · simpa only [patchFaces, List.map_cons, List.map_map, Function.comp_def, outsideCopy] using h
  · simpa only [patchFaces, List.map_cons, List.map_map, Function.comp_def, outsideCopy] using eq
  · rw [List.length_map]
    exact heuler
  · intro f hf
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
    exact expandFace_flat ss b lab g (flat g hg)

/-- Independently rebasing the relator rims gives a spherical presentation suitable for
neutral-path surgery. No vertex-count or boundary-word hypotheses are left to supply. -/
public theorem named_capped (lab : CutDart s r → Syllable A) (arcs : List (Band (CutDart s r)))
    (fs : List (List (CutDart s r))) (layout : EarLayout lab (cutDarts s r) arcs fs)
    (hn : 0 < n) (hs : ∀ i, 0 < s i) (hr : ∀ i, 0 < r i)
    (seams : ∀ e ∈ stemBands s r, (lab e.val.1).1 = (lab e.val.2).1 ∧
      (lab e.val.1).2 * (lab e.val.2).2 = 1) (bases : Fin n → ℕ) :
    let ss := stemBands s r
    let b := (cutDarts s r).formPerm
    PatchCapped lab ss arcs (borderList s r) b (borderOrder s r) fs (outerFace s r)
      (fun i ↦ rimFace s r i (bases i)) := by
  intro ss b
  have hi : FaceList fs := ⟨layout.partition.symm.nodup (cutDarts_nodup ..),
    fun d ↦ layout.partition.mem_iff.mpr (mem_cutDarts s r d), fun g hg ↦ (layout.flat g hg).1⟩
  refine patchCapped_of_lists _ _ _ _ _ _ _ _ _ hi (exterior_list s r bases hn hr)
    layout.successor (exterior_successor s r bases hn hr) (separate_stemBands s r)
    (layout.separate (cutDarts_nodup ..)) (borderList_nodup ..) (borderList_full s r) seams
    (named_connected s r layout hn) ?_ layout.flat
  obtain ⟨_, hf, he⟩ := named_euler s r lab arcs fs layout hn hs hr
  dsimp only [ss, b] at ⊢
  omega

private theorem shorten_patch {D : Type*} [DecidableEq D] [Fintype D] [Nonempty D]
    {ss arcs : List (Band D)} {bs : List (Border ss)} {b : Equiv.Perm D}
    {out : Equiv.Perm (Border ss)} {lab : D → Syllable A} {fs : List (List D)}
    {outer : List (Border ss)} {rims : Fin n → List (Border ss)}
    (H : PatchCapped lab ss arcs bs b out fs outer rims) (w w₀ : A ∗ A) (hw : IsConj w w₀)
    (i j : Fin n) (ne : i ≠ j) (x y : PatchDart ss)
    (hx : ∀ h, (outsideCopy (rims i)).getLast h = x)
    (hy : ∀ h, (outsideCopy (rims j)).getLast h = y) (path : patchPath ss arcs bs b out lab x y)
    (k l : ℤ) (hi : wordValue (patchLabel ss lab) (outsideCopy (rims i)) = w₀ ^ k)
    (hj : wordValue (patchLabel ss lab) (outsideCopy (rims j)) = w₀ ^ l)
    (hr : ∀ t, ∃ z : ℤ, IsConj (w ^ z) (wordValue (patchLabel ss lab) (outsideCopy (rims t)))) :
    ∃ ds : List (ConjugateFactor (A ∗ A)), ds.length < n ∧ (ds.map (factorValue w)).prod =
      wordValue (patchLabel ss lab) (outsideCopy outer) := by
  unfold PatchCapped at H
  exact H.shorten w w₀ hw i j ne x y (H.based _ _ hx) (H.based _ _ hy) path k l hi hj hr

/-- Changing the cut conjugates the ordered product by the prefix that was moved. -/
public theorem spelling_rotate_isConj (u : List (Syllable A)) (t : ℕ) :
    IsConj (spellingValue u) (spellingValue (u.rotate t)) := by
  let j := t % u.length
  let v := u.take j
  let z := u.drop j
  have e : u = v ++ z := (List.take_append_drop ..).symm
  rw [List.rotate_eq_drop_append_take_mod]
  change IsConj (spellingValue u) (spellingValue (z ++ v))
  conv_lhs => rw [e]
  exact isConj_iff.mpr ⟨(spellingValue v)⁻¹, by simp [spellingValue]⟩

/-- In a minimum expression, a neutral turn cannot join two different relator rims whose
interior words at the two *actual* corners are powers of the same cyclic conjugate. -/
public theorem no_equal_based_rims (w w₀ : A ∗ A) (a : A) (hw : IsConj w w₀)
    (st ri : Fin n → List (Syllable A)) (hn : 0 < n)
    (hs : ∀ i, 0 < (st i).length) (hr : ∀ i, 0 < (ri i).length)
    (hm : ∀ ds : List (ConjugateFactor (A ∗ A)),
      (ds.map (factorValue w)).prod = inl a → n ≤ ds.length) :
    let s (i : Fin n) := (st i).length
    let r (i : Fin n) := (ri i).length
    let ss := stemBands s r
    let lab := cutLabel (fun i ↦ if i.val = 0 then a⁻¹ else 1) st ri
    ∀ arcs fs, EarLayout lab (cutDarts s r) arcs fs → ∀ x y : RimJunctures r, x.1 ≠ y.1 →
      patchPath ss arcs (borderList s r) (cutDarts s r).formPerm (borderOrder s r) lab
        (exteriorCorner s x) (exteriorCorner s y) →
      (∀ i, ∃ k : ℤ, IsConj (w ^ k) (spellingValue (ri i))) →
      ∀ k l : ℤ, spellingValue ((ri x.1).rotate x.2.val.val) = w₀ ^ k →
        spellingValue ((ri y.1).rotate y.2.val.val) ≠ w₀ ^ l := by
  intro s r ss lab arcs fs layout x y hne path other k l hx hy
  have ne : Nonempty (CutDart s r) := ⟨rimCorner s x⟩
  let bases (i : Fin n) := if i = x.1 then x.2.val.val else if i = y.1 then y.2.val.val else 0
  have bx : bases x.1 = x.2.val.val := by simp [bases]
  have by' : bases y.1 = y.2.val.val := by simp [bases, hne.symm]
  let outside (i : Fin n) := if i.val = 0 then a⁻¹ else 1
  have H := named_capped lab arcs fs layout hn hs hr
    (fun _ he ↦ stemBand_labels outside st ri he) bases
  obtain ⟨ds, hlen, he⟩ := shorten_patch H w w₀ hw x.1 y.1 hne _ _
    (fun h ↦ by simpa only [bx, exteriorCorner, rimAt] using
      based_rim_last s r x.1 x.2.val (bx ▸ h))
    (fun h ↦ by simpa only [by', exteriorCorner, rimAt] using
      based_rim_last s r y.1 y.2.val (by' ▸ h))
    path (-k) (-l) (by rw [based_rim_value, bx, hx, zpow_neg])
    (by rw [based_rim_value, by', hy, zpow_neg]) (fun i ↦ by
      obtain ⟨t, ht⟩ := other i
      have rot := spelling_rotate_isConj (ri i) (bases i)
      refine ⟨-t, ?_⟩
      rw [based_rim_value, zpow_neg]
      obtain ⟨c, ec⟩ := isConj_iff.mp (ht.trans rot)
      exact isConj_iff.mpr ⟨c, by rw [← ec]; simp [mul_assoc]⟩)
  exact (Nat.not_le_of_lt hlen) (hm ds (he.trans (outer_face_value st ri a hn)))

end MathlibExt.GroupTheory.WiegoldNormalRank
