/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.WiegoldNormalRank.PatchFaces
public import MathlibExt.GroupTheory.WiegoldNormalRank.SewnEuler

/-!
# Based face lists on the sewn diagram

The exterior of a relator rim reads the *inverse* of its interior spelling. Choose any cut on
each rim before reversing its traversal. This preserves the actual face successor and exposes
the two exact boundary words needed for cutting at a matched turn.
-/

namespace MathlibExt.GroupTheory.WiegoldNormalRank

open Ribbon Equiv Equiv.Perm Monoid.Coprod

variable {n : ℕ} (s r : Fin n → ℕ)

/-- Unsewn segment occurrences with their exterior copies. -/
public abbrev Outside := Border (stemBands s r)

/-- Exterior occurrence on the distinguished boundary. -/
@[expose] public def outerAt (i : Fin n) : Outside s r := (borderNames s r).symm (.inl i)

/-- Exterior occurrence on a relator boundary. -/
@[expose] public def rimAt (i : Fin n) (j : Fin (r i)) : Outside s r :=
  (borderNames s r).symm (.inr ⟨i, j⟩)

/-- The distinguished exterior circle, directed opposite to the cut perimeter. -/
@[expose] public def outerFace : List (Outside s r) := ((List.finRange n).map (outerAt s r)).reverse

/-- Rebase a rim at index `b` and then follow the exterior orientation. -/
@[expose] public def rimFace (i : Fin n) (b : ℕ) : List (Outside s r) :=
  (((List.finRange (r i)).map (rimAt s r i)).rotate b).reverse

/-- One distinguished circle and one rim for each conjugate factor. The basing is independent
on each rim. -/
@[expose] public def exteriorFaces (b : Fin n → ℕ) : List (List (Outside s r)) :=
  outerFace s r :: (List.finRange n).map (fun i ↦ rimFace s r i (b i))

private theorem outer_inj : Function.Injective (outerAt s r) :=
  (borderNames s r).symm.injective.comp Sum.inl_injective

private theorem rim_inj (i : Fin n) : Function.Injective (rimAt s r i) :=
  fun _ _ e ↦ by simpa [rimAt] using e

private theorem not_cross (i k : Fin n) (j : Fin (r k)) : outerAt s r i ≠ rimAt s r k j := by
  simp [outerAt, rimAt]

private theorem same_rim {i k : Fin n} {j : Fin (r i)} {l : Fin (r k)}
    (eq : rimAt s r i j = rimAt s r k l) : i = k :=
  congrArg Sigma.fst (Sum.inr_injective ((borderNames s r).symm.injective eq))

/-- The order on exterior darts, with any prescribed rim basings, is a full face partition. -/
public theorem exterior_list (b : Fin n → ℕ) (hn : 0 < n) (hr : ∀ i, 0 < r i) :
    FaceList (exteriorFaces s r b) := by
  have nod (i : Fin n) : (rimFace s r i (b i)).Nodup := by
    apply List.nodup_reverse.mpr
    apply List.nodup_rotate.mpr
    exact (List.nodup_finRange _).map (rim_inj s r i)
  have memR (i : Fin n) (d : Outside s r) : d ∈ rimFace s r i (b i) ↔ ∃ j, rimAt s r i j = d := by
    simp [rimFace]
  have memO (d : Outside s r) : d ∈ outerFace s r ↔ ∃ i, outerAt s r i = d := by simp [outerFace]
  let rest := (List.finRange n).map (fun i ↦ rimFace s r i (b i))
  have restMem (d : Outside s r) : d ∈ rest.flatten ↔ ∃ i j, rimAt s r i j = d := by
    simp [rest, List.mem_flatten, memR]
  refine ⟨List.nodup_append.mpr ⟨?_, ?_, ?_⟩, fun d ↦ ?_, fun f hf ↦ ?_⟩
  · exact List.nodup_reverse.mpr ((List.nodup_finRange n).map (outer_inj s r))
  · apply List.nodup_flatten.mpr
    refine ⟨fun g hg ↦ ?_, List.pairwise_map.mpr ((List.nodup_finRange n).imp ?_)⟩
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hg; exact nod i
    · intro i k hik
      apply List.disjoint_left.mpr
      intro d hd he
      obtain ⟨j, rfl⟩ := (memR i d).mp hd
      obtain ⟨l, h⟩ := (memR k _).mp he
      exact hik (same_rim s r h.symm)
  · intro d hd t ht eq
    obtain ⟨i, rfl⟩ := (memO _).mp hd
    obtain ⟨k, j, rfl⟩ := (restMem t).mp ht
    exact not_cross s r i k j eq
  · obtain ⟨z, rfl⟩ := (borderNames s r).symm.surjective d
    rcases z with i | ⟨i, j⟩
    · exact List.mem_append_left _ ((memO _).mpr ⟨i, rfl⟩)
    · exact List.mem_append_right _ ((restMem _).mpr ⟨i, j, rfl⟩)
  · rcases List.mem_cons.mp hf with rfl | h
    · exact List.ne_nil_of_mem ((memO _).mpr ⟨⟨0, hn⟩, rfl⟩)
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp h
      exact List.ne_nil_of_mem ((memR i _).mpr ⟨⟨0, hr i⟩, rfl⟩)

/-- The exterior successor is exactly the face permutation of the independently based circles. -/
public theorem exterior_successor (b : Fin n → ℕ) (hn : 0 < n) (hr : ∀ i, 0 < r i) :
    facePerm (exteriorFaces s r b) = borderOrder s r := by
  have hf := exterior_list s r b hn hr
  apply Equiv.ext
  intro d
  obtain ⟨z, rfl⟩ := (borderNames s r).symm.surjective d
  rw [borderOrder_step]
  rcases z with i | ⟨i, j⟩
  · change facePerm _ (outerAt s r i) = outerAt s r ((finRotate n).symm i)
    rw [facePerm_on hf.nodup (f := outerFace s r) List.mem_cons_self (by simp [outerFace])]
    exact inverse_range_circuit _ (outer_inj s r) _
  · change facePerm _ (rimAt s r i j) = rimAt s r i ((finRotate (r i)).symm j)
    have hg : rimFace s r i (b i) ∈ exteriorFaces s r b :=
      List.mem_cons_of_mem _ (List.mem_map_of_mem (List.mem_finRange i))
    rw [facePerm_on hf.nodup hg (by simp [rimFace]), rimFace, List.formPerm_reverse,
      List.formPerm_rotate _ ((List.nodup_finRange _).map (rim_inj s r i)), ← List.formPerm_reverse]
    exact inverse_range_circuit _ (rim_inj s r i) _

/-- Copy an exterior face into the full dart type. -/
@[expose] public def outsideCopy {D : Type*} {ss : List (Band D)} (l : List (Border ss)) :
    List (PatchDart ss) := l.map (fun o ↦ .inr (.inr o))

/-- The last dart before a chosen rim cut is the exterior copy at precisely that index. -/
public theorem based_rim_last (i : Fin n) (j : Fin (r i))
    (h : outsideCopy (rimFace s r i j.val) ≠ []) :
    (outsideCopy (rimFace s r i j.val)).getLast h = .inr (.inr (rimAt s r i j)) := by
  simp only [outsideCopy, List.getLast_map, rimFace, List.getLast_reverse, List.head_eq_getElem,
    List.getElem_rotate, List.length_map, List.length_finRange, Nat.zero_add,
    Nat.mod_eq_of_lt j.isLt, List.getElem_map, List.getElem_finRange]
  rfl
private theorem reverse_value {D A : Type*} [Group A] (ss : List (Band D)) (lab : D → Syllable A)
    (f : List (Border ss)) : wordValue (patchLabel ss lab) (outsideCopy f.reverse) =
      ((f.map (fun o ↦ syllableValue (lab o.val))).prod)⁻¹ := by
  rw [List.prod_inv_reverse]
  simp [wordValue, outsideCopy, patchLabel, Function.comp_def]

variable {A : Type*} [Group A]

/-- The word after moving the cut on exterior rim `i` is the inverse of the *rotated*
interior spelling, not just an unspecified conjugate of it. -/
public theorem based_rim_value (outer : Fin n → A) (st ri : Fin n → List (Syllable A))
    (i : Fin n) (b : ℕ) :
    let s (t : Fin n) := (st t).length
    let r (t : Fin n) := (ri t).length
    wordValue (patchLabel (stemBands s r) (cutLabel outer st ri)) (outsideCopy (rimFace s r i b)) =
      (spellingValue ((ri i).rotate b))⁻¹ := by
  intro s r
  let μ (o : Outside s r) := syllableValue (cutLabel outer st ri o.val)
  have h (j : Fin (r i)) : μ (rimAt s r i j) = syllableValue ((ri i).get j) := by
    simp only [μ, rimAt, borderNames_rim]; rfl
  have base : ((List.finRange (r i)).map (rimAt s r i)).map μ = (ri i).map syllableValue := by
    rw [List.map_map]
    change List.map (fun j ↦ μ (rimAt s r i j)) _ = _
    simp only [h]
    change (List.finRange (ri i).length).map (syllableValue ∘ (ri i).get) = _
    rw [← List.map_map, List.map_get_finRange]
  rw [rimFace, reverse_value]
  change ((List.map μ (((List.finRange _).map _).rotate b)).prod)⁻¹ = _
  rw [List.map_rotate, base, ← List.map_rotate]; rfl

/-- Orienting the outer circle oppositely to the cut perimeter inverts its single nontrivial
label; the remaining occurrences are all identity marks. -/
public theorem outer_face_value (st ri : Fin n → List (Syllable A)) (a : A) (hn : 0 < n) :
    let s (t : Fin n) := (st t).length
    let r (t : Fin n) := (ri t).length
    let lab := cutLabel (fun i ↦ if i.val = 0 then a⁻¹ else 1) st ri
    wordValue (patchLabel (stemBands s r) lab) (outsideCopy (outerFace s r)) = inl a := by
  intro s r lab
  rw [outerFace, reverse_value, List.map_map]
  have h (i : Fin n) :
      syllableValue (lab (outerAt s r i).val) = inl (if i.val = 0 then a⁻¹ else 1) := by
    simp only [outerAt, borderNames_gap]; rfl
  simp only [Function.comp_def, h]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simp [List.finRange_succ, Function.comp_def]

end MathlibExt.GroupTheory.WiegoldNormalRank
