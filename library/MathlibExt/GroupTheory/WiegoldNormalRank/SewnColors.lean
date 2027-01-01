/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.WiegoldNormalRank.PatchDarts
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Exterior circuits and the color invariant for the named cut system

The unsewn occurrences are exactly the outer gaps and the original rim positions. Their
successor runs around the holes and around the single outer boundary in the opposite orientation
to the cut-open disk. No stem-interior vertex is treated as an extra relator boundary.
-/

namespace MathlibExt.GroupTheory.WiegoldNormalRank

open Ribbon Equiv.Perm Monoid.Coprod

/-- The rim positions, and one outer gap for each section of the original perimeter. -/
public abbrev RimNames {n : ℕ} (r : Fin n → ℕ) := Fin n ⊕ (Σ i, Fin (r i))

private def rawRim {n : ℕ} (s r : Fin n → ℕ) : RimNames r → CutDart s r
  | .inl i => ⟨i, .inl ()⟩
  | .inr ⟨i, j⟩ => ⟨i, .inr (.inr j)⟩

private theorem rimOutside {n : ℕ} (s r : Fin n → ℕ) (p : RimNames r) :
    ∀ e ∈ stemBands s r, rawRim s r p ∉ ends e := by
  intro e he
  obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp he
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hi
  rcases p with a | ⟨a, b⟩ <;> by_cases eq : a = i
  · subst a; simp [rawRim, stemBand, ends]
  · simp [rawRim, stemBand, ends, eq]
  · subst a; simp [rawRim, stemBand, ends]
  · simp [rawRim, stemBand, ends, eq]

private theorem notBorder {n : ℕ} (s r : Fin n → ℕ) (i : Fin n) (b : Bool) (j : Fin (s i)) :
    ¬ (∀ e ∈ stemBands s r, (⟨i, .inr (.inl (b, j))⟩ : CutDart s r) ∉ ends e) := by
  intro h
  have he : stemBand s r i j ∈ stemBands s r := List.mem_flatMap.mpr
    ⟨i, List.mem_finRange _, List.mem_map.mpr ⟨j, List.mem_finRange _, rfl⟩⟩
  apply h _ he
  cases b <;> simp [ends, stemBand]

/-- Identify the unsewn darts with the exterior circles, with their section and local indices. -/
public def borderNames {n : ℕ} (s r : Fin n → ℕ) : Border (stemBands s r) ≃ RimNames r where
  toFun
    | ⟨⟨i, .inl _⟩, _⟩ => .inl i
    | ⟨⟨i, .inr (.inl (b, j))⟩, h⟩ => (notBorder s r i b j h).elim
    | ⟨⟨i, .inr (.inr j)⟩, _⟩ => .inr ⟨i, j⟩
  invFun p := ⟨rawRim s r p, rimOutside s r p⟩
  left_inv := by
    rintro ⟨⟨i, u | (⟨b, j⟩ | j)⟩, h⟩
    · rfl
    · exact (notBorder s r i b j h).elim
    · rfl
  right_inv := by rintro (i | ⟨i, j⟩) <;> rfl

/-- The outside perimeter order after sewing: the outer gaps comprise one circle, and each
relator rim comprises its own circle. -/
public def borderOrder {n : ℕ} (s r : Fin n → ℕ) : Equiv.Perm (Border (stemBands s r)) :=
  (borderNames s r).trans ((Equiv.sumCongr (finRotate n).symm
    (Equiv.sigmaCongrRight (fun i ↦ (finRotate (r i)).symm))).trans (borderNames s r).symm)

/-- The dart for an exterior gap lies on the outer boundary, not on a stem. -/
public theorem borderNames_gap {n : ℕ} (s r : Fin n → ℕ) (i : Fin n) :
    ((borderNames s r).symm (.inl i)).val = ⟨i, .inl ()⟩ := by simp [borderNames, rawRim]

/-- The exterior dart indexed by `(i,j)` lies on rim `i` at syllable position `j`. -/
public theorem borderNames_rim {n : ℕ} (s r : Fin n → ℕ) (i : Fin n) (j : Fin (r i)) :
    ((borderNames s r).symm (.inr ⟨i, j⟩)).val = ⟨i, .inr (.inr j)⟩ := by
  simp [borderNames, rawRim]

/-- One step of the exterior successor in rim coordinates. -/
public theorem borderOrder_step {n : ℕ} (s r : Fin n → ℕ) (v : RimNames r) :
    borderOrder s r ((borderNames s r).symm v) = (borderNames s r).symm
      ((Equiv.sumCongr (finRotate n).symm
        (Equiv.sigmaCongrRight fun i ↦ (finRotate (r i)).symm)) v) := by
  simp [borderOrder]

/-- An ordered enumeration of the exterior darts for the edge list. -/
public noncomputable def borderList {n : ℕ} (s r : Fin n → ℕ) : List (Border (stemBands s r)) :=
  (Finset.univ : Finset (RimNames r)).toList.map (borderNames s r).symm

/-- The outer gaps and all the rim positions account for all exposed segments. -/
public theorem borderList_length {n : ℕ} (s r : Fin n → ℕ) :
    (borderList s r).length = n + ∑ i, r i := by
  simp [borderList, RimNames, Fintype.card_sigma]

/-- No exterior dart is repeated, even when some rim letters coincide. -/
public theorem borderList_nodup {n : ℕ} (s r : Fin n → ℕ) : (borderList s r).Nodup :=
  Finset.univ.nodup_toList.map (borderNames s r).symm.injective

/-- Every unsewn occurrence has an exterior copy in the edge list. -/
public theorem borderList_full {n : ℕ} (s r : Fin n → ℕ) (d : Border (stemBands s r)) :
    d ∈ borderList s r :=
  List.mem_map.mpr ⟨borderNames s r d, by simp, (borderNames s r).symm_apply_apply _⟩

variable {A : Type*} [Group A]

/-- On a named cut diagram, all interior runs between successive visits to exposed segments give
actual neutral paths. No assumption that an abstract turn has label one is needed. -/
public theorem named_turns_neutral {n : ℕ} (outer : Fin n → A) (st ri : Fin n → List (Syllable A))
    (arcs : List (Band (CutDart (fun i ↦ (st i).length) (fun i ↦ (ri i).length))))
    (fs : List (List (CutDart (fun i ↦ (st i).length) (fun i ↦ (ri i).length))))
    (layout : EarLayout (cutLabel outer st ri) (cutDarts (fun i ↦ (st i).length)
      (fun i ↦ (ri i).length)) arcs fs) :
    let s (i : Fin n) := (st i).length
    let r (i : Fin n) := (ri i).length
    let ss := stemBands s r
    let lab := cutLabel outer st ri
    InteriorTurnsNeutral ss arcs (borderList s r) lab (cutDarts s r).formPerm
      (borderOrder s r) := by
  intro s r ss lab
  exact fun d k ↦ patch_turn_path ss arcs (separate_stemBands s r)
    (layout.separate (cutDarts_nodup ..))
    (borderList s r) (borderList_nodup ..) (borderList_full s r) lab
    (fun _ he ↦ stemBand_labels outer st ri he) _ _ d k

/-- For one minimum factorization, the named ear layout, the unsewn boundary occurrences and
the neutral paths between exposed segments all use the same dart names and the same labels. -/
public theorem minimal_neutral_turn_diagram (w : List (Syllable A)) (hw : Phase false w false)
    (a : A) (hne : a ≠ 1) (ha : inl a ∈ Subgroup.normalClosure {spellingValue w}) :
    ∃ (cs : List (ConjugateFactor (A ∗ A))) (path : A ∗ A → List (Syllable A)),
      (∀ g, spellingValue (path g) = g) ∧ (cs.map (factorValue (spellingValue w))).prod = inl a ∧
      cs.length ≤ (cs.map fun c ↦ c.2.val.natAbs).sum ∧
      (∀ ds : List (ConjugateFactor (A ∗ A)),
        (ds.map (factorValue (spellingValue w))).prod = inl a → cs.length ≤ ds.length) ∧
      let st (i : Fin cs.length) := paddedStem (path (cs.get i).1)
      let ri (i : Fin cs.length) := paddedRim w (cs.get i).2.val
      let s (i : Fin cs.length) := (st i).length
      let r (i : Fin cs.length) := (ri i).length
      let lab := cutLabel (fun i ↦ if i.val = 0 then a⁻¹ else 1) st ri
      ∃ arcs fs, EarLayout lab (cutDarts s r) arcs fs ∧ InteriorTurnsNeutral (stemBands s r) arcs
        (borderList s r) lab (cutDarts s r).formPerm (borderOrder s r) := by
  obtain ⟨cs, path, hp, he, hd, hm, arcs, fs, h⟩ := minimal_named_layout w hw a hne ha
  refine ⟨cs, path, hp, he, hd, hm, arcs, fs, h, ?_⟩
  exact named_turns_neutral _ _ _ arcs fs h

end MathlibExt.GroupTheory.WiegoldNormalRank
