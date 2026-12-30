/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.WiegoldNormalRank.PhasedSpelling
public import MathlibExt.GroupTheory.WiegoldNormalRank.EarLayout

/-!
# A polygon diagram with named conjugator seams

A stem occurrence is named by its section, its index in the outward spelling, and the traversal
direction. Both traversals use the same index in reverse order. Rim and outer occurrences have
distinct names, even when their labels coincide with labels on a stem.
-/

namespace MathlibExt.GroupTheory.WiegoldNormalRank

open Monoid.Coprod Ribbon

/-- Occurrences in one section: an outer gap, the two oriented copies of the stem, and a rim. -/
public abbrev SectionDart (s r : ℕ) := Unit ⊕ ((Bool × Fin s) ⊕ Fin r)

/-- List all occurrences in actual boundary order. -/
@[expose] public def sectionDarts (s r : ℕ) : List (SectionDart s r) :=
  Sum.inl () :: ((List.finRange s).map (fun j ↦ Sum.inr (.inl (false, j))) ++
    (List.finRange r).map (fun j ↦ Sum.inr (.inr j)) ++
    (List.finRange s).reverse.map (fun j ↦ Sum.inr (.inl (true, j))))

private theorem sectionDarts_nodup (s r : ℕ) : (sectionDarts s r).Nodup := by
  have inj (b : Bool) : Function.Injective (fun i : Fin s ↦
      (Sum.inr (.inl (b, i)) : SectionDart s r)) := fun _ _ h ↦ by simpa using h
  have inj' : Function.Injective (fun i : Fin r ↦ (Sum.inr (.inr i) : SectionDart s r)) :=
    fun _ _ h ↦ by simpa using h
  simp [sectionDarts, List.nodup_append, List.mem_map, (List.nodup_finRange s).map (inj false),
    (List.nodup_finRange r).map inj', (List.nodup_finRange s).map (inj true)]

private theorem sectionDarts_full (s r : ℕ) (x : SectionDart s r) : x ∈ sectionDarts s r := by
  rcases x with ⟨⟩ | (⟨b, i⟩ | i)
  · simp [sectionDarts]
  · cases b <;> simp [sectionDarts, List.mem_map]
  · simp [sectionDarts, List.mem_map]

/-- Occurrences carry their section index as well as their local dart name. -/
public abbrev CutDart {n : ℕ} (s r : Fin n → ℕ) := Σ i, SectionDart (s i) (r i)

/-- Boundary order on the disjoint union of the sections. -/
@[expose] public def cutDarts {n : ℕ} (s r : Fin n → ℕ) : List (CutDart s r) :=
  (List.finRange n).flatMap (fun i ↦ (sectionDarts (s i) (r i)).map (Sigma.mk i))

/-- The boundary order visits each named occurrence once. -/
public theorem cutDarts_nodup {n : ℕ} (s r : Fin n → ℕ) : (cutDarts s r).Nodup := by
  rw [cutDarts, List.nodup_flatMap]
  refine ⟨fun i _ ↦ (sectionDarts_nodup ..).map (show Function.Injective (Sigma.mk i) from
    fun a b e ↦ by simpa using e), ?_⟩
  refine (List.nodup_finRange n).imp fun {i j} hij ↦ ?_
  apply List.disjoint_left.mpr
  intro d hd he
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hd
  obtain ⟨b, _, eq⟩ := List.mem_map.mp he
  exact hij (congrArg Sigma.fst eq).symm

/-- There are no unnamed darts in the section model. -/
public theorem mem_cutDarts {n : ℕ} (s r : Fin n → ℕ) (d : CutDart s r) : d ∈ cutDarts s r := by
  obtain ⟨i, j⟩ := d
  exact List.mem_flatMap.mpr ⟨i, List.mem_finRange _, List.mem_map.mpr
    ⟨j, sectionDarts_full _ _ _, rfl⟩⟩

variable {A : Type*} [Group A]

/-- The label on the return copy is inverted without changing its color. -/
@[expose] public def sectionLabel (outer : A) (stem rim : List (Syllable A)) :
    SectionDart stem.length rim.length → Syllable A
  | .inl _ => ⟨false, outer⟩
  | .inr (.inl (false, j)) => stem.get j
  | .inr (.inl (true, j)) => ⟨(stem.get j).1, (stem.get j).2⁻¹⟩
  | .inr (.inr j) => rim.get j

/-- Reading the named section in order gives the exact forward and reversed stem spellings. -/
public theorem section_read (outer : A) (stem rim : List (Syllable A)) :
    (sectionDarts stem.length rim.length).map (sectionLabel outer stem rim) =
      ⟨false, outer⟩ :: (stem ++ rim ++ reverseSpelling stem) := by
  let inv (t : Syllable A) : Syllable A := ⟨t.1, t.2⁻¹⟩
  have h : (List.finRange stem.length).map (fun i ↦ inv (stem.get i)) = stem.map inv := by
    change (List.finRange stem.length).map (inv ∘ stem.get) = _
    rw [← List.map_map]; simp
  simpa [sectionDarts, sectionLabel, List.map_map, Function.comp_def, reverseSpelling, inv] using
    congrArg List.reverse h

/-- The labelled rim, outward stem and return path of every section, on named darts. -/
@[expose] public def cutLabel {n : ℕ} (outer : Fin n → A)
    (s r : Fin n → List (Syllable A)) (x : CutDart (fun i ↦ (s i).length) (fun i ↦ (r i).length)) :
    Syllable A := sectionLabel (outer x.1) (s x.1) (r x.1) x.2

/-- The actual seam pairing is indexed by outward stem occurrences. -/
@[expose] public def stemBand {n : ℕ} (s r : Fin n → ℕ) (i : Fin n) (j : Fin (s i)) :
    Band (CutDart s r) := ⟨(⟨i, .inr (.inl (false, j))⟩, ⟨i, .inr (.inl (true, j))⟩), by simp⟩

/-- All the stem identifications, each listed exactly once. -/
@[expose] public def stemBands {n : ℕ} (s r : Fin n → ℕ) : List (Band (CutDart s r)) :=
  (List.finRange n).flatMap fun i ↦ (List.finRange (s i)).map (stemBand s r i)

/-- Sewing across a stem identifies two syllables of the same color and inverse labels. This
uses the particular outward and return positions, not just an equality of word products. -/
public theorem stemBand_labels {n : ℕ} (outer : Fin n → A) (s r : Fin n → List (Syllable A))
    {e : Band (CutDart (fun i ↦ (s i).length) (fun i ↦ (r i).length))}
    (he : e ∈ stemBands (fun i ↦ (s i).length) (fun i ↦ (r i).length)) :
    let lab := cutLabel outer s r
    (lab e.val.1).1 = (lab e.val.2).1 ∧ (lab e.val.1).2 * (lab e.val.2).2 = 1 := by
  obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp he
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hi
  exact ⟨rfl, mul_inv_cancel _⟩

private theorem flatMap_indices {B C : Type*} (l : List B) (f : B → List C) (g : B → List C) :
    (List.finRange l.length).flatMap (fun i ↦ if i.val = 0 then f (l.get i) else g (l.get i)) =
      match l with | [] => [] | a :: as => f a ++ as.flatMap g := by
  cases l with
  | nil => rfl
  | cons a as =>
    simp only [List.length_cons, List.finRange_succ, List.flatMap_cons, Fin.val_zero, ite_true,
      List.get_cons_zero, List.flatMap_map]
    congr 1
    change (List.finRange as.length).flatMap (fun i ↦ g (as.get i)) = as.flatMap g
    simpa only [List.flatMap_map, Function.comp_def] using
      congrArg (List.flatMap g) (show (List.finRange as.length).map as.get = as by simp)

private theorem read_sections {n : ℕ} (outer : Fin n → A) (st ri : Fin n → List (Syllable A)) :
    (cutDarts (fun i ↦ (st i).length) (fun i ↦ (ri i).length)).map (cutLabel outer st ri) =
      (List.finRange n).flatMap fun i ↦
        ⟨false, outer i⟩ :: (st i ++ ri i ++ reverseSpelling (st i)) := by
  rw [cutDarts, List.map_flatMap]
  apply congrArg (fun h : Fin n → List (Syllable A) ↦ (List.finRange n).flatMap h)
  funext i
  rw [List.map_map]
  exact section_read (outer i) (st i) (ri i)

private theorem section_perimeters (w : List (Syllable A)) (path : A ∗ A → List (Syllable A))
    (a : A) (cs : List (ConjugateFactor (A ∗ A))) :
    let st (i : Fin cs.length) := paddedStem (path (cs.get i).1)
    let ri (i : Fin cs.length) := paddedRim w (cs.get i).2.val
    let lab := cutLabel (fun i ↦ if i.val = 0 then a else 1) st ri
    (cutDarts (fun i ↦ (st i).length) (fun i ↦ (ri i).length)).map lab =
      earPerimeter w path a cs := by
  have eq₁ (l : List (ConjugateFactor (A ∗ A))) : earPerimeter w path 1 l =
      l.flatMap (fun c ↦ earSection w (path c.1) c.2.val 1) := by
    induction l with
    | nil => rfl
    | cons c l ih => rw [earPerimeter, List.flatMap_cons, ih]
  dsimp only
  rw [read_sections]
  let f (b : A) (c : ConjugateFactor (A ∗ A)) := earSection w (path c.1) c.2.val b
  calc _ = (List.finRange cs.length).flatMap (fun i ↦ if i.val = 0 then f a (cs.get i)
        else f 1 (cs.get i)) := by
          apply congrArg (fun h : Fin cs.length → List (Syllable A) ↦
            (List.finRange cs.length).flatMap h)
          funext i
          by_cases hi : i.val = 0 <;> simp [hi, f, earSection]
    _ = _ := by
      rw [flatMap_indices cs (f a) (f 1)]
      cases cs with
      | nil => rfl
      | cons c cs => rw [earPerimeter, eq₁]

private abbrev stemOccurrences {n : ℕ} (s : Fin n → ℕ) := Σ i, Fin (s i)

private def stemIndices {n : ℕ} (s : Fin n → ℕ) : List (stemOccurrences s) :=
  (List.finRange n).flatMap fun i ↦ (List.finRange (s i)).map (Sigma.mk i)

private theorem stemIndices_nodup {n : ℕ} (s : Fin n → ℕ) : (stemIndices s).Nodup := by
  apply List.nodup_flatMap.mpr
  refine ⟨fun i _ ↦ (List.nodup_finRange _).map (show Function.Injective (Sigma.mk i) from
    fun a b e ↦ by simpa using e), ?_⟩
  refine (List.nodup_finRange n).imp fun {i j} hij ↦ List.disjoint_left.mpr ?_
  intro d hd he
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hd
  obtain ⟨b, _, eq⟩ := List.mem_map.mp he
  exact hij (congrArg Sigma.fst eq).symm

/-- No occurrence lies on two conjugator seams, including at repeated letters. -/
public theorem separate_stemBands {n : ℕ} (s r : Fin n → ℕ) : Separate (stemBands s r) := by
  let band (d : stemOccurrences s) := stemBand s r d.1 d.2
  have read : stemBands s r = (stemIndices s).map band := by
    rw [stemBands, stemIndices, List.map_flatMap]
    apply congrArg (fun f : Fin n → List (Band (CutDart s r)) ↦ (List.finRange n).flatMap f)
    funext i
    change (List.finRange (s i)).map (stemBand s r i) =
      ((List.finRange (s i)).map (Sigma.mk i)).map band
    rw [List.map_map]
    rfl
  rw [read, Separate, List.pairwise_map]
  apply (stemIndices_nodup s).imp
  intro a b hab
  obtain ⟨i, u⟩ := a
  obtain ⟨j, v⟩ := b
  by_cases e : i = j
  · subst j
    have hne : u ≠ v := fun e ↦ hab (congrArg (Sigma.mk i) e)
    simp [band, ends, stemBand, List.disjoint_left, hne]
  · simp [band, ends, stemBand, List.disjoint_left, e]

/-- On the named occurrences of the minimum factorization, the neutral-ear layout and its
flat colored faces coexist with the original path spellings and the length minimum. -/
public theorem minimal_named_layout (w : List (Syllable A)) (hw : Phase false w false) (a : A)
    (hne : a ≠ 1) (ha : inl a ∈ Subgroup.normalClosure {spellingValue w}) :
    ∃ (cs : List (ConjugateFactor (A ∗ A))) (path : A ∗ A → List (Syllable A)),
      (∀ g, spellingValue (path g) = g) ∧ (cs.map (factorValue (spellingValue w))).prod = inl a ∧
      cs.length ≤ (cs.map fun c ↦ c.2.val.natAbs).sum ∧
      (∀ ds : List (ConjugateFactor (A ∗ A)),
        (ds.map (factorValue (spellingValue w))).prod = inl a → cs.length ≤ ds.length) ∧
      let st (i : Fin cs.length) := paddedStem (path (cs.get i).1)
      let ri (i : Fin cs.length) := paddedRim w (cs.get i).2.val
      let lab := cutLabel (fun i ↦ if i.val = 0 then a⁻¹ else 1) st ri
      ∃ es fs, EarLayout lab (cutDarts (fun i ↦ (st i).length) (fun i ↦ (ri i).length)) es fs := by
  obtain ⟨cs, path, hp, he, hd, hm, ears⟩ := minimal_cut_ear_disk w hw a hne ha
  exact ⟨cs, path, hp, he, hd, hm, layout_of_ears ears _ _ (cutDarts_nodup _ _)
    (section_perimeters w path a⁻¹ cs)⟩

end MathlibExt.GroupTheory.WiegoldNormalRank
