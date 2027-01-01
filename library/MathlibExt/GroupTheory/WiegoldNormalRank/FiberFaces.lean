/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.WiegoldNormalRank.CycleFibers

/-!
# The actual face circuits in one component

Select the darts with a specified name, preserving list order. A homogeneous face is either
retained in full or contributes nothing. Thus face words, cyclic order and additive boundary
weights restrict without any rotations or repeated occurrences.
-/

namespace MathlibExt.GroupTheory.WiegoldNormalRank.Ribbon

variable {D C : Type*} [DecidableEq C] (name : D → C) (c : C)

/-- Select a dart if and only if it has the specified component name. -/
@[expose] public def inFiber (d : D) : Option {z // name z = c} :=
  if h : name d = c then some ⟨d, h⟩ else none

/-- Restrict a face word without changing the order of its darts. -/
@[expose] public def fiberWord (l : List D) : List {z // name z = c} := l.filterMap (inFiber name c)

/-- List the nonempty restricted circuits. -/
@[expose] public def fiberFaces : List (List D) → List (List {z // name z = c})
  | [] => []
  | f :: fs => if (fiberWord name c f).isEmpty then fiberFaces fs
      else fiberWord name c f :: fiberFaces fs

private theorem val_fiberWord (l : List D) : (fiberWord name c l).map Subtype.val =
    l.filter (fun d ↦ decide (name d = c)) := by
  induction l with
  | nil => rfl
  | cons d l ih => by_cases h : name d = c <;> simpa [fiberWord, inFiber, h] using ih

section Membership
variable {name c}

private theorem mem_fiberWord {l : List D} {z : {d // name d = c}} :
    z ∈ fiberWord name c l ↔ z.val ∈ l := by
  have h := List.mem_map_of_injective (f := Subtype.val) Subtype.val_injective
    (a := z) (l := fiberWord name c l)
  rw [val_fiberWord] at h
  exact h.symm.trans (by simp only [List.mem_filter, decide_eq_true_eq, z.property, and_true])

private theorem fiberFaces_mem {fs : List (List D)} {g : List {z // name z = c}} :
    g ∈ fiberFaces name c fs ↔ ∃ f ∈ fs, g = fiberWord name c f ∧ g ≠ [] := by
  induction fs with
  | nil => simp [fiberFaces]
  | cons f fs ih =>
    by_cases h : fiberWord name c f = []
    · simp [fiberFaces, h, ih]
    · simp [fiberFaces, h, ih]; aesop

end Membership

private theorem fibers_flatten (fs : List (List D)) :
    (fiberFaces name c fs).flatten = fiberWord name c fs.flatten := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    have eq : fiberWord name c (f ++ fs.flatten) =
        fiberWord name c f ++ fiberWord name c fs.flatten :=
      List.filterMap_append
    rw [List.flatten_cons, eq, fiberFaces]
    split
    · rename_i h
      rw [List.isEmpty_iff.mp h, List.nil_append, ih]
    · rw [List.flatten_cons, ih]

/-- An exterior occurrence in the fiber witnesses a nonempty list of local boundaries. -/
public theorem fiber_faces_ne_nil {fs : List (List D)} (z : {d // name d = c})
    (hz : z.val ∈ fs.flatten) : fiberFaces name c fs ≠ [] := by
  have hm : z ∈ (fiberFaces name c fs).flatten := by
    rw [fibers_flatten, mem_fiberWord]; exact hz
  intro he
  simp [he] at hm

/-- Restricting a dart partition gives a dart partition of the fiber. -/
public theorem fiber_partition {fs : List (List D)} (hf : FaceList fs) :
    FaceList (fiberFaces name c fs) := by
  refine ⟨?_, fun d ↦ ?_, fun g hg ↦ ?_⟩
  · rw [fibers_flatten]
    apply List.Nodup.of_map (f := Subtype.val)
    rw [val_fiberWord]; exact hf.nodup.filter _
  · rw [fibers_flatten, mem_fiberWord]; exact hf.covers _
  · obtain ⟨_, _, _, ne⟩ := (fiberFaces_mem (name := name) (c := c)).mp hg; exact ne

/-- A face of an invariant fiber projects to an entire original face, not a subword. -/
public theorem fiber_face_projects {fs : List (List D)}
    (mono : ∀ f ∈ fs, ∀ x ∈ f, ∀ y ∈ f, name x = name y) {g : List {z // name z = c}}
    (hg : g ∈ fiberFaces name c fs) : g.map Subtype.val ∈ fs := by
  obtain ⟨f, hf, rfl, hn⟩ := (fiberFaces_mem (name := name) (c := c)).mp hg
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hn
  rw [val_fiberWord, List.filter_eq_self.mpr]
  · exact hf
  · intro y hy
    exact decide_eq_true ((mono f hf y hy _ (mem_fiberWord.mp hx)).trans x.property)

/-- Restriction preserves the successor of each original face. -/
public theorem fiber_face_step [DecidableEq D] {fs : List (List D)} (hf : FaceList fs)
    (h : ∀ d, name (facePerm fs d) = name d) (z : {d // name d = c}) :
    (facePerm (fiberFaces name c fs) z).val = facePerm fs z.val := by
  have F := fiber_partition name c hf
  obtain ⟨f, hm, hz⟩ := List.mem_flatten.mp (F.covers z)
  have mono := fun g (hg : g ∈ fs) x (hx : x ∈ g) y (hy : y ∈ g) ↦ hf.uniform name h hg hx hy
  have full := fiber_face_projects name c mono hm
  rw [facePerm_on F.nodup hm hz, facePerm_on hf.nodup full (List.mem_map_of_mem hz)]
  exact (map_cycle Subtype.val Subtype.val_injective _
    ((List.nodup_flatten.mp F.nodup).1 _ hm) z hz).symm

/-- Localize the two parts of a boundary/interior partition independently. -/
public theorem fiberFaces_append (a b : List (List D)) :
    fiberFaces name c (a ++ b) = fiberFaces name c a ++ fiberFaces name c b := by
  induction a with
  | nil => rfl
  | cons f fs ih => by_cases h : fiberWord name c f = [] <;> simp [fiberFaces, h, ih]

/-- Every weighted nonempty homogeneous face contributes to exactly one local sum. -/
public theorem sum_fiber_faces [Fintype C] (fs : List (List D)) (weight : List D → ℕ)
    (hne : ∀ f ∈ fs, f ≠ []) (mono : ∀ f ∈ fs, ∀ x ∈ f, ∀ y ∈ f, name x = name y) :
    ∑ t, ((fiberFaces name t fs).map (fun g ↦ weight (g.map Subtype.val))).sum =
      (fs.map weight).sum := by
  induction fs with
  | nil => simp [fiberFaces]
  | cons f fs ih =>
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil f (hne f List.mem_cons_self)
    have fiber (t : C) :
        ((fiberFaces name t (f :: fs)).map (fun g ↦ weight (g.map Subtype.val))).sum =
        (if name x = t then weight f else 0) +
          ((fiberFaces name t fs).map (fun g ↦ weight (g.map Subtype.val))).sum := by
      have constant (y : D) (hy : y ∈ f) := mono f List.mem_cons_self y hy x hx
      by_cases eq : name x = t
      · have whole : (fiberWord name t f).map Subtype.val = f := by
          rw [val_fiberWord]
          exact List.filter_eq_self.mpr fun y hy ↦ decide_eq_true ((constant y hy).trans eq)
        have ne : fiberWord name t f ≠ [] := fun h ↦
          hne f List.mem_cons_self (by simpa [h] using whole.symm)
        have val : (fiberWord name t f).unattach = f := whole
        simp [fiberFaces, ne, val, eq]
      · have empty : fiberWord name t f = [] := by
          apply List.eq_nil_iff_forall_not_mem.mpr
          intro z hz
          exact eq ((constant _ (mem_fiberWord.mp hz)).symm.trans z.property)
        simp [fiberFaces, eq, empty]
    simp only [fiber, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      List.map_cons, List.sum_cons]
    rw [ih (fun g hg ↦ hne g (List.mem_cons_of_mem _ hg))
      (fun g hg ↦ mono g (List.mem_cons_of_mem _ hg))]

end MathlibExt.GroupTheory.WiegoldNormalRank.Ribbon
