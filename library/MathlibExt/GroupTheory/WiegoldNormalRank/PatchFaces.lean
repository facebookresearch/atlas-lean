/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.WiegoldNormalRank.SewnVertices
public import MathlibExt.GroupTheory.WiegoldNormalRank.FaceJoin

/-!
# Reading face words on the expanded patch

Each interior segment is followed by one chord of label one. The exterior circuits are copied
without any interleaving. These ordered lists enumerate the face successor used by neutral paths,
not just a permutation with the same number of cycles.
-/

namespace MathlibExt.GroupTheory.WiegoldNormalRank.Ribbon

open Equiv Equiv.Perm Monoid.Coprod

variable {D A : Type*} [Group A]

private abbrev sg {ss : List (Band D)} (d : D) : PatchDart ss := .inl d
private abbrev ch {ss : List (Band D)} (d : D) : PatchDart ss := .inr (.inl d)
private abbrev ex {ss : List (Band D)} (d : Border ss) : PatchDart ss := .inr (.inr d)

/-- The two oriented darts encountered on the expanded polygon per original occurrence. -/
@[expose] public def expandFace (ss : List (Band D)) (b : Perm D) (f : List D) :
    List (PatchDart ss) := f.flatMap (fun d ↦ [.inl d, .inr (.inl (b d))])

/-- Complete ordered enumeration, with interior faces preceding the exterior circles. -/
@[expose] public def patchFaces (ss : List (Band D)) (b : Perm D) (fs : List (List D))
    (outside : List (List (Border ss))) : List (List (PatchDart ss)) :=
  fs.map (expandFace ss b) ++ outside.map (List.map fun o ↦ .inr (.inr o))

private theorem inside_flatten (ss : List (Band D)) (b : Perm D) (fs : List (List D)) :
    (fs.map (expandFace ss b)).flatten = expandFace ss b fs.flatten := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    simp only [List.map_cons, List.flatten_cons, ih, expandFace, List.flatMap_append]

private theorem expand_nodup (ss : List (Band D)) (b : Perm D) (f : List D) (h : f.Nodup) :
    (expandFace ss b f).Nodup := by
  apply List.nodup_flatMap.mpr
  refine ⟨fun _ _ ↦ by simp, h.imp ?_⟩
  intro i j hne
  simp [List.disjoint_left, hne]

private theorem exterior_inj (ss : List (Band D)) : Function.Injective (ex (ss := ss)) :=
  Sum.inr_injective.comp Sum.inr_injective

/-- Interior flatness is unchanged by inserting the neutral chord darts. -/
public theorem expandFace_flat (ss : List (Band D)) (b : Perm D) (lab : D → Syllable A)
    (f : List D) (hf : ColorFlat lab f) :
    wordValue (patchLabel ss lab) (expandFace ss b f) = 1 := by
  have val (g : List D) : wordValue (patchLabel ss lab) (expandFace ss b g) =
      (g.map (fun d ↦ syllableValue (lab d))).prod := by
    induction g with
    | nil => rfl
    | cons x g ih => simpa [wordValue, expandFace, patchLabel] using ih
  obtain ⟨_, ⟨c, hc⟩, hp⟩ := hf
  rw [val]
  let inc : A →* A ∗ A := if c then inr else inl
  have hm : f.map (fun d ↦ syllableValue (lab d)) = (f.map (fun d ↦ (lab d).2)).map inc := by
    rw [List.map_map]
    exact List.map_congr_left fun d hd ↦ by cases c <;> simp [syllableValue, hc d hd, inc]
  rw [hm, ← map_list_prod, hp, map_one]

/-- The expanded faces cover each patch dart exactly once. -/
public theorem patchFaces_list (ss : List (Band D)) (b : Perm D) {fs : List (List D)}
    {outside : List (List (Border ss))} (hi : FaceList fs) (ho : FaceList outside) :
    FaceList (patchFaces ss b fs outside) := by
  let ext := ex (ss := ss)
  have fl : (patchFaces ss b fs outside).flatten = expandFace ss b fs.flatten ++
      outside.flatten.map ext := by simp [patchFaces, inside_flatten, ext, ← List.map_flatten]
  refine ⟨?_, fun d ↦ ?_, fun f hf ↦ ?_⟩
  · rw [fl, List.nodup_append]
    refine ⟨expand_nodup _ _ _ hi.nodup, ho.nodup.map (exterior_inj ss), ?_⟩
    intro d hd t ht eq
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp ht
    obtain ⟨x, _, hh⟩ := List.mem_flatMap.mp hd
    simp [eq, ext, ex] at hh
  · rw [fl, List.mem_append]
    rcases d with d | (j | o)
    · exact Or.inl (List.mem_flatMap.mpr ⟨d, hi.covers d, List.mem_cons_self⟩)
    · exact Or.inl (List.mem_flatMap.mpr ⟨b.symm j, hi.covers _, by simp⟩)
    · exact Or.inr (List.mem_map_of_mem (ho.covers o))
  · rcases List.mem_append.mp hf with hf | hf <;> obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
    · rcases g with _ | ⟨x, l⟩
      · exact (hi.nonempty [] hg rfl).elim
      · exact List.cons_ne_nil _ _
    · intro he; exact ho.nonempty _ hg (List.map_eq_nil_iff.mp he)

variable [DecidableEq D]

/-- The cyclic order of the full face list agrees dart-for-dart with the patch successor. -/
public theorem patchFaces_successor (ss : List (Band D)) (b : Perm D) {arcs : List (Band D)}
    {fs : List (List D)} {outside : List (List (Border ss))} (hi : FaceList fs)
    (ho : FaceList outside) (he : facePerm fs = pairing arcs * b) (out : Perm (Border ss))
    (hout : facePerm outside = out) :
    facePerm (patchFaces ss b fs outside) = patchSuccessor ss arcs b out := by
  let F := patchFaces ss b fs outside
  let p := patchSuccessor ss arcs b out
  have hF := patchFaces_list ss b hi ho
  ext d
  obtain ⟨f, hf, hd⟩ := List.mem_flatten.mp (hF.covers d)
  rw [facePerm_on hF.nodup hf hd]
  rcases List.mem_append.mp hf with fin | fout
  · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp fin
    have gn := (List.nodup_flatten.mp hi.nodup).1 _ hg
    apply paired_circuit g gn (sg (ss := ss)) (ch ∘ b) p (by intros; rfl) _
      (expand_nodup _ _ _ gn) _ hd
    intro z hz
    change sg ((pairing arcs * b) z) = sg (g.formPerm z)
    rw [← he, facePerm_on hi.nodup hg hz]
  · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp fout
    obtain ⟨o, ho', rfl⟩ := List.mem_map.mp hd
    rw [map_cycle _ (exterior_inj ss) _ ((List.nodup_flatten.mp ho.nodup).1 _ hg) _ ho']
    exact congrArg ex ((facePerm_on ho.nodup hg ho').symm.trans (DFunLike.congr_fun hout o))

end MathlibExt.GroupTheory.WiegoldNormalRank.Ribbon
