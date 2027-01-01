/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.WiegoldNormalRank.OpenedPieces
public import MathlibExt.GroupTheory.WiegoldNormalRank.WeakDiskSigns

/-!
# The global sign inequality for an opened patch

Extend the terminal matching by the identity on the auxiliary marks. On a terminal the cut
switches the continuation to its mate, whose sign is opposite. At every other occurrence both
comparisons contribute zero. This compares the original rim count to the cut-face count on the
same occurrence set; it does not treat a padding mark as a relator segment.
-/

namespace MathlibExt.GroupTheory.WiegoldNormalRank.Ribbon

open Equiv Equiv.Perm MetaMathlibExt Monoid.Coprod

variable {T B : Type*}

/-- Extend a matching of selected occurrences by fixing every other occurrence. -/
public noncomputable def extendMate (f : T → B) (hf : Function.Injective f) (m : Perm T) : Perm B :=
  by classical exact m.extendDomain (Equiv.ofInjective f hf)

/-- At a selected occurrence precisely the selected mate is used. -/
public theorem mate_at (f : T → B) (hf : Function.Injective f) (m : Perm T) (x : T) :
    extendMate f hf m (f x) = f (m x) := by
  classical
  exact m.extendDomain_apply_image (Equiv.ofInjective f hf) x

/-- Outside the selected occurrences the cut leaves the continuation alone. -/
public theorem mate_off (f : T → B) (hf : Function.Injective f) (m : Perm T) {z : B}
    (hz : z ∉ Set.range f) : extendMate f hf m z = z := by
  classical
  exact m.extendDomain_apply_not_subtype (Equiv.ofInjective f hf) hz

/-- Count occurrences whose sign differs from their successor's sign. This uses `Nat.card`:
if infinitely many occurrences change sign, the result is zero. -/
@[expose] public noncomputable def signCount (p : Perm B) (b : B → Bool) : ℕ :=
  Nat.card {z // b z ≠ b (p z)}

/-- Evaluate the occurrence count using any enumeration of the finite type. -/
public theorem signCount_filter [Fintype B] (p : Perm B) (b : B → Bool) :
    signCount p b = (Finset.univ.filter (fun z ↦ b z ≠ b (p z))).card := by
  simp [signCount, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Comparisons on the old rims and new cut circuits together account for exactly the
selected terminals, provided nonterminal marks have the sign of their old successor. -/
public theorem cut_sign_total [Finite B] [Fintype T] (p : Perm B) (f : T → B)
    (hf : Function.Injective f) (m : Perm T) (sg : B → Bool)
    (flip : ∀ x, sg (f (m x)) ≠ sg (f x)) (still : ∀ z ∉ Set.range f, sg z = sg (p z)) :
    signCount (p * extendMate f hf m) sg + signCount p sg = Fintype.card T := by
  classical
  let finiteB := Fintype.ofFinite B
  let q := p * extendMate f hf m
  let A := Finset.univ.filter (fun x : T ↦ sg (f x) = sg (p (f x)))
  have first : signCount q sg = A.card := by
    rw [signCount_filter]
    symm
    apply Finset.card_bij (fun t _ ↦ f (m.symm t))
    · intro t ht
      have good := (Finset.mem_filter.mp ht).2
      have h := flip (m.symm t)
      simp only [m.apply_symm_apply] at h
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        change sg (f (m.symm t)) ≠ sg (p (extendMate f hf m (f (m.symm t))))
        rw [mate_at, m.apply_symm_apply, ← good]; exact h.symm⟩
    · exact fun _ _ _ _ h ↦ m.symm.injective (hf h)
    · intro z hz
      have diff : sg z ≠ sg (q z) := (Finset.mem_filter.mp hz).2
      by_cases hit : z ∈ Set.range f
      · obtain ⟨t, rfl⟩ := hit
        change sg (f t) ≠ sg (p (extendMate f hf m (f t))) at diff
        rw [mate_at] at diff
        have bit (a b c : Bool) (h : a ≠ b) (k : a ≠ c) : b = c := by
          cases a <;> cases b <;> cases c <;> simp_all
        exact ⟨m t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, bit _ _ _ (flip t).symm diff⟩,
          congrArg f (m.symm_apply_apply t)⟩
      · exact (diff (by simpa only [q, mul_apply, mate_off f hf m hit] using still z hit)).elim
  have second : signCount p sg =
      (Finset.univ.filter fun t : T ↦ ¬sg (f t) = sg (p (f t))).card := by
    rw [signCount_filter]
    symm
    apply Finset.card_bij (fun t _ ↦ f t)
    · intro t ht; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht).2⟩
    · exact fun _ _ _ _ h ↦ hf h
    · intro z hz
      have ne : sg z ≠ sg (p z) := (Finset.mem_filter.mp hz).2
      by_cases hit : z ∈ Set.range f
      · obtain ⟨t, rfl⟩ := hit; exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ne⟩, rfl⟩
      · exact (ne (still z hit)).elim
  change signCount q sg + _ = _
  rw [first, second, Finset.card_filter_add_card_filter_not]; exact Finset.card_univ

/-- Compare the two sign counts on an actual opened map. Auxiliary darts must have the
sign of their original successor. Only a flat exterior circuit needs to supply two changes.
The resulting upper bound is on the *uncut* rim successor, with no remaining piece data. -/
public theorem original_sign_bound {D A : Type*} [Group A] [Fintype D] [DecidableEq D] [Fintype T]
    (ss arcs : List (Band D)) (bs : List (Border ss)) (b : Perm D) (out : Perm (Border ss))
    (lab : D → Syllable A) (fs : List (List D)) (hi : FaceList fs)
    (he : facePerm fs = pairing arcs * b) (flat : ∀ g ∈ fs, ColorFlat lab g)
    (f : T → Border ss) (hf : Function.Injective f) (m : Perm T) (holes : ℕ)
    (H : OpenPatch ss arcs bs b out lab (fun t ↦ .inr (.inr (f t))) m fs.length holes)
    (sg : Border ss → Bool) (flip : ∀ t, sg (f (m t)) ≠ sg (f t))
    (still : ∀ z ∉ Set.range f, sg z = sg (out z))
    (disk : ∀ g : List (Border ss), g ≠ [] → g.Nodup →
      (∀ z ∈ g, g.formPerm z = (out * extendMate f hf m) z) →
      wordValue (fun z : Border ss ↦ (syllableValue (lab z.val))⁻¹) g = 1 →
      2 ≤ cyclicChanges (g.map sg)) : signCount out sg + 2 ≤ 2 * holes := by
  obtain ⟨q, rr, opened⟩ := H
  let Q := out * extendMate f hf m
  let ex (o : Border ss) : PatchDart ss := .inr (.inr o)
  have cutEq : q = patchSuccessor ss arcs b Q := by
    apply Equiv.ext
    rintro (d | (j | o))
    · exact opened.off_terminal _ (by rintro ⟨_, hh⟩; cases hh)
    · exact opened.off_terminal _ (by rintro ⟨_, hh⟩; cases hh)
    · change q (ex o) = ex (out (extendMate f hf m o))
      by_cases hit : o ∈ Set.range f
      · obtain ⟨t, rfl⟩ := hit
        rw [mate_at]; exact opened.at_terminal t
      · rw [mate_off f hf m hit]
        exact opened.off_terminal _ (fun ⟨t, ht⟩ ↦
          hit ⟨t, Sum.inr_injective (Sum.inr_injective ht)⟩)
  obtain ⟨gs, hg, hgQ⟩ := exists_faces Q
  let I := fs.map (expandFace ss b)
  let O := gs.map (List.map ex)
  have list : FaceList (I ++ O) := patchFaces_list ss b hi hg
  have next : facePerm (I ++ O) = q :=
    (patchFaces_successor ss b hi hg he Q hgQ).trans cutEq.symm
  let sign : PatchDart ss → Bool := Sum.elim (fun _ ↦ false) (Sum.elim (fun _ ↦ false) sg)
  let score (g : List (PatchDart ss)) := cyclicChanges (g.map sign)
  have sum := summed_piece_bound I O rr (patchLabel ss lab) list opened.separate opened.inverse
    opened.gap (by
      intro d
      obtain ⟨z, hz, h⟩ := opened.touches d
      rw [next]
      rcases z with z | (z | o)
      · exact hz.elim
      · exact hz.elim
      · refine ⟨ex o, ?_, h⟩
        obtain ⟨g, h₁, h₂⟩ := List.mem_flatten.mp (hg.covers o)
        exact List.mem_flatten.mpr ⟨_, List.mem_map_of_mem h₁, List.mem_map_of_mem h₂⟩)
    (fun g h ↦ by
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h
      exact expandFace_flat _ _ _ _ (flat _ hv))
    score (by
      intro g h hh
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h
      have vword : wordValue (fun z : Border ss ↦ (syllableValue (lab z.val))⁻¹) v = 1 := by
        simpa only [wordValue, List.map_map, Function.comp_def, ex, patchLabel] using hh
      have h₂ := disk v (hg.nonempty v hv) ((List.nodup_flatten.mp hg.nodup).1 v hv)
        (fun z hz ↦ (facePerm_on hg.nodup hv hz).symm.trans (DFunLike.congr_fun hgQ z)) vword
      simpa only [score, List.map_map, Function.comp_def, ex, sign, Sum.elim_inr] using h₂)
  have sc : (O.map score).sum = signCount Q sg := by
    have same : O.map score = gs.map (fun v ↦ cyclicChanges (v.map sg)) := by
      simp only [O, List.map_map, score, Function.comp_def, sign, ex, Sum.elim_inr]
    rw [same, sum_circuit_changes _ hg, hgQ, signCount_filter]
  rw [next, sc] at sum
  have cnt : I.length = fs.length := List.length_map _
  have total := cut_sign_total out f hf m sg flip still
  have euler := opened.euler
  change signCount Q sg + signCount out sg = Fintype.card T at total
  omega

end MathlibExt.GroupTheory.WiegoldNormalRank.Ribbon
