/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.Potential

/-!
# A bound on faces unable to reach the exterior

Pass from a face to the neighboring face through a side with a
specified heading. If some faces cannot reach the exterior, apply
the current dimension bound on the complementary faces, vertices
and edges. The original Euler identity gives a strict upper bound
on the number of sides incident to the unreachable faces.
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
variable {V : Finset ℕ} {F : Multiset (List Step)} {S : Finset (List Step)}
  {a : Fin 4} {l o : List Step} {e : Dart}

/-- A transition across a side of a prescribed heading, from its
left face to its right face. -/
def Across (F : Multiset (List Step)) (a : Fin 4) (l r : List Step) : Prop :=
  ∃ e ∈ sides F, e.dir = a ∧ owner F e = l ∧ owner F e.rev = r

open Classical in
/-- Faces of the system from which the target face cannot be reached
by transitions across sides of heading `a`. -/
def blocked (F : Multiset (List Step)) (a : Fin 4) (o : List Step) : Finset (List Step) :=
  F.toFinset.filter fun l => ¬Relation.ReflTransGen (Across F a) l o

/-- Membership in the unreachable set. -/
theorem mem_blocked :
    l ∈ blocked F a o ↔ l ∈ F ∧ ¬Relation.ReflTransGen (Across F a) l o := by
  classical
  simp [blocked]

/-- Both orientations of all edges incident to the faces in `S`. -/
def touching (F : Multiset (List Step)) (S : Finset (List Step)) : Finset Dart :=
  (sides F).filter fun e => owner F e ∈ S ∨ owner F e.rev ∈ S

/-- Vertices of the edges incident to the chosen faces. -/
def touched (F : Multiset (List Step)) (S : Finset (List Step)) : Finset ℕ :=
  (touching F S).image Dart.src

namespace Disk

/-- In a disk, reversing a directed side touching `S` gives another side touching `S`. -/
theorem touching_rev (h : Disk V F) (he : e ∈ touching F S) : e.rev ∈ touching F S := by
  obtain ⟨hm, ht⟩ := Finset.mem_filter.mp he
  exact Finset.mem_filter.mpr ⟨h.reverse hm, by rw [Dart.rev_rev]; exact ht.symm⟩

/-- In a disk, both endpoints of a side touching `S` are touched vertices. -/
theorem touched_ends (h : Disk V F) (he : e ∈ touching F S) :
    e.src ∈ touched F S ∧ e.dst ∈ touched F S :=
  ⟨Finset.mem_image_of_mem _ he, Finset.mem_image_of_mem Dart.src (h.touching_rev he)⟩

/-- In a disk, if a side of heading `a` has blocked left face, its right face is also
blocked for the same target and heading. -/
theorem blocked_next (h : Disk V F) (he : e ∈ sides F) (hd : e.dir = a)
    (hl : owner F e ∈ blocked F a o) : owner F e.rev ∈ blocked F a o :=
  mem_blocked.mpr ⟨(owner_spec (h.reverse he)).1, fun hp => (mem_blocked.mp hl).2
    (.head (show Across F a _ _ from ⟨e, he, hd, rfl, rfl⟩) hp)⟩

private theorem zero_reachable (h : Disk V F) {g : List Step → ℚ}
    (ho : g o = 0) (hz : ∀ e ∈ sides F \ touching F (blocked F a o), jump F g e = 0)
    (hl : Relation.ReflTransGen (Across F a) l o) : g l = 0 := by
  induction hl using Relation.ReflTransGen.head_induction_on with
  | refl => exact ho
  | head hab hbc ih =>
    obtain ⟨e, he, hd, rfl, rfl⟩ := hab
    have hm : e ∉ touching F (blocked F a o) := by
      intro ht
      have hn : owner F e.rev ∉ blocked F a o := fun hp => (mem_blocked.mp hp).2 hbc
      rcases (Finset.mem_filter.mp ht).2 with ht | ht
      · exact hn (h.blocked_next he hd ht)
      exact hn ht
    exact (sub_eq_zero.mp (hz _ (Finset.mem_sdiff.mpr ⟨he, hm⟩))).trans ih

/-- For a target face of a disk, suppose the family unable to reach it across sides of
heading `a` is nonempty. The number of directed sides touching that family is strictly
less than twice the sum of its numbers of faces and touched vertices. -/
theorem blocked_bound (h : Disk V F) (ho : o ∈ F) (ha : (blocked F a o).Nonempty) :
    (touching F (blocked F a o)).card <
      2 * ((touched F (blocked F a o)).card + (blocked F a o).card) := by
  classical
  let S := blocked F a o
  let B := sides F \ touching F S
  let U := V \ touched F S
  let A := (F.toFinset \ S).erase o
  have hs : S ⊆ F.toFinset := Finset.filter_subset _ _
  have hb : touching F S ⊆ sides F := Finset.filter_subset _ _
  have hv : touched F S ⊆ V := by
    intro v h'
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp h'
    exact (h.endpoints (hb he)).1
  have ht : ∀ e ∈ B, e.rev ∈ B := by
    intro e he
    obtain ⟨hm, hn⟩ := Finset.mem_sdiff.mp he
    exact Finset.mem_sdiff.mpr ⟨h.reverse hm, fun hh => hn (by
      simpa only [Dart.rev_rev] using h.touching_rev hh)⟩
  have hm : o ∈ F.toFinset \ S := Finset.mem_sdiff.mpr
    ⟨Multiset.mem_toFinset.mpr ho, fun h => (mem_blocked.mp h).2 .refl⟩
  obtain ⟨l, hl⟩ := ha
  have hl' := (mem_blocked.mp hl).1
  obtain ⟨b, hbl⟩ := (h.face _ hl').nonempty
  have he : b.edge ∈ touching F S := Finset.mem_filter.mpr
    ⟨side_of_step hl' hbl, Or.inl (by rwa [h.owner_eq hl' hbl])⟩
  have hx : b.edge.src ∉ U := fun hh => (Finset.mem_sdiff.mp hh).2 (h.touched_ends he).1
  have hc : 2 * (U.card + A.card) ≤ B.card := by
    refine (current_count ht (h.detects (hv (h.touched_ends he).1) hx
      Finset.sdiff_subset Finset.sdiff_subset ?_ ?_)).1
    · intro d hd hn
      have hp : d ∈ touching F S := by
        by_contra e
        exact hn (Finset.mem_sdiff.mpr ⟨hd, e⟩)
      obtain ⟨hx, hy⟩ := h.touched_ends hp
      exact ⟨fun hh => (Finset.mem_sdiff.mp hh).2 hx, fun hh => (Finset.mem_sdiff.mp hh).2 hy⟩
    intro g hg hz
    funext r
    by_cases hr : r ∈ A
    · obtain ⟨hr', hn⟩ := Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hr)
      exact h.zero_reachable (hg o (Finset.notMem_erase _ _)) hz
        (Classical.byContradiction fun n => hn (mem_blocked.mpr ⟨Multiset.mem_toFinset.mp hr', n⟩))
    exact hg r hr
  have hp := Finset.card_pos.mpr ⟨o, hm⟩
  simp only [U, A, B, Finset.card_erase_of_mem hm, Finset.card_sdiff_of_subset hs,
    Finset.card_sdiff_of_subset hv, Finset.card_sdiff_of_subset hb] at hc hp
  have hu := h.euler
  have hb' := Finset.card_le_card hb
  have hv' := Finset.card_le_card hv
  have hd : (sides F).card = (darts F).card := Multiset.toFinset_card_of_nodup h.darts_nodup
  have hf := Multiset.toFinset_card_of_nodup h.faces_nodup
  change (touching F S).card < 2 * ((touched F S).card + S.card)
  omega

end Disk

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
