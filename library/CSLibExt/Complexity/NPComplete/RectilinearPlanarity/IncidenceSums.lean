/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.FaceColors
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Summation over the two sides of edges

The quadrant partition excludes repeated outgoing rays. It follows
that a directed edge has a unique face on the left. We can therefore
sum a function of the face and the edge either by edges or by faces.
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
variable {V : Finset ℕ} {F : Multiset (List Step)} {l : List Step} {a : Step} {e : Dart}

/-- A face cannot be empty since its signed rotation has absolute value four. -/
theorem Face.nonempty (h : Face l) : ∃ a, a ∈ l := by
  cases l with
  | nil => simpa [rotation] using h.angle
  | cons a l => exact ⟨a, List.mem_cons_self⟩

/-- Directed sides occurring in a system of face boundaries. -/
def sides (F : Multiset (List Step)) : Finset Dart := (darts F).toFinset

/-- Choose a boundary traversing `e`, or the empty list if none does. -/
def owner (F : Multiset (List Step)) (e : Dart) : List Step :=
  if h : e ∈ darts F then (mem_darts.mp h).choose else []

/-- A directed side in the system is traversed by a step on its chosen boundary. -/
theorem owner_spec (he : e ∈ sides F) :
    owner F e ∈ F ∧ ∃ a ∈ owner F e, a.edge = e := by
  have h := Multiset.mem_toFinset.mp he
  unfold owner
  simp only [h, ↓reduceDIte]
  exact (mem_darts.mp h).choose_spec

/-- Every step from a constituent boundary contributes a directed side. -/
theorem side_of_step (hl : l ∈ F) (ha : a ∈ l) : a.edge ∈ sides F :=
  Multiset.mem_toFinset.mpr (mem_darts.mpr ⟨l, hl, a, ha, rfl⟩)

namespace Disk

private theorem nodup_image {α β γ : Type} {s : Multiset α} {f : α → Multiset β}
    (hn : (s.bind f).Nodup) (g : α → γ)
    (h : ∀ a ∈ s, ∀ b ∈ s, g a = g b → ∃ x ∈ f a, x ∈ f b) :
    (s.map g).Nodup := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    rw [Multiset.cons_bind, Multiset.nodup_add] at hn
    rw [Multiset.map_cons, Multiset.nodup_cons]
    constructor
    · intro he
      obtain ⟨b, hb, e⟩ := Multiset.mem_map.mp he
      obtain ⟨x, hx, hy⟩ := h a (by simp) b (by simp [hb]) e.symm
      exact Multiset.disjoint_left.mp hn.2.2 hx (Multiset.mem_bind.mpr ⟨b, hb, hy⟩)
    · exact ih hn.2.1 fun x hx y hy => h x (by simp [hx]) y (by simp [hy])

/-- No initial vertex-heading pair occurs twice among the directed
sides of a disk. -/
theorem rays_nodup (h : Disk V F) :
    ((darts F).map fun e => (e.src, e.dir)).Nodup := by
  rw [darts, Multiset.map_map]
  apply nodup_image h.unique_sectors
  intro a _ b _ he
  exact ⟨_, a.first_sector, (show (a.edge.src, a.edge.dir) = (b.edge.src, b.edge.dir)
    from he).symm ▸ b.first_sector⟩

/-- Directed sides of a disk have multiplicity one. -/
theorem darts_nodup (h : Disk V F) : (darts F).Nodup :=
  Multiset.Nodup.of_map _ h.rays_nodup

/-- Each face of a disk occurs once. -/
theorem faces_nodup (h : Disk V F) : F.Nodup := by
  have h' : (steps F).Nodup := Multiset.Nodup.of_map _ h.darts_nodup
  apply Multiset.Nodup.of_map (fun x : List Step => x)
  apply nodup_image h'
  intro l hl r _ he
  subst r
  obtain ⟨a, ha⟩ := (h.face _ hl).nonempty
  exact ⟨a, by simpa using ha, by simpa using ha⟩

/-- The chosen boundary for a step in a disk is its original face. -/
theorem owner_eq (h : Disk V F) (hl : l ∈ F) (ha : a ∈ l) : owner F a.edge = l := by
  obtain ⟨hr, b, hb, he⟩ := owner_spec (side_of_step hl ha)
  exact h.same_face hr hl hb ha b.first_sector (he.symm ▸ a.first_sector)

/-- Reversal preserves membership in the directed sides of a disk. -/
theorem reverse (h : Disk V F) (he : e ∈ sides F) : e.rev ∈ sides F := by
  apply Multiset.mem_toFinset.mpr
  rw [← h.paired]
  exact Multiset.mem_map.mpr ⟨e, Multiset.mem_toFinset.mp he, rfl⟩

/-- Both endpoints of a directed side of a disk lie in its vertex set. -/
theorem endpoints (h : Disk V F) (he : e ∈ sides F) : e.src ∈ V ∧ e.dst ∈ V := by
  have hs {d : Dart} (hd : d ∈ sides F) : d.src ∈ V := by
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_toFinset.mp hd)
    exact h.source ha
  exact ⟨hs he, hs (h.reverse he)⟩

variable {A : Type} [AddCommMonoid A]

/-- Summation over all directed sides of a disk is invariant under reversal. -/
theorem sum_reverse (h : Disk V F) (f : Dart → A) :
    ∑ e ∈ sides F, f e.rev = ∑ e ∈ sides F, f e :=
  Finset.sum_bij' (fun e _ => e.rev) (fun e _ => e.rev) (fun _ => h.reverse)
    (fun _ => h.reverse) (fun _ _ => Dart.rev_rev _) (fun _ _ => Dart.rev_rev _)
    (fun _ _ => rfl)

private theorem sum_edges (F : Multiset (List Step)) (f : Dart → A) :
    ((darts F).map f).sum =
      (F.map fun l => (l.map fun a => f a.edge).sum).sum := by
  induction F using Multiset.induction_on with
  | empty => simp [darts, steps]
  | cons l F ih =>
    simp only [darts, steps, Multiset.cons_bind, Multiset.map_add, Multiset.map_cons,
      Multiset.sum_cons, Multiset.sum_add, Multiset.map_coe, Multiset.sum_coe, List.map_map] at *
    rw [ih]
    rfl

/-- Sum a weight on directed sides with the owning face as an argument
by traversing the simple boundaries of the disk. -/
theorem sum_faces (h : Disk V F) (f : List Step → Dart → A) :
    ∑ e ∈ sides F, f (owner F e) e =
      ∑ l ∈ F.toFinset, (l.map fun a => f l a.edge).sum := by
  have hd (g : Dart → A) : ∑ e ∈ sides F, g e =
      ∑ l ∈ F.toFinset, (l.map fun a => g a.edge).sum := by
    simp only [sides, Finset.sum, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr h.darts_nodup,
      Multiset.dedup_eq_self.mpr h.faces_nodup]
    exact sum_edges F g
  rw [hd]
  refine Finset.sum_congr rfl fun l hl => congrArg List.sum (List.map_congr_left fun a ha => ?_)
  rw [h.owner_eq (Multiset.mem_toFinset.mp hl) ha]

end Disk

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
