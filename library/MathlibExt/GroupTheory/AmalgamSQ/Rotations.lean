/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.AmalgamSQ.CyclicGalleries
public import MathlibExt.GroupTheory.AmalgamSQ.Intervals
public import MathlibExt.GroupTheory.AmalgamSQ.MarkedGalleries

/-!
# Adjoining translations along axes

At a vertex representing a convex set, allow a step by any rotation whose axis
meets the set and which moves the vertex. Assume each such intersection has
small diameter. The group preserving the resulting component has no nonidentity
element with bounded powers if the same holds for the old vertex stabilizers.
-/

@[expose] public section

open scoped Pointwise

namespace MathlibExt.GroupTheory.AmalgamSQ

/-- An equivariant family of translations and their nonzero powers, indexed by
their convex axes. Only a long central segment and unbounded powers will be used. -/
structure Rotations {V : Type*} (T : Tree V) (G : Type*) [Group G] [MulAction G V]
    (δ : ℕ) where
  /-- Group elements preserve distance. -/
  iso : T.Isometric G
  /-- A rotation on a given carrier. -/
  rot : Set V → G → Prop
  /-- Axes are nonempty. -/
  nonempty : ∀ ⦃A g⦄, rot A g → A.Nonempty
  /-- Axes contain their chords. -/
  convex : ∀ ⦃A g⦄, rot A g → T.Convex A
  /-- A rotation preserves its axis. -/
  stable : ∀ ⦃A g⦄, rot A g → g • A = A
  /-- Nontrivial rotations have unbounded forward orbits. -/
  unbounded : ∀ ⦃A g⦄, rot A g → ¬T.Bounded g
  /-- A point on the axis and its image have a mark far from both. -/
  long : ∀ ⦃A g⦄, rot A g → ∀ a ∈ A, ∃ m, T.On a m (g • a) ∧
    4 * δ + 5 < T.dist m a ∧ 4 * δ + 5 < T.dist m (g • a)
  /-- Rotations on one axis combine or cancel. -/
  mul : ∀ ⦃A g h⦄, rot A g → rot A h → g * h = 1 ∨ rot A (g * h)
  /-- Inverting a rotation reverses the direction on the same axis. -/
  inv : ∀ ⦃A g⦄, rot A g → rot A g⁻¹
  /-- The family is closed under conjugation. -/
  conj : ∀ ⦃A g⦄, rot A g → ∀ h, rot (h • A) (h * g * h⁻¹)
  /-- Distinct axes have small overlap. -/
  overlap : ∀ ⦃A g B h⦄, rot A g → rot B h → A ≠ B → T.Thin δ A B

namespace Rotations

variable {V G X : Type*} {T : Tree V} [Group G] [MulAction G V] [MulAction G X] {δ : ℕ}
    {R : Rotations T G δ} {S : X → Set V}

/-- Conditions on the convex sets indexed by the old vertices. An axis can meet
a set in a long segment only if its rotation fixes the corresponding vertex. -/
structure Placement (R : Rotations T G δ) (S : X → Set V) : Prop where
  /-- The sets are nonempty. -/
  nonempty : ∀ i, (S i).Nonempty
  /-- The sets are convex. -/
  convex : ∀ i, T.Convex (S i)
  /-- The group carries each set to the set of the translated vertex. -/
  equiv : ∀ (g : G) i, S (g • i) = g • S i
  /-- Bounded elements in old stabilizers are trivial. -/
  free : ∀ ⦃g : G⦄ ⦃i : X⦄, g • i = i → T.Bounded g → g = 1
  /-- Axes of rotations moving the vertex meet its set in bounded diameter. -/
  thin : ∀ ⦃A g⦄, R.rot A g → ∀ ⦃i : X⦄, g • i ≠ i → T.Thin (2 * δ + 3) A (S i)

namespace Placement

variable (d : R.Placement S) {i j : X} {A Y : Set V} {g : G}

/-- Turn from a vertex by a rotation meeting its set, omitting trivial steps. -/
def turns (d : R.Placement S) : Turns X (Set V) where
  step i A j := i ≠ j ∧ (A ∩ S i).Nonempty ∧ ∃ g, R.rot A g ∧ g • i = j
  flip := by
    rintro i A _ ⟨ne, ⟨a, ha⟩, g, hg, rfl⟩
    refine ⟨ne.symm, ?_, g⁻¹, R.inv hg, inv_smul_smul g i⟩
    rw [d.equiv, ← R.stable hg, ← Set.smul_set_inter]
    exact Set.smul_set_nonempty.mpr ⟨a, ha⟩
  fold := by
    rintro i A _ _ ⟨_, ha, g, hg, rfl⟩ ⟨_, _, h, hh, rfl⟩
    rw [← mul_smul]
    by_cases e : (h * g) • i = i
    · exact Or.inl e.symm
    rcases R.mul hh hg with he | hr
    · exact (e (by rw [he, one_smul])).elim
    · exact Or.inr ⟨Ne.symm e, ha, _, hr, rfl⟩

theorem equivariant (d : R.Placement S) : d.turns.Equivariant G := by
  rintro h i A _ ⟨ne, ha, g, hg, rfl⟩
  refine ⟨fun e => ne (smul_left_cancel h e), ?_, _, R.conj hg h, ?_⟩
  · rw [d.equiv, ← Set.smul_set_inter]
    exact Set.smul_set_nonempty.mpr ha
  · rw [mul_smul, inv_smul_smul, mul_smul]

theorem marking (d : R.Placement S) : Marking T δ d.turns S where
  convex := d.convex
  span := by
    rintro i A _ ⟨ne, ⟨a, ha, ha'⟩, g, hg, rfl⟩
    have ht := d.thin hg ne.symm
    have hu := ht.smul R.iso g
    rw [R.stable hg, ← d.equiv] at hu
    refine ⟨R.convex hg, ht, hu, a, ha, ha', g • a, ?_, ?_, R.long hg a ha⟩
    · exact R.stable hg ▸ Set.smul_mem_smul_set (a := g) ha
    · rw [d.equiv]
      exact Set.smul_mem_smul_set ha'
  overlap := by
    rintro _ _ _ _ _ ⟨_, _, _, hg, _⟩ ⟨_, _, _, hh, _⟩
    exact R.overlap hg hh

/-- The subgroup preserving the component of the given vertex. -/
def group (d : R.Placement S) (i : X) : Subgroup G := Turns.component d.equivariant i

theorem mem_group (h : g • i = i) : g ∈ d.group i :=
  ⟨0, Or.inl h.symm⟩

theorem of_mem_group (h : g ∈ d.group i) : ∃ n, d.turns.Reach i (g • i) n := h

theorem rot_mem (hg : R.rot A g) (ha : (A ∩ S i).Nonempty) : g ∈ d.group i := by
  by_cases he : g • i = i
  · exact d.mem_group he
  · exact ⟨1, (Turns.Gallery.one (F := d.turns) ⟨Ne.symm he, ha, g, hg, rfl⟩).reach⟩

private theorem fixes_axis (h : d.turns.step i A (g • i)) (ha : g • A = A) (hb : T.Bounded g) :
    g = 1 := by
  obtain ⟨ne, ⟨a, ha', ha''⟩, t, ht, he⟩ := h
  have hfix : (t⁻¹ * g) • i = i := by rw [mul_smul, ← he, inv_smul_smul]
  have hA : (t⁻¹ * g) • A = A := by
    rw [mul_smul, ha]
    exact ((smul_eq_iff_eq_inv_smul t).mp (R.stable ht)).symm
  have hS : (t⁻¹ * g) • S i = S i := by rw [← d.equiv, hfix]
  have ht' := d.thin ht (i := i) (by rw [he]; exact ne.symm)
  have hu : T.Bounded (t⁻¹ * g) := by
    refine ⟨a, 2 * δ + 3, fun n => ?_⟩
    have hs : (t⁻¹ * g) ^ n • a ∈ A ∩ S i := by
      induction n with
      | zero => simpa using (show a ∈ A ∩ S i from ⟨ha', ha''⟩)
      | succ n ih =>
        rw [pow_succ', mul_smul]
        have := Set.smul_mem_smul_set (a := t⁻¹ * g) ih
        rwa [Set.smul_set_inter, hA, hS] at this
    exact ht' ha' ha'' hs.1 hs.2
  have he' := inv_mul_eq_one.mp (d.free hfix hu)
  exact (R.unbounded ht (he'.symm ▸ hb)).elim

/-- For a placement, an element preserving a vertex component and having a bounded
forward orbit in the tree is the identity. -/
theorem trivial_of_bounded (h : g ∈ d.group i) (hb : T.Bounded g) : g = 1 := by
  have hlen : ∀ j : X, ∃ b : ℕ, ∀ (m : ℕ) ⦃A B n⦄,
      d.turns.Gallery j A (g ^ (m + 1) • j) B n → n ≤ b := by
    intro j
    obtain ⟨x, hx⟩ := d.nonempty j
    obtain ⟨b, hb'⟩ := hb.orbit R.iso x
    refine ⟨b, fun m _ _ _ p => Nat.le_trans (d.marking.length_le p hx ?_) (hb' (m + 1))⟩
    rw [d.equiv]
    exact Set.smul_mem_smul_set hx
  rcases Turns.fixed_or_step d.equivariant h hlen with ⟨_, he⟩ | ⟨_, _, hs, he⟩
  · exact d.free he hb
  · exact d.fixes_axis hs he hb

/-- The union of the sets indexed by the component of `i`. -/
def covered (d : R.Placement S) (i : X) : Set V :=
  {x | ∃ j n, d.turns.Reach i j n ∧ x ∈ S j}

theorem subset_covered (i : X) : S i ⊆ d.covered i := fun _ hx => ⟨i, 0, Or.inl rfl, hx⟩

theorem smul_covered (h : g ∈ d.group i) : g • d.covered i ⊆ d.covered i := by
  obtain ⟨m, p⟩ := d.of_mem_group h
  rintro _ ⟨x, ⟨j, n, q, hx⟩, rfl⟩
  exact ⟨g • j, m + n, p.trans (q.smul d.equivariant g), by
    rw [d.equiv]
    exact Set.smul_mem_smul_set hx⟩

private theorem miss (hr : R.rot Y g) (hg : g ∉ d.group i) {n : ℕ} (p : d.turns.Reach i j n) :
    Disjoint (S j) Y := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  obtain ⟨m, q⟩ := d.of_mem_group (d.rot_mem hr (i := j) ⟨x, hy, hx⟩)
  exact hg ⟨_, (p.trans q).trans (p.symm.smul d.equivariant g)⟩

/-- In a placement at scale `δ`, if a rotation fails to preserve a vertex component,
its axis meets the convex hull of the sets in that component in diameter at most
`2 * δ + 1`. -/
theorem thin_hull (hr : R.rot Y g) (hg : g ∉ d.group i) :
    T.Thin (2 * δ + 1) Y (T.hull (d.covered i)) := by
  apply T.thin_hull
  rintro x ⟨j, n, p, hx⟩ y ⟨k, m, q, hy⟩
  apply d.marking.clear (p.symm.trans q) _ hx hy
  refine ⟨R.convex hr, fun _ _ t => d.miss hr hg (p.trans t), ?_⟩
  rintro u _ A _ t ⟨_, ⟨a, ha, ha'⟩, _, hs, _⟩
  apply R.overlap hs hr
  rintro rfl
  exact Set.disjoint_left.mp (d.miss hr hg (p.trans t)) ha' ha

end Placement
end Rotations
end MathlibExt.GroupTheory.AmalgamSQ
