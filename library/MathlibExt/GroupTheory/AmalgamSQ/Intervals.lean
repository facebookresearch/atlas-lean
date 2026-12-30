/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.AmalgamSQ.Corridors
public import Mathlib.Algebra.Group.Pointwise.Set.Scalar
public import Mathlib.GroupTheory.GroupAction.Basic

/-!
# Thickening and taking the convex hull in a discrete tree

For two convex sets, thickening one by one step increases the bound on the diameter
of their intersection by at most two. To bound an intersection with the convex hull,
it suffices to check each chord separately.
We also record the transport of these constructions by isometries.
-/

@[expose] public section

open scoped Pointwise

namespace MathlibExt.GroupTheory.AmalgamSQ.Tree

variable {V : Type*} (T : Tree V) {S A : Set V} {x y z : V} {δ k : ℕ}

/-- The union of the intervals with both endpoints in a set. -/
def hull (S : Set V) : Set V := {x | ∃ a ∈ S, ∃ b ∈ S, T.On a x b}

/-- The closed one-neighborhood. -/
def near (S : Set V) : Set V := {x | ∃ y ∈ S, T.dist x y ≤ 1}

theorem subset_hull (S : Set V) : S ⊆ T.hull S :=
  fun x hx => ⟨x, hx, x, hx, T.on_left _ _⟩

theorem subset_near (S : Set V) : S ⊆ T.near S :=
  fun x hx => ⟨x, hx, by simp⟩

theorem convex_hull (S : Set V) : T.Convex (T.hull S) := by
  rintro x z y ⟨a, ha, b, hb, hx⟩ ⟨c, hc, d, hd, hy⟩ h
  rcases h.branch a with g | g
  · exact ⟨a, ha, b, hb, (hx.split g.symm).1⟩
  rcases g.branch c with t | t
  · exact ⟨a, ha, c, hc, t⟩
  · exact ⟨c, hc, d, hd, (hy.split t).1⟩

private theorem endpoint (hx : x ∈ T.hull S) (y : V) : ∃ a ∈ S, T.On a x y := by
  obtain ⟨a, ha, b, hb, h⟩ := hx
  rcases h.branch y with g | g
  · exact ⟨a, ha, g⟩
  · exact ⟨b, hb, g.symm⟩

/-- A uniform bound on all chords of a set controls its whole hull, since two
distinct points of the hull lie on one chord. -/
theorem thin_hull (h : ∀ x ∈ S, ∀ y ∈ S, T.Clear δ A x y) :
    T.Thin (2 * δ + 1) A (T.hull S) := by
  intro x y hx hx' hy hy'
  by_cases he : T.dist x y = 0
  · omega
  obtain ⟨a, ha, p⟩ := T.endpoint hx' y
  obtain ⟨b, hb, q⟩ := T.endpoint hy' x
  obtain ⟨g, g'⟩ := p.extend q.symm (Nat.pos_of_ne_zero he)
  exact h a ha b hb hx hy g g'

variable {T}

private theorem inside (hs : T.Convex S) (hx : x ∈ T.near S) (hy : y ∈ T.near S)
    (h : T.On x z y) (hxz : 0 < T.dist x z) (hzy : 0 < T.dist z y) : z ∈ S := by
  obtain ⟨a, ha, hxa⟩ := hx
  obtain ⟨b, hb, hyb⟩ := hy
  rcases h.branch a with g | g
  · have := g.dist_eq
    rwa [(T.zero z a).mp (by omega)]
  rcases g.branch b with t | t
  · exact hs ha hb t
  · have := t.dist_eq
    have := T.symm y b
    rwa [(T.zero b z).mp (by omega) |>.symm]

theorem Convex.near (hs : T.Convex S) : T.Convex (T.near S) := by
  intro x z y hx hy h
  by_cases e : T.dist x z = 0
  · rwa [← (T.zero x z).mp e]
  by_cases f : T.dist z y = 0
  · rwa [(T.zero z y).mp f]
  exact T.subset_near S (inside hs hx hy h (by omega) (by omega))

/-- Thickening one of two convex sets by one adds at most two to the diameter
of their intersection. -/
theorem Thin.near (h : T.Thin k A S) (ha : T.Convex A) (hs : T.Convex S) :
    T.Thin (k + 2) A (T.near S) := by
  intro x y hx hx' hy hy'
  by_contra e
  obtain ⟨u, hu, gu⟩ := T.cut x y 1 (by omega)
  obtain ⟨v, hv, gv⟩ := T.cut x y (T.dist x y - 1) (by omega)
  have := gu.dist_eq
  have := gv.dist_eq
  have := (gu.before gv (by omega)).dist_eq
  have := h (ha hx hy gu) (inside hs hx' hy' gu (by omega) (by omega))
    (ha hx hy gv) (inside hs hx' hy' gv (by omega) (by omega))
  omega

variable {G : Type*} [Group G] [MulAction G V] {g : G}

/-- The group acts by isometries. -/
def Isometric (T : Tree V) (G : Type*) [Group G] [MulAction G V] : Prop :=
  ∀ (g : G) (x y : V), T.dist (g • x) (g • y) = T.dist x y

/-- Some forward orbit of the element is bounded. -/
def Bounded (T : Tree V) (g : G) : Prop :=
  ∃ x : V, ∃ b : ℕ, ∀ n : ℕ, T.dist x (g ^ n • x) ≤ b

variable (e : T.Isometric G)

include e

theorem On.smul (h : T.On x y z) (g : G) : T.On (g • x) (g • y) (g • z) := by
  rwa [On, e, e, e]

theorem Convex.smul (h : T.Convex S) (g : G) : T.Convex (g • S) := by
  intro x y z hx hz ht
  rw [Set.mem_smul_set_iff_inv_smul_mem] at *
  exact h hx hz (ht.smul e g⁻¹)

theorem Thin.smul (h : T.Thin k A S) (g : G) : T.Thin k (g • A) (g • S) := by
  intro x y hx hx' hy hy'
  rw [Set.mem_smul_set_iff_inv_smul_mem] at hx hx' hy hy'
  simpa only [e g⁻¹] using h hx hx' hy hy'

theorem Isometric.smul_near (g : G) (h : g • S = S) : g • T.near S = T.near S := by
  have aux : ∀ a : G, a • S = S → ∀ x ∈ T.near S, a • x ∈ T.near S := by
    rintro a ha x ⟨y, hy, hd⟩
    exact ⟨_, ha ▸ Set.smul_mem_smul_set (a := a) hy, by rwa [e]⟩
  apply Set.Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact aux g h x hx
  · intro x hx
    rw [Set.mem_smul_set_iff_inv_smul_mem]
    exact aux _ ((smul_eq_iff_eq_inv_smul g).mp h).symm x hx

theorem Isometric.smul_hull (g : G) (h : g • S ⊆ S) : g • T.hull S ⊆ T.hull S := by
  rintro _ ⟨x, ⟨a, ha, b, hb, hx⟩, rfl⟩
  exact ⟨_, h (Set.smul_mem_smul_set ha), _, h (Set.smul_mem_smul_set hb), hx.smul e g⟩

theorem Bounded.orbit (h : T.Bounded g) (x : V) :
    ∃ b : ℕ, ∀ n : ℕ, T.dist x (g ^ n • x) ≤ b := by
  obtain ⟨y, b, hy⟩ := h
  refine ⟨T.dist x y + (b + T.dist y x), fun n => ?_⟩
  have := T.triangle x y (g ^ n • x)
  have := T.triangle y (g ^ n • y) (g ^ n • x)
  have := e (g ^ n) y x
  have := hy n
  omega

theorem Bounded.conj (h : T.Bounded g) (a : G) : T.Bounded (a * g * a⁻¹) := by
  obtain ⟨x, b, hx⟩ := h
  refine ⟨a • x, b, fun n => ?_⟩
  have ht : (a * g * a⁻¹) ^ n • (a • x) = a • g ^ n • x := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', mul_smul, ih, mul_smul, inv_smul_smul, mul_smul, pow_succ' g,
        mul_smul]
  rw [ht, e]
  exact hx n

end MathlibExt.GroupTheory.AmalgamSQ.Tree
