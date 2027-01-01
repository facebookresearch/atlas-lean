/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.Tactic.Linarith

/-!
# Actions on trees with finite edge stabilizers
-/

@[expose] public section

universe v

open SimpleGraph MulAction

namespace MathlibExt.GroupTheory.TreeAction

/-- For an action of a group `G` on the vertices of a simple graph `A`, the set of intersections
of the stabilizers of adjacent vertices. These are the pointwise edge stabilizers. -/
def edgeStabilizers (G : Type*) [Group G] {X : Type*} [MulAction G X] (A : SimpleGraph X) :
    Set (Subgroup G) :=
  {E | ∃ x y, A.Adj x y ∧ E = stabilizer G x ⊓ stabilizer G y}

/-- The simple graph `A` is a countable tree, the action of `G` preserves adjacency, no element
exchanges the endpoints of an edge, and every pointwise edge stabilizer is finite. -/
def IsFiniteEdgeSplitting (G : Type*) [Group G] (X : Type*) [MulAction G X] (A : SimpleGraph X) :
    Prop :=
  Countable X ∧ A.IsTree ∧ (∀ g : G, ∀ x y, A.Adj x y → A.Adj (g • x) (g • y)) ∧
    (∀ g : G, ∀ x y, A.Adj x y → g • x = y → g • y ≠ x) ∧
    ∀ E ∈ edgeStabilizers G A, Finite E

/-- Every action of `G` on a countable tree without inversions and with finite pointwise edge
stabilizers fixes a vertex. The vertex type ranges over the same universe as `G`. -/
def IsTerminal (G : Type v) [Group G] : Prop :=
  ∀ (X : Type v) [MulAction G X] (A : SimpleGraph X), IsFiniteEdgeSplitting G X A →
    ∃ x : X, ∀ g : G, g • x = x

/-- The orders of all finite subgroups of `G` have a common natural number upper bound. -/
def HasBoundedFiniteSubgroups (G : Type*) [Group G] : Prop :=
  ∃ n : ℕ, ∀ A : Subgroup G, Finite A → Nat.card A ≤ n

variable {G X : Type*} [Group G] [MulAction G X] {T : SimpleGraph X}

private theorem nearer_neighbor (h : T.IsTree) {o x y : X} (hxy : T.Adj x y)
    (hne : T.dist o x < T.dist o y) {q : T.Walk o y} (hq : q.IsPath) : x = q.penultimate := by
  obtain ⟨p, hp, he⟩ := h.connected.exists_path_of_dist o x
  apply h.isAcyclic.eq_penultimate_of_adj_end hq hxy.symm
  by_contra hn
  have hy := h.isAcyclic.mem_support_of_ne_mem_support_of_adj_of_isPath hp hq hxy hn
  rw [h.isAcyclic.path_concat hq hp hxy.symm hy, Walk.length_concat] at he
  have := SimpleGraph.dist_le q
  omega

private theorem strict_square (h : T.IsTree) (o : X) {x y z : X} (hxy : T.Adj x y)
    (hyz : T.Adj y z) (hne : x ≠ z) :
    2 * T.dist o y ^ 2 < T.dist o x ^ 2 + T.dist o z ^ 2 := by
  have hn : ¬ (T.dist o x < T.dist o y ∧ T.dist o z < T.dist o y) := by
    obtain ⟨q, hq⟩ := (h.existsUnique_path o y).exists
    exact fun ⟨hx, hz⟩ => hne ((nearer_neighbor h hxy hx hq).trans
      (nearer_neighbor h hyz.symm hz hq).symm)
  rcases h.dist_eq_dist_add_one_of_adj o hxy with hx | hx <;>
    rcases h.dist_eq_dist_add_one_of_adj o hyz with hz | hz
  · rw [hx, hz]; nlinarith
  · rw [hx, hz]; nlinarith
  · omega
  · rw [hz, hx]; nlinarith

private theorem rises_along_path {f : X → ℕ}
    (h : ∀ a b c, T.Adj a b → T.Adj b c → a ≠ c → 2 * f b < f a + f c)
    {x y z : X} (w : T.Walk y z) (hw : w.IsPath) (hxy : T.Adj x y) (hn : x ∉ w.support)
    (hle : f x ≤ f y) : y = z ∨ f y < f z := by
  induction w generalizing x with
  | nil => exact Or.inl rfl
  | @cons y u z hyu w ih =>
    rw [Walk.support_cons, List.mem_cons, not_or] at hn
    have hh := h x y u hxy hyu (fun he => hn.2 (he.symm ▸ w.start_mem_support))
    have hlt : f y < f u := by omega
    rw [Walk.isPath_def, Walk.support_cons, List.nodup_cons] at hw
    rcases ih (by rw [Walk.isPath_def]; exact hw.2) hyu hw.1 hlt.le with rfl | hu
    · exact Or.inr hlt
    · exact Or.inr (hlt.trans hu)

private theorem adjacent_minima (hT : T.IsTree) {f : X → ℕ}
    (h : ∀ a b c, T.Adj a b → T.Adj b c → a ≠ c → 2 * f b < f a + f c)
    {x y : X} (hx : ∀ z, f x ≤ f z) (hy : f y = f x) (hne : y ≠ x) : T.Adj x y := by
  obtain ⟨w, hw⟩ := (hT.existsUnique_path x y).exists
  cases w with
  | nil => exact (hne rfl).elim
  | cons he w =>
    rw [Walk.isPath_def, Walk.support_cons, List.nodup_cons] at hw
    rcases rises_along_path h w (by rw [Walk.isPath_def]; exact hw.2) he hw.1 (hx _) with rfl | hlt
    · exact he
    · exact (not_lt_of_ge (hy.le.trans (hx _)) hlt).elim

/-- Let a finite group act on the vertices of a tree, preserving adjacency. If no group
element exchanges the endpoints of an edge, there is a vertex fixed by every group element.

Source: J.-P. Serre, *Trees*, Chapter I, §6, formalized here. -/
theorem fixed_vertex [Finite G] (hT : T.IsTree)
    (ha : ∀ g : G, ∀ x y, T.Adj x y → T.Adj (g • x) (g • y))
    (hni : ∀ g : G, ∀ x y, T.Adj x y → g • x = y → g • y ≠ x) :
    ∃ x : X, ∀ g : G, g • x = x := by
  classical
  let _ := Fintype.ofFinite G
  obtain ⟨o⟩ := hT.connected.nonempty
  let f (x : X) := ∑ g : G, T.dist o (g • x) ^ 2
  have h (a b c : X) (hab : T.Adj a b) (hbc : T.Adj b c) (hne : a ≠ c) :
      2 * f b < f a + f c := by
    unfold f
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun g _ =>
      strict_square hT o (ha g _ _ hab) (ha g _ _ hbc) ((MulAction.injective g).ne hne)
  have hf (g : G) (x : X) : f (g • x) = f x := by
    unfold f
    simp only [← mul_smul]
    exact Equiv.sum_comp (Equiv.mulRight g) (fun a : G => T.dist o (a • x) ^ 2)
  have hn : ∃ n : ℕ, ∃ x, f x = n := ⟨_, o, rfl⟩
  obtain ⟨x, hx⟩ := Nat.find_spec hn
  have hmin (z : X) : f x ≤ f z := hx.le.trans (Nat.find_min' hn ⟨z, rfl⟩)
  refine ⟨x, fun g => ?_⟩
  by_contra hne
  have he := adjacent_minima hT h hmin (hf g x) hne
  have ht := h x (g • x) (g • g • x) he (ha g _ _ he) (hni g _ _ he rfl).symm
  rw [hf, hf, hf] at ht
  omega

end MathlibExt.GroupTheory.TreeAction
