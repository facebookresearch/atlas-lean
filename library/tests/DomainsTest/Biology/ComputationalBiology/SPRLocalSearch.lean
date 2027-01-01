/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.ComputationalBiology.SPRLocalSearch
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Domains.Biology.ComputationalBiology.SPRLocalSearchDeepCoalescence

/-!
# Tests for subtree prune and regraft neighborhoods

A rooted binary species tree on three leaves and its subtree prune and regraft neighbors:

* the tree `T₀ = ((3, 4), 2)` has the root `0`, the internal vertex `1` with the leaves `3` and `4`,
  and the leaf `2`;
* pruning the leaf `3` and regrafting it above the leaf `2` gives `T₁ = (4, (2, 3))`;
* regrafting it above the root gives `T₂ = (3, (2, 4))`, whose root is the vertex `1`;
* regrafting it above its parent or its sibling leaves the tree unchanged;
* the root has no SPR neighbors;
* a nontrivial cost: the gene tree `((a, c), b)` against the species tree `((a, b), c)` has one
  duplication, three losses, `Δ = 4`, and deep coalescence cost `3 - 2 = 1`, by the identity
  `dc_eq_totalLoss_sub_two_dup`; a tree against itself costs `0`.
-/

open WantedExt.Biology.ComputationalBiology.LCAReconciliationWanted
open Domains.Biology.ComputationalBiology.SPRLocalSearch

namespace SPRLocalSearchTest

/-- A rooted binary tree on `Fin 5` from a parent map, from facts that `decide` checks. -/
def mkTree (parent : Fin 5 → Option (Fin 5)) (root : Fin 5) (h0 : parent root = none)
    (h1 : ∀ v, v ≠ root → (parent v).isSome)
    (h2 : ∀ v, ∃ k, Nat.iterate (fun o => Option.bind o parent) k (some v) = some root)
    (h3 : ∀ u, (Finset.univ.filter fun c => parent c = some u).card = 0 ∨
      (Finset.univ.filter fun c => parent c = some u).card = 2) : RootedBinTree (Fin 5) where
  parent := parent
  root := root
  parent_root := h0
  parent_isSome := h1
  reach_root := h2
  binary := by
    classical
    convert h3

def T₀ : RootedBinTree (Fin 5) :=
  mkTree ![none, some 0, some 0, some 1, some 1] 0 rfl (by decide)
    (by
      intro v
      fin_cases v
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨2, rfl⟩)
    (by decide)

/-- `T₁ = (4, (2, 3))`, with the root `0`. -/
def T₁ : RootedBinTree (Fin 5) :=
  mkTree ![none, some 0, some 1, some 1, some 0] 0 rfl (by decide)
    (by
      intro v
      fin_cases v
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨1, rfl⟩)
    (by decide)

/-- `T₂ = (3, (2, 4))`, with the root `1`. -/
def T₂ : RootedBinTree (Fin 5) :=
  mkTree ![some 1, none, some 0, some 1, some 0] 1 rfl (by decide)
    (by
      intro v
      fin_cases v
      · exact ⟨1, rfl⟩
      · exact ⟨0, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩)
    (by decide)

theorem ancestor_two (k : ℕ) : T₀.ancestor (k + 2) 2 = none := by
  induction k with
  | zero => rfl
  | succ k ih => rw [show k + 1 + 2 = (k + 2) + 1 from rfl, ancestor_succ, ih]; rfl

theorem ancestor_zero_succ (k : ℕ) : T₀.ancestor (k + 1) 0 = none := by
  induction k with
  | zero => rfl
  | succ k ih => rw [ancestor_succ, ih]; rfl

theorem not_le_two_three : ¬ T₀.Le 2 3 := by
  rintro ⟨k, hk⟩
  match k, hk with
  | 0, hk => exact absurd (Option.some.inj hk) (by decide)
  | 1, hk => exact absurd (Option.some.inj hk) (by decide)
  | k + 2, hk => rw [ancestor_two] at hk; exact absurd hk (by simp)

theorem not_le_zero_three : ¬ T₀.Le 0 3 := by
  rintro ⟨k, hk⟩
  match k, hk with
  | 0, hk => exact absurd (Option.some.inj hk) (by decide)
  | k + 1, hk => rw [ancestor_zero_succ] at hk; exact absurd hk (by simp)

/-- Regrafting the leaf `3` above the leaf `2` gives `T₁`. -/
theorem T₁_mem : T₁ ∈ SPRNeighborhood T₀ 3 := by
  refine ⟨by decide, 2, not_le_two_three, ?_⟩
  funext w
  fin_cases w <;> simp [sprParent, T₀, T₁, mkTree]

/-- Regrafting the leaf `3` above the root gives `T₂`, whose root is the vertex `1`. -/
theorem T₂_mem : T₂ ∈ SPRNeighborhood T₀ 3 := by
  refine ⟨by decide, 0, not_le_zero_three, ?_⟩
  funext w
  fin_cases w <;> simp [sprParent, T₀, T₂, mkTree]

theorem ancestor_one (k : ℕ) : T₀.ancestor (k + 2) 1 = none := by
  induction k with
  | zero => rfl
  | succ k ih => rw [show k + 1 + 2 = (k + 2) + 1 from rfl, ancestor_succ, ih]; rfl

theorem not_le_one_three : ¬ T₀.Le 1 3 := by
  rintro ⟨k, hk⟩
  match k, hk with
  | 0, hk => exact absurd (Option.some.inj hk) (by decide)
  | 1, hk => exact absurd (Option.some.inj hk) (by decide)
  | k + 2, hk => rw [ancestor_one] at hk; exact absurd hk (by simp)

/-- Regrafting the leaf `3` above its parent `1` leaves the tree unchanged. -/
theorem sprParent_parent : sprParent T₀ 3 1 = T₀.parent := by
  simp [sprParent, T₀, mkTree]

/-- Regrafting the leaf `3` above its sibling `4` leaves the tree unchanged. -/
theorem sprParent_sibling : sprParent T₀ 3 4 = T₀.parent := by
  simp [sprParent, T₀, mkTree]

theorem T₀_mem : T₀ ∈ SPRNeighborhood T₀ 3 :=
  ⟨by decide, 1, not_le_one_three, (sprParent_parent).symm⟩

theorem T₀_mem_trees : T₀ ∈ SPRTrees T₀ := ⟨3, T₀_mem⟩

/-- The root has no incoming edge and is excluded from pruning, so its neighborhood is empty. -/
theorem root_neighborhood : SPRNeighborhood T₀ 0 = ∅ := by
  refine Set.eq_empty_of_forall_notMem ?_
  rintro T' ⟨h, _⟩
  exact absurd h (by decide)

/-- A tree reconciled with itself costs nothing. -/
example : dlCost T₀ T₀ id id = 0 := dlCost_self T₀

/-! ### A nontrivial cost

The gene tree `G = ((a, c), b)` against the species tree `S = ((a, b), c)`, both of the shape of
`T₀`: the species vertices `3`, `4`, `2` are the leaves `a`, `b`, `c`. The gene leaves `3`, `4`,
`2` carry the labels `a`, `c`, `b`, that is, the species `3`, `2`, `4`. The LCA mapping sends the
two internal gene vertices to the root `0`. Then `Dup = {0}` (the root of `G` maps to the root, as
its child `1` does), `Loss = 2 + 1 = 3` (the loss counts at the vertices `0` and `1`), `Δ = 4`, and
the deep coalescence cost is `3 - 2 · 1 = 1`. -/

/-- The labelling of the gene leaves, and the LCA mapping, which agree on the vertices used. -/
def labG : Fin 5 → Fin 5 := ![0, 0, 4, 3, 2]

theorem ancestor_three (k : ℕ) (x : Fin 5) : T₀.ancestor (k + 3) x = none := by
  induction k with
  | zero => fin_cases x <;> rfl
  | succ k ih => rw [show k + 1 + 3 = (k + 3) + 1 from rfl, ancestor_succ, ih]; rfl

theorem le_iff (x y : Fin 5) : T₀.Le x y ↔ ∃ k : Fin 3, T₀.ancestor k x = some y := by
  constructor
  · rintro ⟨k, hk⟩
    by_cases h3 : k < 3
    · exact ⟨⟨k, h3⟩, hk⟩
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 3 := ⟨k - 3, by omega⟩
      rw [ancestor_three] at hk
      exact absurd hk (by simp)
  · rintro ⟨k, hk⟩
    exact ⟨k, hk⟩

theorem children_zero : T₀.children 0 = {1, 2} := by
  ext c
  simp only [RootedBinTree.children, Finset.mem_filter, Finset.mem_univ, true_and]
  fin_cases c <;> simp [T₀, mkTree]

theorem children_one : T₀.children 1 = {3, 4} := by
  ext c
  simp only [RootedBinTree.children, Finset.mem_filter, Finset.mem_univ, true_and]
  fin_cases c <;> simp [T₀, mkTree]

theorem children_leaf (u : Fin 5) (h : u = 2 ∨ u = 3 ∨ u = 4) : T₀.children u = ∅ := by
  ext c
  simp only [RootedBinTree.children, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.notMem_empty, iff_false]
  rcases h with rfl | rfl | rfl <;> fin_cases c <;> simp [T₀, mkTree]

theorem isLeaf_T₀ (u : Fin 5) : T₀.IsLeaf u ↔ u = 2 ∨ u = 3 ∨ u = 4 := by
  constructor
  · intro h
    rw [RootedBinTree.IsLeaf] at h
    by_contra hne
    have hu : u = 0 ∨ u = 1 := by fin_cases u <;> simp_all
    rcases hu with rfl | rfl
    · rw [children_zero] at h
      exact absurd h (by simp)
    · rw [children_one] at h
      exact absurd h (by simp)
  · intro h
    exact children_leaf u h

theorem depth_T₀_zero : depth T₀ 0 = 0 := by
  have h := ancestor_depth T₀ 0
  rcases Nat.eq_zero_or_pos (depth T₀ 0) with h0 | hpos
  · exact h0
  · obtain ⟨k, hk⟩ : ∃ k, depth T₀ 0 = k + 1 := ⟨depth T₀ 0 - 1, by omega⟩
    rw [hk, ancestor_zero_succ] at h
    exact absurd h (by simp)

theorem depth_T₀_one : depth T₀ 1 = 1 := by
  have := depth_of_ancestor T₀ 1 0 1 rfl
  have := depth_T₀_zero
  omega

theorem depth_T₀_two : depth T₀ 2 = 1 := by
  have := depth_of_ancestor T₀ 2 0 1 rfl
  have := depth_T₀_zero
  omega

theorem depth_T₀_three : depth T₀ 3 = 2 := by
  have := depth_of_ancestor T₀ 3 1 1 rfl
  have := depth_T₀_one
  omega

theorem depth_T₀_four : depth T₀ 4 = 2 := by
  have := depth_of_ancestor T₀ 4 1 1 rfl
  have := depth_T₀_one
  omega

theorem isLCA_labG : IsLCAReconciliation T₀ T₀ labG labG := by
  refine ⟨fun _ _ => rfl, fun u hu => ?_⟩
  have hu' : u = 0 ∨ u = 1 := by
    rw [isLeaf_T₀] at hu
    fin_cases u <;> simp_all
  rcases hu' with rfl | rfl
  · rw [children_zero]
    refine ⟨?_, ?_⟩
    · intro c hc
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl <;> simp only [le_iff, labG] <;> decide
    · intro s hs
      have h1 := hs 1 (by simp)
      simp only [le_iff, labG] at h1 ⊢
      clear hs
      revert s
      decide
  · rw [children_one]
    refine ⟨?_, ?_⟩
    · intro c hc
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl <;> simp only [le_iff, labG] <;> decide
    · intro s hs
      have h3 := hs 3 (by simp)
      have h4 := hs 4 (by simp)
      simp only [le_iff, labG] at h3 h4 ⊢
      clear hs
      revert s
      decide

open Classical in
theorem internal_T₀ : (Finset.univ.filter fun g : Fin 5 => ¬ T₀.IsLeaf g) = {0, 1} := by
  ext g
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, isLeaf_T₀, Finset.mem_insert,
    Finset.mem_singleton]
  fin_cases g <;> simp

theorem hlab_labG : ∀ x, T₀.IsLeaf x → T₀.IsLeaf (labG x) := by
  intro x hx
  rw [isLeaf_T₀] at hx ⊢
  rcases hx with rfl | rfl | rfl <;> decide

theorem hinj_labG : ∀ x y, T₀.IsLeaf x → T₀.IsLeaf y → labG x = labG y → x = y := by
  intro x y hx hy h
  rw [isLeaf_T₀] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> revert h <;> decide

theorem hsurj_labG : ∀ s, T₀.IsLeaf s → ∃ x, T₀.IsLeaf x ∧ labG x = s := by
  intro s hs
  rw [isLeaf_T₀] at hs
  rcases hs with rfl | rfl | rfl
  · exact ⟨4, (isLeaf_T₀ 4).mpr (by decide), rfl⟩
  · exact ⟨3, (isLeaf_T₀ 3).mpr (by decide), rfl⟩
  · exact ⟨2, (isLeaf_T₀ 2).mpr (by decide), rfl⟩

theorem hedge_labG : ∀ u c, c ∈ T₀.children u → T₀.Le (labG c) (labG u) :=
  fun u c hc => (isLCA_labG.2 u (child_internal T₀ hc)).1 c hc

theorem dist_T₀ {x y : Fin 5} (h : ∃ k : Fin 3, T₀.ancestor k y = some x) :
    T₀.dist x y = depth T₀ y - depth T₀ x :=
  dist_eq_depth_sub T₀ ((le_iff y x).mpr h)

/-- The duplications of the example: the root of the gene tree. -/
theorem dupSet_labG : dupSet T₀ labG = {0} := by
  ext g
  simp only [dupSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
    isLeaf_T₀]
  fin_cases g
  · simp [children_zero, labG]
  · simp [children_one, labG]
  all_goals simp

theorem nodeLoss_zero : nodeLoss T₀ T₀ labG labG 0 = 2 := by
  have h := nodeLoss_eq T₀ T₀ labG labG hsurj_labG hedge_labG (g := 0)
    (by rw [isLeaf_T₀]; decide)
  rw [children_zero, Finset.sum_pair (by decide), dupSet_labG] at h
  have d1 : T₀.dist (labG 0) (labG 1) = 0 := by
    show T₀.dist 0 0 = 0
    rw [dist_T₀ (by decide)]
    omega
  have d2 : T₀.dist (labG 0) (labG 2) = 2 := by
    show T₀.dist 0 4 = 2
    rw [dist_T₀ (by decide), depth_T₀_four, depth_T₀_zero]
  simp only [d1, d2, Finset.mem_singleton, ↓reduceIte] at h
  omega

theorem nodeLoss_one : nodeLoss T₀ T₀ labG labG 1 = 1 := by
  have h := nodeLoss_eq T₀ T₀ labG labG hsurj_labG hedge_labG (g := 1)
    (by rw [isLeaf_T₀]; decide)
  rw [children_one, Finset.sum_pair (by decide), dupSet_labG] at h
  have d1 : T₀.dist (labG 1) (labG 3) = 2 := by
    show T₀.dist 0 3 = 2
    rw [dist_T₀ (by decide), depth_T₀_three, depth_T₀_zero]
  have d2 : T₀.dist (labG 1) (labG 4) = 1 := by
    show T₀.dist 0 2 = 1
    rw [dist_T₀ (by decide), depth_T₀_two, depth_T₀_zero]
  have hn : (1 : Fin 5) ∉ ({0} : Finset (Fin 5)) := by decide
  simp only [d1, d2, hn, ↓reduceIte] at h
  omega

/-- The example has `Loss = 3`. -/
theorem totalLoss_labG : totalLoss T₀ T₀ labG labG = 3 := by
  unfold totalLoss
  rw [internal_T₀, Finset.sum_pair (by decide), nodeLoss_zero, nodeLoss_one]

/-- The example has `Dup = 1`, `Loss = 3` and `Δ = 4`. -/
theorem dlCost_labG : dlCost T₀ T₀ labG labG = 4 := by
  unfold dlCost
  rw [dupSet_labG, totalLoss_labG]
  simp

/-- The deep coalescence cost of the example is `Loss - 2 Dup = 3 - 2 = 1`. -/
theorem dc_labG : dc T₀ T₀ labG = 1 := by
  have h := dc_eq_totalLoss_sub_two_dup T₀ T₀ labG hlab_labG hinj_labG hsurj_labG labG isLCA_labG
  rw [dupSet_labG, totalLoss_labG] at h
  simp at h
  omega

end SPRLocalSearchTest
