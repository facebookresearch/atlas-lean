/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.PeriodicAbelianVariety.Visibility
import Mathlib.Tactic.Linarith

/-! # Preferred vertical excursions for a pair of projected endpoints -/

namespace MathlibExt.GroupTheory.PeriodicAbelianVariety.Internal.Mesh

open Metric Node

variable {X I : Type} [MetricSpace X] {M : Mesh X I} {a b c p q : M.Node} {i : I} {n : ℕ}

/-- The starting level of a projected endpoint. -/
@[expose] public noncomputable def start (i : I) (a : M.Node) : ℕ := by
  classical
  exact if tag a = some i then height a else 0

/-- The column over the projected shadow. -/
@[expose] public noncomputable def arm (i : I) (a : M.Node) (n : ℕ) : M.Node :=
  post i (M.gate i (shadow a)) (M.foot i (shadow a)).1 n

/-- Projecting an endpoint already in the cone returns that endpoint. -/
public theorem own_arm (ha : tag a = some i) : arm i a (start i a) = a := by
  obtain ⟨h, he⟩ := of_tag ha
  unfold arm start
  simp only [ite_eq_left ha, gate_tag ha]
  exact he

/-- Off the given cone the starting level is zero. -/
public theorem start_zero (ha : tag a ≠ some i) : start i a = 0 := by simp [start, ha]

/-- The starting height is at most the peak level. -/
public theorem start_le (i : I) (a : M.Node) : start i a ≤ M.depth + 1 := by
  unfold start
  split
  · exact height_le _
  exact Nat.zero_le _

/-- A level between both starting heights and the peak, either the peak itself or one where
the gap is at most `2 ^ n`. -/
@[expose] public def Joins (i : I) (a b : M.Node) (n : ℕ) : Prop :=
  start i a ≤ n ∧ start i b ≤ n ∧ n ≤ M.depth + 1 ∧
    (n = M.depth + 1 ∨ M.gap i (shadow a) (shadow b) ≤ 2 ^ n)

/-- A joining level exists for every pair of columns. -/
public theorem can_join (i : I) (a b : M.Node) : ∃ n, Joins i a b n :=
  ⟨M.depth + 1, start_le _ _, start_le _ _, le_rfl, Or.inl rfl⟩

/-- The first level at which one can switch columns. -/
@[expose] public noncomputable def roof (i : I) (a b : M.Node) : ℕ := by
  classical
  exact Nat.find (can_join i a b)

/-- The roof level is a joining level. -/
public theorem joins (i : I) (a b : M.Node) : Joins i a b (roof i a b) := by
  classical
  exact Nat.find_spec (can_join i a b)

/-- A candidate level bounds the roof. -/
public theorem Joins.bound (h : Joins i a b n) : roof i a b ≤ n := by
  classical
  exact Nat.find_min' (can_join i a b) h

/-- The roof is at least as high as the first projected end. -/
public theorem floor_le (i : I) (a b : M.Node) : start i a ≤ roof i a b := (joins i a b).1

/-- The roof lies no higher than the peak. -/
public theorem roof_le (i : I) (a b : M.Node) : roof i a b ≤ M.depth + 1 := (joins i a b).2.2.1

/-- The roof is independent of the order of the columns. -/
public theorem roof_comm (i : I) (a b : M.Node) : roof i a b = roof i b a := by
  have flip (x y : M.Node) : roof i x y ≤ roof i y x := by
    obtain ⟨hl, hr, hd, he⟩ := joins i y x
    exact Joins.bound ⟨hr, hl, hd, by rwa [M.gap_comm i (shadow x) (shadow y)]⟩
  exact le_antisymm (flip a b) (flip b a)

/-- Projected columns are at most one step apart at the peak or a lower level `n` where the
gap is at most `2 ^ n`. -/
public theorem across (a b : M.Node) (i : I) (hn : n ≤ M.depth + 1)
    (h : n = M.depth + 1 ∨ M.gap i (shadow a) (shadow b) ≤ 2 ^ n) :
    dist (arm i a n) (arm i b n) ≤ 1 := by
  by_cases e : n = M.depth + 1
  · simp [e, arm]
  exact (Step.across (M.foot i (shadow a)).1 (M.foot i (shadow b)).1 n
    (by omega) (h.resolve_left e)).short

/-- At the roof the two arms meet or are adjacent. -/
public theorem across_roof (i : I) (a b : M.Node) :
    dist (arm i a (roof i a b)) (arm i b (roof i a b)) ≤ 1 :=
  across _ _ _ (roof_le _ _ _) (joins i a b).2.2.2

/-- Successive levels up to the peak of an arm have distance at most one. -/
public theorem arm_step (i : I) (a : M.Node) (hn : n ≤ M.depth) :
    dist (arm i a n) (arm i a (n+1)) ≤ 1 := (Step.up _ _ hn).short

/-- Either of the two arms, including the ends, of a projected path. -/
@[expose] public def PathIn (i : I) (a b p : M.Node) : Prop :=
  (∃ j, start i a ≤ j ∧ j ≤ roof i a b ∧ p = arm i a j) ∨
    ∃ j, start i b ≤ j ∧ j ≤ roof i b a ∧ p = arm i b j

/-- The same excursion traversed in the other direction. -/
public theorem PathIn.symm (h : PathIn i a b p) : PathIn i b a p := Or.symm h

/-- Visible ground vertices on the base chord, together with the active excursions. -/
@[expose] public def preferred (a b : M.Node) : Set M.Node :=
  {p | (∃ u, Chord a b u ∧ Visible a b u ∧ p = ground u) ∨ ∃ i, Active i a b ∧ PathIn i a b p}

/-- The preferred set is symmetric. -/
public theorem preferred_comm (a b : M.Node) : preferred a b = preferred b a := by
  have flip {x y : M.Node} : preferred x y ⊆ preferred y x := by
    rintro z (⟨u, hu, he, rfl⟩ | ⟨j, hj, hz⟩)
    · exact Or.inl ⟨u, hu.symm, he.symm, rfl⟩
    · exact Or.inr ⟨j, hj.symm, hz.symm⟩
  exact Set.Subset.antisymm flip flip

/-- An active projection includes its entire first arm. -/
public theorem Active.member (h : Active i a b) (hn : start i a ≤ n) (he : n ≤ roof i a b) :
    arm i a n ∈ preferred a b := Or.inr ⟨i, h, Or.inl ⟨n, hn, he, rfl⟩⟩

/-- For an active index not tagging the first endpoint, the ground vertex over its gate
belongs to the preferred set. -/
public theorem Active.first (h : Active i a b) (ha : tag a ≠ some i) :
    ground (M.gate i (shadow a)) ∈ preferred a b :=
  h.member (start_zero ha).le (Nat.zero_le _)

/-- An inactive excursion has a bounded roof. -/
public theorem inactive_roof (h : ¬ Active i a b) : roof i a b ≤ 40 := by
  by_cases hd : M.depth + 1 ≤ 40
  · exact (roof_le _ _ _).trans hd
  have h₁ : tag a ≠ some i := fun e => h (Or.inl e)
  have h₂ : tag b ≠ some i := fun e => h (Or.inr (Or.inl e))
  have h₃ : M.gap i (shadow a) (shadow b) ≤ 1000000000 :=
    le_of_not_gt fun e => h (Or.inr (Or.inr e))
  exact Joins.bound ⟨by rw [start_zero h₁]; omega, by rw [start_zero h₂]; omega, by omega,
    Or.inr (h₃.trans (by norm_num))⟩

end MathlibExt.GroupTheory.PeriodicAbelianVariety.Internal.Mesh
