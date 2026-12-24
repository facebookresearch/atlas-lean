/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all Domains.Biology.Phylogenetics.RestrictedSets
import Mathlib.Tactic.FinCases

/-!
# Tests for restricted sets of rooted acyclic networks
-/

namespace DomainsTest.Biology.Phylogenetics.RestrictedSets

open Relation
open Domains.Biology.Phylogenetics.RestrictedSets

/-! A network on seven vertices with root `0`: the hybrid vertex `3` has the two parents `1` and
`2`, and `4`, `5`, `6` are leaves. -/

private def arcs : List (Fin 7 × Fin 7) := [(0, 1), (0, 2), (1, 3), (2, 3), (3, 4), (1, 5), (2, 6)]

private def net : Digraph (Fin 7) where
  Adj a b := (a, b) ∈ arcs

private theorem net_adj {a b : Fin 7} : net.Adj a b ↔ (a, b) ∈ arcs := Iff.rfl

private theorem net_lt : ∀ a b : Fin 7, (a, b) ∈ arcs → a < b := by decide

private theorem net_acyclic : net.IsAcyclic := by
  have : ∀ {a b : Fin 7}, TransGen net.Adj a b → a < b := by
    intro a b h
    induction h with
    | single h => exact net_lt _ _ h
    | tail _ h ih => exact ih.trans (net_lt _ _ h)
  exact fun v h => lt_irrefl v (this h)

private theorem net_root : ∀ v, ReflTransGen net.Adj 0 v := by
  have h1 : ReflTransGen net.Adj 0 1 := .single (net_adj.2 (by decide))
  have h2 : ReflTransGen net.Adj 0 2 := .single (net_adj.2 (by decide))
  have h3 : ReflTransGen net.Adj 0 3 := h1.tail (net_adj.2 (by decide))
  intro v
  fin_cases v
  · exact .refl
  · exact h1
  · exact h2
  · exact h3
  · exact h3.tail (net_adj.2 (by decide))
  · exact h1.tail (net_adj.2 (by decide))
  · exact h2.tail (net_adj.2 (by decide))

-- From `1` only `1`, `3`, `4` and `5` are reached.
private theorem reach_one {x : Fin 7} (h : ReflTransGen net.Adj 1 x) :
    x = 1 ∨ x = 3 ∨ x = 4 ∨ x = 5 := by
  have step : ∀ b c : Fin 7, (b = 1 ∨ b = 3 ∨ b = 4 ∨ b = 5) → (b, c) ∈ arcs →
      (c = 1 ∨ c = 3 ∨ c = 4 ∨ c = 5) := by decide
  induction h with
  | refl => exact Or.inl rfl
  | tail _ h ih => exact step _ _ ih h

private theorem not_reach_one_two : ¬ ReflTransGen net.Adj 1 2 := fun h => by
  rcases reach_one h with h | h | h | h <;> exact absurd h (by decide)

private theorem not_reach_one_six : ¬ ReflTransGen net.Adj 1 6 := fun h => by
  rcases reach_one h with h | h | h | h <;> exact absurd h (by decide)

-- Arcs go up, so `2 ≰ 0`.
private theorem not_reach_two_zero : ¬ ReflTransGen net.Adj 2 0 := by
  have : ∀ x, ReflTransGen net.Adj 2 x → 2 ≤ x := by
    intro x h
    induction h with
    | refl => exact le_rfl
    | tail _ h ih => exact ih.trans (net_lt _ _ h).le
  exact fun h => absurd (this 0 h) (by decide)

/-! The singleton of the hybrid vertex `3` is not restricted. -/

example : ¬ IsRestricted net 0 {3} := by
  -- Arcs enter `{3}` from both `1` and `2`.
  rintro ⟨-, h⟩
  obtain ⟨w, -, -, hw⟩ := h (by simp)
  have h₁ := hw 1 3 (net_adj.2 (by decide)) (by simp) rfl
  have h₂ := hw 2 3 (net_adj.2 (by decide)) (by simp) rfl
  exact absurd (h₁.trans h₂.symm) (by decide)

/-! `{1, 2, 3}` is restricted with anchor `0`, and closed. -/

private theorem entries : ∀ u b : Fin 7, (u, b) ∈ arcs → ¬ (u = 1 ∨ u = 2 ∨ u = 3) →
    (b = 1 ∨ b = 2 ∨ b = 3) → u = 0 := by decide

private theorem isAnchor_net : IsAnchor net ({1, 2, 3} : Set (Fin 7)) 0 :=
  ⟨by simp, ⟨1, by simp, net_adj.2 (by decide)⟩, fun u b h hu hb =>
    entries u b h (by simpa using hu) (by simpa using hb)⟩

private theorem isRestricted_net : IsRestricted net 0 ({1, 2, 3} : Set (Fin 7)) :=
  ⟨fun h => absurd h (by simp), fun _ => ⟨0, isAnchor_net⟩⟩

example : IsClosed net ({1, 2, 3} : Set (Fin 7)) :=
  (restrictedSets_smallestRestricted net_acyclic net_root).2.1 _ isRestricted_net

/-! The procedure from `3` reaches `{1, 2, 3}`; no vertex may be adjoined to `{1, 2, 3}`, and
`R(3) = {1, 2, 3}`; `1` may be adjoined to `{3, 6}`. -/

private theorem run_three : IsRun net 3 ({1, 2, 3} : Set (Fin 7)) := by
  -- Adjoin `1` and then `2`, both by rule (b): `1` with the arc `(2, 3)`, as `1 ≰ 2`; then `2`
  -- with the arc `(0, 1)`, as `2 ≰ 0`.
  have h₁ : CanAdjoin net ({3} : Set (Fin 7)) 1 :=
    ⟨by simp, ⟨3, rfl, net_adj.2 (by decide)⟩,
      Or.inr ⟨2, 3, by simp, by decide, rfl, net_adj.2 (by decide), not_reach_one_two⟩⟩
  have h₂ : CanAdjoin net ({1, 3} : Set (Fin 7)) 2 :=
    ⟨by simp, ⟨3, by simp, net_adj.2 (by decide)⟩,
      Or.inr ⟨0, 1, by simp, by decide, by simp, net_adj.2 (by decide), not_reach_two_zero⟩⟩
  have : ({1, 2, 3} : Set (Fin 7)) = insert 2 (insert 1 {3}) := by
    ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  rw [this]
  exact (IsRun.start.adjoin h₁).adjoin h₂

example : ∀ u, ¬ CanAdjoin net ({1, 2, 3} : Set (Fin 7)) u := by
  rintro u ⟨hu, ⟨w, hw, huw⟩, hcase⟩
  -- Every arc entering `{1, 2, 3}` starts at the root `0`, which reaches every vertex.
  obtain rfl : u = 0 := entries u w huw (by simpa using hu) (by simpa using hw)
  rcases hcase with ⟨w', -, hnot⟩ | ⟨u', v', hu', hne, hv', hu'v', -⟩
  · exact hnot (net_root w')
  · exact hne (entries u' v' hu'v' (by simpa using hu') (by simpa using hv'))

example : CanAdjoin net ({3, 6} : Set (Fin 7)) 1 :=
  -- By rule (a), as `1 ≰ 6`.
  ⟨by simp, ⟨3, by simp, net_adj.2 (by decide)⟩, Or.inl ⟨6, by simp, not_reach_one_six⟩⟩

example : smallestRestricted net 0 3 = {1, 2, 3} := by
  obtain ⟨-, -, -, -, -, -, h, -⟩ := restrictedSets_smallestRestricted net_acyclic net_root
  obtain ⟨-, -, hsub, -, -, hmin, -⟩ := h 3
  exact (hmin _ isRestricted_net (by simp)).antisymm (hsub _ run_three)

-- The leaf `4` has the single parent `3`, so `R(4) = {4}`.
example : smallestRestricted net 0 4 = {4} := by
  obtain ⟨-, -, -, -, -, -, h, -⟩ := restrictedSets_smallestRestricted net_acyclic net_root
  refine (h 4).2.2.2.2.2.2.2.2.2 ⟨3, net_adj.2 (by decide), fun u hu => ?_⟩
  have : ∀ u : Fin 7, (u, 4) ∈ arcs → u = 3 := by decide
  exact this u hu

/-! A cherry: the leaves `1` and `2` hang from the root `0`. `{1, 2}` is restricted with anchor
`0` but not connected, and every vertex of this rooted tree is a restricted set by itself. -/

private def cherryArcs : List (Fin 3 × Fin 3) := [(0, 1), (0, 2)]

private def cherry : Digraph (Fin 3) where
  Adj a b := (a, b) ∈ cherryArcs

-- Each arc of the cherry leaves the root `0`.
private theorem cherry_src : ∀ a b : Fin 3, (a, b) ∈ cherryArcs → a = 0 ∧ b ≠ 0 := by decide

private theorem cherry_tree : cherry.IsRootedTree 0 := by
  have hacyc : cherry.IsAcyclic := by
    intro v h
    obtain ⟨w, hvw, hw⟩ := TransGen.head'_iff.1 h
    have h₁ := cherry_src _ _ hvw
    rcases hw.cases_tail with rfl | ⟨c, -, hcw⟩
    · exact h₁.2 h₁.1
    · exact (cherry_src _ _ hcw).2 h₁.1
  have hpar : ∀ v : Fin 3, v ≠ 0 → ∃! u, cherry.Adj u v := by
    intro v hv
    have hv' : (0, v) ∈ cherryArcs := by fin_cases v <;> first | exact absurd rfl hv | decide
    exact ⟨0, hv', fun u hu => (cherry_src u v hu).1⟩
  refine ⟨hacyc, fun u h => (cherry_src _ _ h).2 rfl, hpar, fun v => ?_⟩
  by_cases hv : v = 0
  · rw [hv]
  · obtain ⟨u, hu, -⟩ := hpar v hv
    have hu0 : u = 0 := (cherry_src u v hu).1
    rw [hu0] at hu
    exact .single hu

example : IsRestricted cherry 0 ({1, 2} : Set (Fin 3)) :=
  ⟨fun h => absurd h (by simp), fun _ => ⟨0, by simp,
    ⟨1, by simp, (by decide : ((0 : Fin 3), (1 : Fin 3)) ∈ cherryArcs)⟩,
    fun u b h _ _ => (cherry_src u b h).1⟩⟩

example : ¬ (cherry.toSimpleGraphInclusive.induce ({1, 2} : Set (Fin 3))).Preconnected := by
  intro h
  have hr := h ⟨1, by simp⟩ ⟨2, by simp⟩
  rw [SimpleGraph.reachable_iff_reflTransGen] at hr
  -- Inside `{1, 2}` no edge joins two vertices: both arcs start at the root.
  have hno : ∀ x y : ({1, 2} : Set (Fin 3)),
      ¬ (cherry.toSimpleGraphInclusive.induce ({1, 2} : Set (Fin 3))).Adj x y := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
    rw [SimpleGraph.induce_adj, Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj] at hxy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hxy.2 with h | h <;> rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
      exact absurd (cherry_src _ _ h).1 (by simp)
  rcases hr.cases_tail with h | ⟨c, -, hc⟩
  · exact absurd (congrArg Subtype.val h) (by decide)
  · exact hno _ _ hc

example (v : Fin 3) : IsRestricted cherry 0 {v} :=
  (restrictedSets_smallestRestricted cherry_tree.1 cherry_tree.2.2.2).2.2.2.2.2.2.2 cherry_tree v

end DomainsTest.Biology.Phylogenetics.RestrictedSets
