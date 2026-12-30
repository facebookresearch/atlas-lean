/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.WaldSpace
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tests for wald space

Concrete forests satisfying the three conditions, a cut of an edge of infinite length (with and
without a suppressed vertex), a contraction of an internal edge of length zero, and the resulting
identifications in wald space.
-/

namespace DomainsTest.Biology.Phylogenetics.WaldSpace

open Domains.Biology.Phylogenetics.Wald
open scoped ENNReal

/-! ### Weights -/

private theorem weight_top : weight ⊤ = 1 := by
  simp [weight]

private theorem weight_zero : weight 0 = 0 := by
  simp [weight]

private theorem weight_pos {ℓ : ℝ≥0∞} (h : 0 < ℓ) : 0 < weight ℓ := by
  unfold weight
  split_ifs with ht
  · exact one_pos
  · have hpos : 0 < ℓ.toReal := ENNReal.toReal_pos h.ne' ht
    have : Real.exp (-ℓ.toReal) < Real.exp 0 := Real.exp_lt_exp.mpr (by linarith)
    rw [Real.exp_zero] at this
    linarith

-- Weights of finite lengths: `λ = 1 - e^{-ℓ}`, so lengths add when weights combine as
-- `a + b - ab`.
example : weight 2 = weight 1 + weight 1 - weight 1 * weight 1 := by
  simp only [weight, ENNReal.one_ne_top, ENNReal.ofNat_ne_top, ite_false, ENNReal.toReal_one,
    ENNReal.toReal_ofNat]
  have : Real.exp (-2) = Real.exp (-1) * Real.exp (-1) := by
    rw [← Real.exp_add]
    norm_num
  rw [this]
  ring

/-! ### Small graphs given by their edges -/

-- The simple graph on `Fin n` with the listed edges.
private def graphOf {n : ℕ} (E : List (Fin n × Fin n)) : SimpleGraph (Fin n) where
  Adj a b := a ≠ b ∧ ((a, b) ∈ E ∨ (b, a) ∈ E)
  symm := ⟨fun _ _ h => ⟨Ne.symm h.1, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private instance instDecidableRelGraphOfAdj {n : ℕ} (E : List (Fin n × Fin n)) :
    DecidableRel (graphOf E).Adj := fun a b =>
  inferInstanceAs (Decidable (a ≠ b ∧ ((a, b) ∈ E ∨ (b, a) ∈ E)))

-- A graph on `Fin n` is a forest when every edge is a bridge; for trees we use
-- `isTree_iff_connected_and_card`.
private theorem isAcyclic_of_tree {n : ℕ} (E : List (Fin n × Fin n)) (hn : Nonempty (Fin n))
    (hc : ∀ u v, (graphOf E).Reachable u v)
    (hcard : (graphOf E).edgeFinset.card + 1 = n) : (graphOf E).IsAcyclic := by
  have : (graphOf E).IsTree := by
    rw [SimpleGraph.isTree_iff_connected_and_card]
    refine ⟨⟨hc⟩, ?_⟩
    rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card, Nat.card_eq_fintype_card,
      Fintype.card_fin, hcard]
  exact this.isAcyclic

-- Every path between distinct vertices has an edge, so a forest whose lengths are all positive
-- satisfies condition 3.
private theorem positiveEdge_of_forall {N : ℕ} (F : LabelledForest N)
    (h : ∀ e, 0 < weight (F.len e)) : PositiveEdgeBetweenLeaves F := by
  intro u v _ _ huv p _
  cases p with
  | nil => exact absurd rfl huv
  | @cons _ w _ hadj q => exact ⟨s(u, w), by simp, h _⟩

/-! ### The two-leaf tree and two isolated leaves -/

private def e2 : List (Fin 2 × Fin 2) := [(0, 1)]

private theorem e2_reachable (u v : Fin 2) : (graphOf e2).Reachable u v := by
  have h01 : (graphOf e2).Adj 0 1 := by decide
  fin_cases u <;> fin_cases v
  · exact SimpleGraph.Reachable.refl _
  · exact h01.reachable
  · exact h01.symm.reachable
  · exact SimpleGraph.Reachable.refl _

-- The leaves `1` and `2` joined by one edge of length `ℓ`.
private abbrev twoLeafEdge (ℓ : ℝ≥0∞) : LabelledForest 2 where
  V := Fin 2
  G := graphOf e2
  isAcyclic := isAcyclic_of_tree e2 ⟨0⟩ e2_reachable (by decide)
  len _ := ℓ
  label := id
  label_injective := fun _ _ h => h
  two_le := by norm_num

private theorem twoLeafEdge_valid {ℓ : ℝ≥0∞} (hℓ : 0 < ℓ) :
    IsWaldForest (twoLeafEdge ℓ) := by
  refine ⟨fun v => ?_, fun v hv => absurd ⟨v, rfl⟩ hv,
    positiveEdge_of_forall _ fun _ => weight_pos hℓ⟩
  have : (twoLeafEdge ℓ).G.degree v ≤ 1 := by
    change (graphOf e2).degree v ≤ 1
    fin_cases v <;> decide
  exact ⟨fun _ => this, fun _ => ⟨v, rfl⟩⟩

-- Two isolated leaves `1` and `2`.
private abbrev twoIsolated : LabelledForest 2 where
  V := Fin 2
  G := ⊥
  isAcyclic := SimpleGraph.isAcyclic_bot
  len _ := 0
  label := id
  label_injective := fun _ _ h => h
  two_le := by norm_num

private theorem twoIsolated_valid : IsWaldForest twoIsolated := by
  refine ⟨fun v => ⟨fun _ => ?_, fun _ => ⟨v, rfl⟩⟩, fun v hv => absurd ⟨v, rfl⟩ hv, ?_⟩
  · simp [IsLeaf]
  · intro u v _ _ huv p _
    cases p with
    | nil => exact absurd rfl huv
    | cons hadj q => exact hadj.elim

-- Cutting the pendant edge of infinite length of the two-leaf tree leaves two isolated leaves,
-- with nothing to suppress.
private theorem cut_twoLeafEdge :
    IsBoundaryAtInfinity (twoLeafEdge ⊤) twoIsolated := by
  have hcut : ∀ x y : Fin 2, ¬(cutGraph (twoLeafEdge ⊤) 0 1).Adj x y := by
    intro x y
    simp only [cutGraph, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
    change ¬((graphOf e2).Adj x y ∧ ¬s(x, y) = s(0, 1))
    revert x y
    decide
  refine ⟨0, 1, by decide, weight_top, id, fun _ _ h => h, fun w => ?_, fun _ => rfl,
    fun x y => ?_, fun x y h => absurd h (hcut x y), fun x y w _ _ h => absurd h (hcut x w)⟩
  · refine ⟨fun _ => ⟨⟨w, SimpleGraph.Reachable.refl _⟩, fun h => h.2.1 ⟨w, rfl⟩⟩,
      fun _ => ⟨w, rfl⟩⟩
  · constructor
    · intro h
      exact h.elim
    · rintro (h | ⟨_, w, _, h, _⟩)
      · exact absurd h (hcut x y)
      · exact absurd h (hcut x w)

-- In wald space the two-leaf tree with an edge of infinite length is the forest of two
-- isolated leaves.
example :
    (Quot.mk _ (Quotient.mk isoSetoid ⟨twoLeafEdge ⊤, twoLeafEdge_valid (ℓ := ⊤) (by simp)⟩) :
        WaldSpace 2) =
      Quot.mk _ (Quotient.mk isoSetoid ⟨twoIsolated, twoIsolated_valid⟩) :=
  Quot.sound (Relation.EqvGen.rel _ _ ⟨_, _, rfl, rfl, Or.inr cut_twoLeafEdge⟩)

/-! ### A cut that suppresses a vertex -/

-- The star with centre `3` and leaves `0, 1, 2`.
private def e4 : List (Fin 4 × Fin 4) := [(0, 3), (1, 3), (2, 3)]

private theorem e4_reachable (u v : Fin 4) : (graphOf e4).Reachable u v := by
  have hc : ∀ u : Fin 4, (graphOf e4).Reachable u 3 := by
    intro u
    fin_cases u
    · exact (show (graphOf e4).Adj 0 3 by decide).reachable
    · exact (show (graphOf e4).Adj 1 3 by decide).reachable
    · exact (show (graphOf e4).Adj 2 3 by decide).reachable
    · exact SimpleGraph.Reachable.refl _
  exact (hc u).trans (hc v).symm

-- The leaves `1, 2, 3` (vertices `0, 1, 2`) around the centre `3`; the pendant edge of leaf `1`
-- has infinite length, the others length `1`.
private abbrev star3 : LabelledForest 3 where
  V := Fin 4
  G := graphOf e4
  isAcyclic := isAcyclic_of_tree e4 ⟨0⟩ e4_reachable (by decide)
  len e := if e = s(0, 3) then ⊤ else 1
  label := Fin.castSucc
  label_injective := Fin.castSucc_injective 3
  two_le := by norm_num

private theorem star3_leaf_iff (v : Fin 4) : v ∈ Set.range star3.label ↔ IsLeaf star3 v := by
  change v ∈ Set.range Fin.castSucc ↔ (graphOf e4).degree v ≤ 1
  fin_cases v
  · exact ⟨fun _ => by decide, fun _ => ⟨0, rfl⟩⟩
  · exact ⟨fun _ => by decide, fun _ => ⟨1, rfl⟩⟩
  · exact ⟨fun _ => by decide, fun _ => ⟨2, rfl⟩⟩
  · refine ⟨fun ⟨i, hi⟩ => absurd hi (Fin.castSucc_ne_last i), fun h => absurd h (by decide)⟩

private theorem star3_valid : IsWaldForest star3 := by
  refine ⟨star3_leaf_iff, fun v hv => ?_, positiveEdge_of_forall _ fun e => weight_pos ?_⟩
  · have : v = 3 := by
      by_contra h
      have h3 : v.val ≠ 3 := fun h' => h (Fin.ext h')
      have := v.isLt
      exact hv ⟨⟨v.val, by omega⟩, Fin.ext rfl⟩
    subst this
    change 3 ≤ (graphOf e4).degree 3
    decide
  · change 0 < if e = s(0, 3) then (⊤ : ℝ≥0∞) else 1
    split_ifs <;> simp

-- The result: leaf `1` isolated, and the leaves `2, 3` joined by one edge of length `2`.
private def e3 : List (Fin 3 × Fin 3) := [(1, 2)]

private theorem e3_le : graphOf e3 ≤ SimpleGraph.pathGraph 3 := by
  intro a b h
  rw [SimpleGraph.pathGraph_adj]
  revert a b
  decide

private abbrev cutStar3 : LabelledForest 3 where
  V := Fin 3
  G := graphOf e3
  isAcyclic := (SimpleGraph.isTree_pathGraph.mpr (by norm_num)).isAcyclic.anti e3_le
  len _ := 2
  label := id
  label_injective := fun _ _ h => h
  two_le := by norm_num

private theorem cutStar3_valid : IsWaldForest cutStar3 := by
  refine ⟨fun v => ⟨fun _ => ?_, fun _ => ⟨v, rfl⟩⟩, fun v hv => absurd ⟨v, rfl⟩ hv,
    positiveEdge_of_forall _ fun _ => weight_pos (by simp)⟩
  change (graphOf e3).degree v ≤ 1
  fin_cases v <;> decide

private theorem star3_cut_adj (a b : Fin 4) :
    (cutGraph star3 0 3).Adj a b ↔ (graphOf e4).Adj a b ∧ ¬s(a, b) = s(0, 3) := by
  simp only [cutGraph, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]

private theorem star3_suppressed_iff (w : Fin 4) : IsSuppressedAfterCut star3 0 3 w ↔ w = 3 := by
  have hdeg : (cutGraph star3 0 3).degree 3 = 2 := by
    decide
  constructor
  · rintro ⟨hw, hlab, -⟩
    rcases hw with rfl | rfl
    · exact absurd ⟨0, rfl⟩ hlab
    · rfl
  · rintro rfl
    exact ⟨Or.inr rfl, fun ⟨i, hi⟩ => absurd hi (Fin.castSucc_ne_last i), hdeg⟩

-- Cutting the pendant edge of infinite length of leaf `1` leaves `1` isolated and the centre of
-- degree `2`; suppressing it joins the leaves `2, 3` by one edge of weight `a + b - ab`, which is
-- the edge of length `1 + 1 = 2`.
private theorem cut_star3 : IsBoundaryAtInfinity star3 cutStar3 := by
  have hw1 : weight (1 : ℝ≥0∞) = 1 - Real.exp (-1) := by simp [weight]
  have hw2 : weight (2 : ℝ≥0∞) = 1 - Real.exp (-2) := by
    simp [weight, ENNReal.ofNat_ne_top]
  have hexp : Real.exp (-2) = Real.exp (-1) * Real.exp (-1) := by
    rw [← Real.exp_add]
    norm_num
  refine ⟨0, 3, by decide, by simp [star3, weight_top], Fin.castSucc, Fin.castSucc_injective 3,
    fun w => ?_, fun _ => rfl, fun x y => ?_, fun x y h => ?_, fun x y w hxy hw hx hy => ?_⟩
  · rw [star3_suppressed_iff]
    constructor
    · rintro ⟨i, rfl⟩
      refine ⟨⟨i, SimpleGraph.Reachable.refl _⟩, Fin.castSucc_ne_last i⟩
    · rintro ⟨-, hw⟩
      have h3 : w.val ≠ 3 := fun h' => hw (Fin.ext h')
      have := w.isLt
      exact ⟨⟨w.val, by omega⟩, Fin.ext rfl⟩
  · simp only [star3_suppressed_iff, exists_eq_left, star3_cut_adj]
    revert x y
    decide
  · rw [star3_cut_adj] at h
    revert h
    revert x y
    decide
  · rw [star3_suppressed_iff] at hw
    subst hw
    rw [star3_cut_adj] at hx hy
    have hx' : s(Fin.castSucc x, 3) ≠ s(0, 3) := hx.2
    have hy' : s(3, Fin.castSucc y) ≠ s(0, 3) := hy.2
    change weight 2 = weight (if s(Fin.castSucc x, 3) = s(0, 3) then ⊤ else 1) +
      weight (if s(3, Fin.castSucc y) = s(0, 3) then ⊤ else 1) -
      weight (if s(Fin.castSucc x, 3) = s(0, 3) then ⊤ else 1) *
        weight (if s(3, Fin.castSucc y) = s(0, 3) then ⊤ else 1)
    simp only [hx', hy', ↓reduceIte]
    rw [hw1, hw2, hexp]
    ring

-- In wald space the star is identified with its cut.
example :
    (Quot.mk _ (Quotient.mk isoSetoid ⟨star3, star3_valid⟩) : WaldSpace 3) =
      Quot.mk _ (Quotient.mk isoSetoid ⟨cutStar3, cutStar3_valid⟩) :=
  Quot.sound (Relation.EqvGen.rel _ _ ⟨_, _, rfl, rfl, Or.inr cut_star3⟩)

/-! ### A contraction at the BHV boundary -/

-- The tree with leaves `0, 1` at the vertex `4`, leaves `2, 3` at the vertex `5`, and the
-- internal edge `4–5`.
private def e6 : List (Fin 6 × Fin 6) := [(0, 4), (1, 4), (4, 5), (2, 5), (3, 5)]

private theorem e6_reachable (u v : Fin 6) : (graphOf e6).Reachable u v := by
  have h45 : (graphOf e6).Adj 4 5 := by decide
  have hc : ∀ u : Fin 6, (graphOf e6).Reachable u 4 := by
    intro u
    fin_cases u
    · exact (show (graphOf e6).Adj 0 4 by decide).reachable
    · exact (show (graphOf e6).Adj 1 4 by decide).reachable
    · exact (show (graphOf e6).Adj 2 5 by decide).reachable.trans h45.symm.reachable
    · exact (show (graphOf e6).Adj 3 5 by decide).reachable.trans h45.symm.reachable
    · exact SimpleGraph.Reachable.refl _
    · exact h45.symm.reachable
  exact (hc u).trans (hc v).symm

-- The leaves `1, …, 4` (vertices `0, …, 3`); the internal edge `4–5` has length `0` and the
-- pendant edges length `1`.
private abbrev tree4 : LabelledForest 4 where
  V := Fin 6
  G := graphOf e6
  isAcyclic := isAcyclic_of_tree e6 ⟨0⟩ e6_reachable (by decide)
  len e := if e = s(4, 5) then 0 else 1
  label := Fin.castLE (by norm_num)
  label_injective := Fin.castLE_injective _
  two_le := by norm_num

private theorem tree4_valid : IsWaldForest tree4 := by
  refine ⟨fun v => ?_, fun v hv => ?_, ?_⟩
  · change v ∈ Set.range (Fin.castLE (by norm_num : 4 ≤ 6)) ↔ (graphOf e6).degree v ≤ 1
    fin_cases v
    · exact ⟨fun _ => by decide, fun _ => ⟨0, rfl⟩⟩
    · exact ⟨fun _ => by decide, fun _ => ⟨1, rfl⟩⟩
    · exact ⟨fun _ => by decide, fun _ => ⟨2, rfl⟩⟩
    · exact ⟨fun _ => by decide, fun _ => ⟨3, rfl⟩⟩
    · refine ⟨fun ⟨i, hi⟩ => ?_, fun h => absurd h (by decide)⟩
      have := congrArg Fin.val hi
      simp at this
      omega
    · refine ⟨fun ⟨i, hi⟩ => ?_, fun h => absurd h (by decide)⟩
      have := congrArg Fin.val hi
      simp at this
      omega
  · change 3 ≤ (graphOf e6).degree v
    fin_cases v
    · exact absurd ⟨0, rfl⟩ hv
    · exact absurd ⟨1, rfl⟩ hv
    · exact absurd ⟨2, rfl⟩ hv
    · exact absurd ⟨3, rfl⟩ hv
    · decide
    · decide
  · intro u v hu _ huv p _
    cases p with
    | nil => exact absurd rfl huv
    | @cons _ w _ hadj q =>
      refine ⟨s(u, w), by simp, weight_pos ?_⟩
      have hu' : u ≠ 4 ∧ u ≠ 5 := by
        simp only [IsLeaf] at hu
        change (graphOf e6).degree u ≤ 1 at hu
        revert hu
        fin_cases u <;> decide
      have hne : s(u, w) ≠ s(4, 5) := by
        intro h
        rcases Sym2.eq_iff.mp h with ⟨h1, -⟩ | ⟨h1, -⟩
        · exact hu'.1 h1
        · exact hu'.2 h1
      change 0 < if s(u, w) = s(4, 5) then (0 : ℝ≥0∞) else 1
      simp [hne]

-- The star with centre `4` and leaves `0, …, 3`, all edges of length `1`.
private def e5 : List (Fin 5 × Fin 5) := [(0, 4), (1, 4), (2, 4), (3, 4)]

private theorem e5_reachable (u v : Fin 5) : (graphOf e5).Reachable u v := by
  have hc : ∀ u : Fin 5, (graphOf e5).Reachable u 4 := by
    intro u
    fin_cases u
    · exact (show (graphOf e5).Adj 0 4 by decide).reachable
    · exact (show (graphOf e5).Adj 1 4 by decide).reachable
    · exact (show (graphOf e5).Adj 2 4 by decide).reachable
    · exact (show (graphOf e5).Adj 3 4 by decide).reachable
    · exact SimpleGraph.Reachable.refl _
  exact (hc u).trans (hc v).symm

private abbrev star4 : LabelledForest 4 where
  V := Fin 5
  G := graphOf e5
  isAcyclic := isAcyclic_of_tree e5 ⟨0⟩ e5_reachable (by decide)
  len _ := 1
  label := Fin.castSucc
  label_injective := Fin.castSucc_injective 4
  two_le := by norm_num

private theorem star4_valid : IsWaldForest star4 := by
  refine ⟨fun v => ?_, fun v hv => ?_, positiveEdge_of_forall _ fun _ => weight_pos one_pos⟩
  · change v ∈ Set.range Fin.castSucc ↔ (graphOf e5).degree v ≤ 1
    fin_cases v
    · exact ⟨fun _ => by decide, fun _ => ⟨0, rfl⟩⟩
    · exact ⟨fun _ => by decide, fun _ => ⟨1, rfl⟩⟩
    · exact ⟨fun _ => by decide, fun _ => ⟨2, rfl⟩⟩
    · exact ⟨fun _ => by decide, fun _ => ⟨3, rfl⟩⟩
    · exact ⟨fun ⟨i, hi⟩ => absurd hi (Fin.castSucc_ne_last i), fun h => absurd h (by decide)⟩
  · change 3 ≤ (graphOf e5).degree v
    fin_cases v
    · exact absurd ⟨0, rfl⟩ hv
    · exact absurd ⟨1, rfl⟩ hv
    · exact absurd ⟨2, rfl⟩ hv
    · exact absurd ⟨3, rfl⟩ hv
    · decide

private theorem tree4_weight_eq_zero_iff (e : Sym2 (Fin 6)) :
    weight (tree4.len e) = 0 ↔ e = s(4, 5) := by
  change weight (if e = s(4, 5) then 0 else 1) = 0 ↔ _
  split_ifs with h
  · simp [h, weight_zero]
  · simp only [h, iff_false]
    exact (weight_pos one_pos).ne'

-- The only internal edge of weight zero is `4–5`.
private theorem tree4_zwi_iff (a b : Fin 6) :
    ZeroWeightInternal tree4 a b ↔ (a = 4 ∧ b = 5) ∨ (a = 5 ∧ b = 4) := by
  unfold ZeroWeightInternal IsInternalEdge IsLeaf
  rw [tree4_weight_eq_zero_iff]
  revert a b
  decide

-- The vertices `4` and `5` are merged.
private def φ4 : Fin 6 → Fin 5 := ![0, 1, 2, 3, 4, 4]

private theorem tree4_merge_iff (a b : Fin 6) :
    φ4 a = φ4 b ↔ Relation.ReflTransGen (ZeroWeightInternal tree4) a b := by
  have hstep : ∀ a b, φ4 a = φ4 b → a = b ∨ (a = 4 ∧ b = 5) ∨ (a = 5 ∧ b = 4) := by decide
  constructor
  · intro h
    rcases hstep a b h with rfl | hab
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single ((tree4_zwi_iff a b).mpr hab)
  · intro h
    induction h with
    | refl => rfl
    | tail _ hbc ih =>
      rw [ih]
      rcases (tree4_zwi_iff _ _).mp hbc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

-- Contracting the internal edge of length zero merges `4` and `5` into the centre of the star.
private theorem bhv_tree4 : IsBHVBoundary tree4 star4 := by
  refine ⟨φ4, by decide, tree4_merge_iff, fun x y => ?_, fun a b _ hz => ?_, by decide⟩
  · simp only [tree4_zwi_iff]
    revert x y
    decide
  · have hne : s(a, b) ≠ s(4, 5) := by
      intro h
      apply hz
      rw [tree4_zwi_iff]
      rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
    change weight 1 = weight (if s(a, b) = s(4, 5) then 0 else 1)
    simp [hne]

-- In wald space the tree with an internal edge of length zero is the star.
example :
    (Quot.mk _ (Quotient.mk isoSetoid ⟨tree4, tree4_valid⟩) : WaldSpace 4) =
      Quot.mk _ (Quotient.mk isoSetoid ⟨star4, star4_valid⟩) :=
  Quot.sound (Relation.EqvGen.rel _ _ ⟨_, _, rfl, rfl, Or.inl bhv_tree4⟩)

end DomainsTest.Biology.Phylogenetics.WaldSpace
