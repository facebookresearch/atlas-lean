/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.MinSumMulticenterUnitPlanarMaxDegreeThreeMinSumMulticenterUnitPlanarMaxDegreeThreeMemNP
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tests: unit MIN-SUM MULTICENTER on planar graphs of maximum degree 3 belongs to NP

One point serves the path on three vertices at total distance exactly two, also when it may lie
inside an edge. So one verifier separates the bounds `B ≥ 2` from the bounds `B < 2`. A star with
four leaves is feasible as an instance of MIN-SUM MULTICENTER, but its centre has degree four, and
a path with a weight or a length two is not a unit instance.
-/

namespace CSLibExtTest.Complexity.NPComplete
namespace MinSumMulticenterUnitPlanarMaxDegreeThreeMinSumMulticenterUnitPlanarMaxDegreeThreeMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete
open MinSumMulticenter (MinSumMulticenterInstance MinSumMulticenterFeasible Graph OnGraph DistLE
  walkLength edgeLength weight)
open MinSumMulticenterUnitPlanarMaxDegreeThree

/-- The path `0 - 1 - 2` with unit weights and lengths, one point and the bound `B`. -/
private abbrev path (B : ℕ) : MinSumMulticenterInstance :=
  (3, [(0, 1, 1), (1, 2, 1)], [1, 1, 1], 1, (B, 1))

private theorem adj_iff {B : ℕ} (a b : Fin 3) :
    (Graph (path B)).Adj a b ↔ a.val + 1 = b.val ∨ b.val + 1 = a.val := by
  simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, List.map_cons,
    List.map_nil, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, ne_eq, Fin.ext_iff]
  omega

private theorem unit_lengths : ∀ a b : Fin 3, a.val + 1 = b.val ∨ b.val + 1 = a.val →
    edgeLength (path 1) s(a, b) = 1 := by decide

private theorem edgeLength_path {B : ℕ} {a b : Fin 3} (h : (Graph (path B)).Adj a b) :
    edgeLength (path B) s(a, b) = 1 := unit_lengths a b ((adj_iff a b).mp h)

private theorem weight_path {B : ℕ} (v : Fin 3) : weight (path B) v = 1 := by
  fin_cases v <;> rfl

private theorem abs_sub_le_walkLength {B : ℕ} {u v : Fin 3} (W : (Graph (path B)).Walk u v) :
    |(u.val : ℝ) - v.val| ≤ walkLength (path B) W := by
  induction W with
  | nil => simp [walkLength]
  | @cons u v w h W ih =>
    have h₁ : walkLength (path B) (.cons h W) = 1 + walkLength (path B) W := by
      simp [walkLength, edgeLength_path h]
    have h₂ : |(u.val : ℝ) - v.val| = 1 := by
      rcases (adj_iff u v).mp h with h | h <;> rw [← h] <;> simp
    rw [h₁, Nat.cast_add, Nat.cast_one]
    linarith [abs_sub_le (u.val : ℝ) v.val w.val]

/-- A point of the path has a coordinate, and distances to it are at least those on the line. -/
private theorem exists_coordinate {B : ℕ} {p : Fin 3 × Fin 3 × ℝ} (hp : OnGraph (path B) p) :
    ∃ s : ℝ, ∀ (v : Fin 3) (r : ℝ), DistLE (path B) v p r → |(v.val : ℝ) - s| ≤ r := by
  obtain ⟨a, b, t⟩ := p
  rcases hp with ⟨hab, ht⟩ | ⟨hab, h₀, h₁⟩
  · dsimp only at hab ht
    subst hab ht
    refine ⟨a.val, fun v r h => ?_⟩
    rcases h with ⟨W, hW⟩ | ⟨W, hW⟩
    · linarith [abs_sub_le_walkLength W]
    · linarith [abs_sub_le_walkLength W, Nat.cast_nonneg (α := ℝ) (edgeLength (path B) s(a, a))]
  · refine ⟨a.val + t * (b.val - a.val), fun v r h => ?_⟩
    dsimp only at hab h₀
    simp only [DistLE, edgeLength_path hab, Nat.cast_one] at h h₁
    have hb : (b.val : ℝ) = a.val + 1 ∧ t * (b.val - a.val) = t ∨
        (a.val : ℝ) = b.val + 1 ∧ t * (b.val - a.val) = -t := by
      rcases (adj_iff a b).mp hab with h | h
      · have hb : (b.val : ℝ) = a.val + 1 := by exact_mod_cast h.symm
        exact Or.inl ⟨hb, by rw [hb]; ring⟩
      · have hb : (a.val : ℝ) = b.val + 1 := by exact_mod_cast h.symm
        exact Or.inr ⟨hb, by rw [hb]; ring⟩
    rcases h with ⟨W, hW⟩ | ⟨W, hW⟩ <;>
      obtain ⟨h₂, h₃⟩ := abs_le.mp (abs_sub_le_walkLength W) <;>
      rcases hb with ⟨hb, ht⟩ | ⟨hb, ht⟩ <;> rw [ht] <;>
      refine abs_le.mpr ⟨?_, ?_⟩ <;> linarith

private theorem path_feasible_iff {B : ℕ} : MinSumMulticenterFeasible (path B) ↔ 2 ≤ B := by
  constructor
  · rintro ⟨P, hc, hon, r, hr, hs⟩
    obtain ⟨p, hp, h₀⟩ := hr 0
    obtain ⟨q, hq, h₁⟩ := hr 1
    obtain ⟨q', hq', h₂⟩ := hr 2
    obtain rfl := Finset.card_le_one.mp hc q hq p hp
    obtain rfl := Finset.card_le_one.mp hc q' hq' q hq
    obtain ⟨s, hd⟩ := exists_coordinate (hon _ hp)
    have h₀ : |(0 : ℝ) - s| ≤ r 0 := by simpa using hd _ _ h₀
    have h₁ : |(1 : ℝ) - s| ≤ r 1 := by simpa using hd _ _ h₁
    have h₂ : |(2 : ℝ) - s| ≤ r 2 := by simpa using hd _ _ h₂
    simp only [weight_path, Fin.sum_univ_three, Nat.cast_one, one_mul, div_one] at hs
    have := (abs_nonneg _).trans h₁
    have := (abs_le.mp h₀).1
    have := (abs_le.mp h₂).2
    exact_mod_cast (show (2 : ℝ) ≤ B by linarith)
  · intro hB
    have near : ∀ v : Fin 3, v ≠ 1 → v.val + 1 = (1 : Fin 3).val ∨ (1 : Fin 3).val + 1 = v.val := by
      decide
    refine ⟨{(1, 1, 0)}, by simp, by simp [OnGraph], fun v => if v = 1 then 0 else 1,
      fun v => ⟨_, Finset.mem_singleton_self _, Or.inl ?_⟩, ?_⟩
    · by_cases hv : v = 1
      · subst hv
        exact ⟨.nil, by simp [walkLength]⟩
      · have h : (Graph (path B)).Adj v 1 := (adj_iff v 1).mpr (near v hv)
        exact ⟨.cons h .nil, by simp [walkLength, edgeLength_path h, hv]⟩
    · have hs : ∑ v : Fin 3, (weight (path B) v : ℝ) * (if v = 1 then 0 else 1) = 2 := by
        simp only [weight_path, Fin.sum_univ_three]
        norm_num
      refine hs.trans_le ?_
      simpa using hB

private theorem path_isPlanar (B : ℕ) : (Graph (path B)).IsPlanar := by
  let f (v : Fin 3) : ℝ × ℝ := (v.val, 0)
  have pick : ∀ v w : Fin 3, v.val + 1 = w.val ∨ w.val + 1 = v.val →
      (v = 0 ∧ w = 1) ∨ (v = 1 ∧ w = 0) ∨ (v = 1 ∧ w = 2) ∨ (v = 2 ∧ w = 1) := by decide
  have side {v w : Fin 3} (h : (Graph (path B)).Adj v w) :
      (({v, w} : Set (Fin 3)) = {0, 1} ∧ ({f v, f w} : Set (ℝ × ℝ)) = {f 0, f 1} ∧
        ∀ P ∈ SimpleGraph.Segment (f v) (f w), P.1 ≤ 1 ∧ P.2 = 0) ∨
      (({v, w} : Set (Fin 3)) = {1, 2} ∧ ({f v, f w} : Set (ℝ × ℝ)) = {f 1, f 2} ∧
        ∀ P ∈ SimpleGraph.Segment (f v) (f w), 1 ≤ P.1 ∧ P.2 = 0) := by
    rcases pick v w ((adj_iff v w).mp h) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine Or.inl ⟨rfl, rfl, ?_⟩
      rintro P ⟨t, h₀, h₁, hx, hy⟩
      norm_num [f] at hx hy
      exact ⟨by linarith, hy⟩
    · refine Or.inl ⟨Set.pair_comm _ _, Set.pair_comm _ _, ?_⟩
      rintro P ⟨t, h₀, h₁, hx, hy⟩
      norm_num [f] at hx hy
      exact ⟨by linarith, hy⟩
    · refine Or.inr ⟨rfl, rfl, ?_⟩
      rintro P ⟨t, h₀, h₁, hx, hy⟩
      norm_num [f] at hx hy
      exact ⟨by linarith, hy⟩
    · refine Or.inr ⟨Set.pair_comm _ _, Set.pair_comm _ _, ?_⟩
      rintro P ⟨t, h₀, h₁, hx, hy⟩
      norm_num [f] at hx hy
      exact ⟨by linarith, hy⟩
  have f_inj : Function.Injective f := fun a b h =>
    Fin.ext (Nat.cast_injective (R := ℝ) (congrArg Prod.fst h))
  have middle {P : ℝ × ℝ} (h₁ : P.1 ≤ 1 ∧ P.2 = 0) (h₂ : 1 ≤ P.1 ∧ P.2 = 0) : P = f 1 :=
    Prod.ext (by simpa [f] using h₁.1.antisymm h₂.1) h₁.2
  refine Or.inr ⟨f, f_inj, fun v w h he => h.ne (f_inj he), fun v w x y h h' hne P hP => ?_⟩
  rcases side h with ⟨e₁, e₂, e₃⟩ | ⟨e₁, e₂, e₃⟩ <;>
    rcases side h' with ⟨e₁', e₂', e₃'⟩ | ⟨e₁', e₂', e₃'⟩
  · exact (hne (e₁.trans e₁'.symm)).elim
  · rw [e₂, e₂', middle (e₃ P hP.1) (e₃' P hP.2)]
    exact ⟨Or.inr rfl, Or.inl rfl⟩
  · rw [e₂, e₂', middle (e₃' P hP.2) (e₃ P hP.1)]
    exact ⟨Or.inl rfl, Or.inr rfl⟩
  · exact (hne (e₁.trans e₁'.symm)).elim

private theorem path_wellFormed {B : ℕ} (hB : 0 < B) : WellFormed (path B) := by
  classical
  refine ⟨by simpa [MinSumMulticenter.WellFormed] using hB, by simp, by simp, path_isPlanar B,
    fun v => ?_⟩
  exact (SimpleGraph.degree_lt_card_verts v).le.trans (Fintype.card_fin 3).le

private theorem path_iff (B : ℕ) :
    minSumMulticenterUnitPlanarMaxDegreeThreeDec (bitEncode (path B)) = true ↔ 2 ≤ B := by
  simp only [minSumMulticenterUnitPlanarMaxDegreeThreeDec, bitDecode_bitEncode, decide_eq_true_eq,
    path_feasible_iff]
  exact and_iff_right_of_imp fun h => path_wellFormed (by omega)

/-- The star with the centre `0` and four leaves, one point and the bound four. -/
private abbrev star : MinSumMulticenterInstance :=
  (5, [(0, 1, 1), (0, 2, 1), (0, 3, 1), (0, 4, 1)], [1, 1, 1, 1, 1], 1, (4, 1))

private theorem star_adj (v : Fin 5) (hv : v ≠ 0) : (Graph star).Adj v 0 := by
  fin_cases v <;> simp [Graph, Cslib.Complexity.Karp.edgeGraph] at hv ⊢

-- Only the degree bound rejects the star.
example : MinSumMulticenter.WellFormed star ∧ MinSumMulticenterFeasible star := by
  refine ⟨by simp [MinSumMulticenter.WellFormed], {(0, 0, 0)}, by simp, by simp [OnGraph],
    fun v => if v = 0 then 0 else 1, fun v => ⟨_, Finset.mem_singleton_self _, Or.inl ?_⟩, ?_⟩
  · have unit : ∀ v : Fin 5, v ≠ 0 → edgeLength star s(v, 0) = 1 := by decide
    by_cases hv : v = 0
    · subst hv
      exact ⟨.nil, by simp [walkLength]⟩
    · exact ⟨.cons (star_adj v hv) .nil, by simp [walkLength, unit v hv, hv]⟩
  · have hw : ∀ v : Fin 5, weight star v = 1 := by decide
    simp only [hw, Fin.sum_univ_five]
    norm_num

private theorem star_not_wellFormed : ¬ WellFormed star := by
  classical
  rintro ⟨-, -, -, -, h⟩
  have h₀ := h 0
  rw [← SimpleGraph.card_neighborFinset_eq_degree] at h₀
  have h₁ : ({1, 2, 3, 4} : Finset (Fin 5)) ⊆ (Graph star).neighborFinset 0 := fun v hv =>
    (SimpleGraph.mem_neighborFinset _ _ _).mpr (star_adj v (by rintro rfl; simp at hv)).symm
  have h₂ : 4 ≤ _ := Finset.card_le_card h₁
  exact absurd (h₂.trans (by convert h₀)) (by decide)

-- Weights and lengths must be one.
example : ¬ WellFormed (3, [(0, 1, 1), (1, 2, 1)], [1, 2, 1], 1, (2, 1)) :=
  fun h => absurd (h.2.1 2 (by simp)) (by decide)

example : ¬ WellFormed (3, [(0, 1, 2), (1, 2, 1)], [1, 1, 1], 1, (3, 1)) :=
  fun h => absurd (h.2.2.1 (0, 1, 2) (by simp)) (by decide)

-- One polynomial-time verifier has a short certificate for the path exactly when `B ≥ 2`, and none
-- for the star or for a string which encodes no instance.
example : ∃ (p : Polynomial ℕ) (V : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime V ∧
    (∀ B, (∃ w : List Bool, w.length ≤ p.eval (bitEncode (path B)).length ∧
      V (bitEncode (path B), w) = true) ↔ 2 ≤ B) ∧
    (¬ ∃ w : List Bool, w.length ≤ p.eval (bitEncode star).length ∧
      V (bitEncode star, w) = true) ∧
    ¬ ∃ w : List Bool, w.length ≤ p.eval 1 ∧ V ([true], w) = true := by
  obtain ⟨p, V, hV, he⟩ := minSumMulticenterUnitPlanarMaxDegreeThree_mem_NP
  refine ⟨p, V, hV, fun B => (he _).symm.trans (path_iff B), fun h => ?_,
    fun h => Bool.false_ne_true ((he [true]).mpr h)⟩
  have h := (he _).mpr h
  simp only [minSumMulticenterUnitPlanarMaxDegreeThreeDec, bitDecode_bitEncode,
    decide_eq_true_eq] at h
  exact star_not_wellFormed h.1

end MinSumMulticenterUnitPlanarMaxDegreeThreeMinSumMulticenterUnitPlanarMaxDegreeThreeMemNP
end CSLibExtTest.Complexity.NPComplete
