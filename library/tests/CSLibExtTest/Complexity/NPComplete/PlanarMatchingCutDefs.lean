/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.PlanarMatchingCutDefs
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace MetaMathlibExt.Complexity.NPComplete.PlanarMatchingCut

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.MatchingCut
open SimpleGraph (Segment)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : MatchingCutInstance) :
    planarMatchingCutDec (bitEncode i) = true ↔ WellFormed i ∧ MatchingCutFeasible i := by
  simp [planarMatchingCutDec, bitDecode_bitEncode]

/-- Adjacency in the graph of an instance is membership of either orientation. -/
private theorem graph_adj (i : MatchingCutInstance) (u v : Fin i.1) :
    (Graph i).Adj u v ↔ u ≠ v ∧ (((u : ℕ), (v : ℕ)) ∈ i.2 ∨ ((v : ℕ), (u : ℕ)) ∈ i.2) :=
  SimpleGraph.fromRel_adj _ _ _

/-- A closed segment does not depend on the order of its endpoints. -/
private theorem segment_comm (a b : ℝ × ℝ) : Segment a b = Segment b a := by
  ext p
  constructor <;> rintro ⟨t, h0, h1, hx, hy⟩ <;>
    exact ⟨1 - t, by linarith, by linarith, by rw [hx]; ring, by rw [hy]; ring⟩

/-- An edge-list graph is planar when an injective drawing `f` of its vertices makes the segments
of any two entries of the list meet only in common endpoints. -/
private theorem edgeGraph_isPlanar {n : ℕ} (es : List (ℕ × ℕ)) (f : ℕ → ℝ × ℝ)
    (hinj : ∀ a < n, ∀ b < n, f a = f b → a = b)
    (hes : es.Pairwise fun e e' =>
      Segment (f e.1) (f e.2) ∩ Segment (f e'.1) (f e'.2) ⊆
        {f e.1, f e.2} ∩ {f e'.1, f e'.2}) :
    (Cslib.Complexity.Karp.edgeGraph n es).IsPlanar := by
  have key : ∀ e ∈ es, ∀ e' ∈ es, e ≠ e' →
      Segment (f e.1) (f e.2) ∩ Segment (f e'.1) (f e'.2) ⊆
        {f e.1, f e.2} ∩ {f e'.1, f e'.2} := by
    let : Std.Symm fun e e' : ℕ × ℕ =>
        Segment (f e.1) (f e.2) ∩ Segment (f e'.1) (f e'.2) ⊆
          {f e.1, f e.2} ∩ {f e'.1, f e'.2} :=
      ⟨fun e e' h => by rwa [Set.inter_comm, Set.inter_comm {f e'.1, f e'.2}]⟩
    exact hes.forall
  right
  refine ⟨fun v => f v, fun a b h => Fin.ext (hinj _ a.2 _ b.2 h),
    fun v w h e => h.ne (Fin.ext (hinj _ v.2 _ w.2 e)), ?_⟩
  intro v w x y h₁ h₂ hne
  simp only [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj] at h₁ h₂
  have hne' : ∀ {a b c d : Fin n}, ({a, b} : Set (Fin n)) ≠ {c, d} →
      ((a : ℕ), (b : ℕ)) ≠ ((c : ℕ), (d : ℕ)) := fun h e => by
    simp only [Prod.mk.injEq] at e
    exact h (by rw [Fin.ext e.1, Fin.ext e.2])
  have h₂' : ({v, w} : Set (Fin n)) ≠ {y, x} := by rwa [Set.pair_comm y]
  have h₃' : ({w, v} : Set (Fin n)) ≠ {x, y} := by rwa [Set.pair_comm w]
  have h₄' : ({w, v} : Set (Fin n)) ≠ {y, x} := by rwa [Set.pair_comm w, Set.pair_comm y]
  rcases h₁.2 with h₁ | h₁ <;> rcases h₂.2 with h₂ | h₂
  · exact key _ h₁ _ h₂ (hne' hne)
  · simpa only [segment_comm (f y), Set.pair_comm (f y)] using key _ h₁ _ h₂ (hne' h₂')
  · simpa only [segment_comm (f w), Set.pair_comm (f w)] using key _ h₁ _ h₂ (hne' h₃')
  · simpa only [segment_comm (f w), Set.pair_comm (f w), segment_comm (f y),
      Set.pair_comm (f y)] using key _ h₁ _ h₂ (hne' h₄')

/-- The triangle drawn on three points. -/
private theorem triangle_isPlanar : (Graph ((3, [(0, 1), (1, 2), (0,
    2)]) : MatchingCutInstance)).IsPlanar := by
  have key : ∀ a < 3, ∀ b < 3, ([2, 4, 3] : List ℕ).getD a 0 = ([2, 4, 3] : List ℕ).getD b 0 →
      a = b := by decide
  refine edgeGraph_isPlanar _ (fun k => ((([2, 4, 3] : List ℕ).getD k 0 : ℝ),
    (([2, 2, 4] : List ℕ).getD k 0 : ℝ))) (fun a ha b hb h => key a ha b hb (by
      have := congrArg Prod.fst h
      simp only at this
      exact_mod_cast this)) ?_
  simp only [List.pairwise_cons, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, List.Pairwise.nil, and_true]
  and_intros
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    have hz : (a, b) = (4, 2) := Prod.ext (by linarith) (by linarith)
    simp only [hz, List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat, Set.mem_inter_iff,
      Set.mem_insert_iff, Set.mem_singleton_iff, true_or, or_true, and_self]
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    have hz : (a, b) = (2, 2) := Prod.ext (by linarith) (by linarith)
    simp only [hz, List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat, Set.mem_inter_iff,
      Set.mem_insert_iff, Set.mem_singleton_iff, true_or, and_self]
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    have hz : (a, b) = (3, 4) := Prod.ext (by linarith) (by linarith)
    simp only [hz, List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat, Set.mem_inter_iff,
      Set.mem_insert_iff, Set.mem_singleton_iff, or_true, and_self]

/-- The path drawn on three points. -/
private theorem path_isPlanar : (Graph ((3, [(0, 1), (1, 2)]) : MatchingCutInstance)).IsPlanar := by
  have key : ∀ a < 3, ∀ b < 3, ([2, 4, 3] : List ℕ).getD a 0 = ([2, 4, 3] : List ℕ).getD b 0 →
      a = b := by decide
  refine edgeGraph_isPlanar _ (fun k => ((([2, 4, 3] : List ℕ).getD k 0 : ℝ),
    (([2, 2, 4] : List ℕ).getD k 0 : ℝ))) (fun a ha b hb h => key a ha b hb (by
      have := congrArg Prod.fst h
      simp only at this
      exact_mod_cast this)) ?_
  simp only [List.pairwise_cons, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, List.Pairwise.nil, and_true]
  · rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat] at hx hy hx' hy'
    have hz : (a, b) = (4, 2) := Prod.ext (by linarith) (by linarith)
    simp only [hz, List.getD_cons_zero, List.getD_cons_succ, Nat.cast_ofNat, Set.mem_inter_iff,
      Set.mem_insert_iff, Set.mem_singleton_iff, true_or, or_true, and_self]

/-- The planar path `0 - 1 - 2` has the matching cut `{0}`, `{1, 2}`: the decision problem accepts
it. -/
example : planarMatchingCutDec (bitEncode ((3, [(0, 1), (1,
    2)]) : MatchingCutInstance)) = true := by
  let : DecidableRel (Graph ((3, [(0, 1), (1, 2)]) : MatchingCutInstance)).Adj :=
      fun u v => decidable_of_iff _ (graph_adj ((3, [(0, 1), (1,
          2)]) : MatchingCutInstance) u v).symm
  have hw : WellFormed ((3, [(0, 1), (1, 2)]) : MatchingCutInstance) :=
    ⟨by unfold MatchingCut.WellFormed; decide, path_isPlanar⟩
  have hf : MatchingCutFeasible ((3, [(0, 1), (1, 2)]) : MatchingCutInstance) :=
    ⟨![true, false, false], by unfold IsDecomposition; decide⟩
  simp [planarMatchingCutDec, bitDecode_bitEncode, hw, hf]

/-- The planar triangle has no matching cut: the decision problem rejects it. -/
example : WellFormed ((3, [(0, 1), (1, 2), (0, 2)]) : MatchingCutInstance) ∧
    planarMatchingCutDec (bitEncode ((3, [(0, 1), (1, 2), (0,
        2)]) : MatchingCutInstance)) = false := by
  let : DecidableRel (Graph ((3, [(0, 1), (1, 2), (0, 2)]) : MatchingCutInstance)).Adj :=
      fun u v => decidable_of_iff _ (graph_adj ((3, [(0, 1), (1, 2), (0,
          2)]) : MatchingCutInstance) u v).symm
  have hf : ¬ MatchingCutFeasible ((3, [(0, 1), (1, 2), (0, 2)]) : MatchingCutInstance) := by
    unfold MatchingCutFeasible IsDecomposition
    decide
  exact ⟨⟨by unfold MatchingCut.WellFormed; decide, triangle_isPlanar⟩,
    by simp [planarMatchingCutDec, bitDecode_bitEncode, hf]⟩

/-- A repeated edge is malformed for the underlying MATCHING CUT instance. -/
example : ¬ WellFormed ((3, [(0, 1), (1, 2), (0, 1)]) : MatchingCutInstance) := fun h =>
  absurd h.1 (by unfold MatchingCut.WellFormed; decide)

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : planarMatchingCutDec [true] = false := by
  have h : bitDecode (α := MatchingCutInstance) [true] = none := rfl
  simp [planarMatchingCutDec, h]

end MetaMathlibExt.Complexity.NPComplete.PlanarMatchingCut
