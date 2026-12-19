/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.PartitionIntoFourCyclesPlanarDefs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace MetaMathlibExt.Complexity.NPComplete.PartitionIntoFourCyclesPlanar

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.PartitionIntoIsomorphicSubgraphs

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : PartitionIntoIsomorphicSubgraphsInstance) :
    partitionIntoFourCyclesPlanarDec (bitEncode i) = true ↔
      WellFormed i ∧ PartitionIntoIsomorphicSubgraphsFeasible i := by
  simp [partitionIntoFourCyclesPlanarDec, bitDecode_bitEncode]

open SimpleGraph (Segment)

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

/-- Closes a goal about where two drawn segments meet: they are disjoint, or they meet in a
common endpoint. -/
local macro "seg_close" : tactic => `(tactic| first
  | (exfalso; linarith)
  | (refine ⟨?_, ?_⟩ <;> first
      | (left; exact ⟨by linarith, by linarith⟩)
      | (right; exact ⟨by linarith, by linarith⟩)))

/-- The edges of the 4-cycle `0 - 1 - 2 - 3 - 0`, as the pattern lists them. -/
private abbrev c4 : List (ℕ × ℕ) := [(0, 1), (1, 2), (2, 3), (3, 0)]

/-- The 4-cycle drawn as the unit square. -/
private theorem c4_isPlanar : (Cslib.Complexity.Karp.edgeGraph 4 c4).IsPlanar :=
  edgeGraph_isPlanar _ (fun k => [(0, 0), (1, 0), (1, 1), (0, 1)].getD k (0, 0))
    (by
      intro a ha b hb h
      interval_cases a <;> interval_cases b <;> first | rfl | (norm_num at h))
    (by
      simp only [List.pairwise_cons, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
        implies_true, List.Pairwise.nil, and_true]
      and_intros <;> rintro ⟨a, b⟩ ⟨⟨t, ht₀, ht₁, hx, hy⟩, ⟨s, hs₀, hs₁, hx', hy'⟩⟩ <;>
        simp at hx hy hx' hy' ⊢ <;>
        seg_close)

/-- With a single part, the part is the whole vertex set. -/
private theorem setOf_const {n : ℕ} (k : Fin 1) :
    {v : Fin n | (fun _ => (0 : Fin 1)) v = k} = Set.univ := by
  ext v
  simp [Subsingleton.elim (0 : Fin 1) k]

/-- The 4-cycle is planar and is one copy of the pattern: accepted. -/
example :
    partitionIntoFourCyclesPlanarDec (bitEncode ((4, c4, 4,
        c4) : PartitionIntoIsomorphicSubgraphsInstance)) =
    true := by
  have hw : WellFormed ((4, c4, 4, c4) : PartitionIntoIsomorphicSubgraphsInstance) :=
    ⟨⟨by decide, by decide, 1, by decide, rfl⟩, rfl, c4_isPlanar⟩
  have hf : PartitionIntoIsomorphicSubgraphsFeasible ((4, c4, 4,
      c4) : PartitionIntoIsomorphicSubgraphsInstance) := by
    refine ⟨1, one_pos, fun _ => 0, fun k => ?_⟩
    rw [setOf_const]
    exact ⟨(SimpleGraph.induceUnivIso _).symm.toHom, (SimpleGraph.induceUnivIso _).symm.bijective⟩
  simp [partitionIntoFourCyclesPlanarDec, bitDecode_bitEncode, hw, hf]

/-- Four isolated vertices are planar, but a copy of the 4-cycle needs edges: the well-formed
instance is rejected. -/
example : WellFormed ((4, [], 4, c4) : PartitionIntoIsomorphicSubgraphsInstance) ∧
    partitionIntoFourCyclesPlanarDec (bitEncode ((4, [], 4,
        c4) : PartitionIntoIsomorphicSubgraphsInstance)) = false := by
  have h : ¬ PartitionIntoIsomorphicSubgraphsFeasible ((4, [], 4,
      c4) : PartitionIntoIsomorphicSubgraphsInstance) := by
    rintro ⟨q, -, P, hP⟩
    obtain ⟨φ, -⟩ := hP (P 0)
    have := φ.map_adj (show (Pattern ((4, [], 4,
        c4) : PartitionIntoIsomorphicSubgraphsInstance)).Adj 0 1 by
      simp [Pattern, Cslib.Complexity.Karp.edgeGraph])
    simp [Graph, Cslib.Complexity.Karp.edgeGraph] at this
  exact ⟨⟨⟨by decide, by decide, 1, by decide, rfl⟩, rfl, edgeGraph_isPlanar _ (fun k => ((k : ℝ),
      0))
      (fun a _ b _ h => by simpa using congrArg Prod.fst h) List.Pairwise.nil⟩,
    by simp [partitionIntoFourCyclesPlanarDec, bitDecode_bitEncode, h]⟩

/-- The pattern must be the 4-cycle: the single edge is one copy of itself, but malformed. -/
example :
    PartitionIntoIsomorphicSubgraphsFeasible ((2, [(0, 1)], 2, [(0,
        1)]) : PartitionIntoIsomorphicSubgraphsInstance) ∧
    ¬ WellFormed ((2, [(0, 1)], 2, [(0, 1)]) : PartitionIntoIsomorphicSubgraphsInstance) := by
  refine ⟨⟨1, one_pos, fun _ => 0, fun k => ?_⟩, fun h => absurd h.2.1 (by decide)⟩
  rw [setOf_const]
  exact ⟨(SimpleGraph.induceUnivIso _).symm.toHom, (SimpleGraph.induceUnivIso _).symm.bijective⟩

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : partitionIntoFourCyclesPlanarDec [true] = false := by
  have h : bitDecode (α := PartitionIntoIsomorphicSubgraphsInstance) [true] = none := rfl
  simp [partitionIntoFourCyclesPlanarDec, h]

end MetaMathlibExt.Complexity.NPComplete.PartitionIntoFourCyclesPlanar
