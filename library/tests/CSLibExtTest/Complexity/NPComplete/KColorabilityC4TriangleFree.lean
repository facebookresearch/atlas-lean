/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.KColorabilityC4TriangleFree

/-!
# GRAPH K-COLORABILITY OF (C4,TRIANGLE)-FREE GRAPHS NP membership tests

The tests check that `kColorabilityC4TriangleFreeDec` accepts a 3-colorable 5-cycle, rejects a
5-cycle with 2 colors, rejects a 3-colorable triangle, rejects a 2-colorable 4-cycle, rejects an
empty graph with 0 colors and rejects an undecodable bit string; they extract the polynomial-time
verifier from `kColorabilityC4TriangleFree_mem_NP` and print its axioms.
-/

namespace CSLibExtTest.Complexity.NPComplete.KColorabilityC4TriangleFree

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.GraphColoring (GraphColoringInstance)
open MetaMathlibExt.Complexity.NPComplete.KColorabilityC4TriangleFree

private abbrev c5Edges : List (ℕ × ℕ) := [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)]

private abbrev c5Yes : GraphColoringInstance := (5, c5Edges, 3)

private abbrev c5No : GraphColoringInstance := (5, c5Edges, 2)

private def c5Adj (u v : Fin 5) : Prop :=
  u ≠ v ∧ ((u.val, v.val) ∈ c5Edges ∨ (v.val, u.val) ∈ c5Edges)

private instance instDecidableRelC5Adj : DecidableRel c5Adj := fun _ _ =>
  inferInstanceAs (Decidable (_ ∧ (_ ∨ _)))

private theorem c5_adj_iff (K : ℕ) (u v : Fin 5) :
    (MetaMathlibExt.Complexity.NPComplete.GraphColoring.Graph (5, c5Edges, K)).Adj u v ↔
      c5Adj u v := by
  simp [MetaMathlibExt.Complexity.NPComplete.GraphColoring.Graph,
    Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, c5Adj]

private theorem c5_cliqueFree (K : ℕ) :
    (MetaMathlibExt.Complexity.NPComplete.GraphColoring.Graph (5, c5Edges, K)).CliqueFree 3 := by
  intro t ht
  obtain ⟨a, b, c, hab, hac, hbc, -⟩ := SimpleGraph.is3Clique_iff.1 ht
  have h : ∀ u v w : Fin 5, ¬ (c5Adj u v ∧ c5Adj u w ∧ c5Adj v w) := by decide
  exact h a b c ⟨(c5_adj_iff K _ _).1 hab, (c5_adj_iff K _ _).1 hac, (c5_adj_iff K _ _).1 hbc⟩

private theorem c5_no_c4 (K : ℕ) :
    ¬ (SimpleGraph.cycleGraph 4).IsIndContained
        (MetaMathlibExt.Complexity.NPComplete.GraphColoring.Graph (5, c5Edges, K)) := by
  rintro ⟨emb⟩
  have h : ∀ a b c d : Fin 5,
      ¬ (c5Adj a b ∧ c5Adj b c ∧ c5Adj c d ∧ c5Adj d a ∧ a ≠ c ∧ b ≠ d) := by decide
  exact h (emb 0) (emb 1) (emb 2) (emb 3)
    ⟨(c5_adj_iff K _ _).1 (emb.map_rel_iff.2 (by decide)),
     (c5_adj_iff K _ _).1 (emb.map_rel_iff.2 (by decide)),
     (c5_adj_iff K _ _).1 (emb.map_rel_iff.2 (by decide)),
     (c5_adj_iff K _ _).1 (emb.map_rel_iff.2 (by decide)),
     fun he => by have := emb.injective he; omega,
     fun he => by have := emb.injective he; omega⟩

private theorem c5Yes_accepted : kColorabilityC4TriangleFreeDec (bitEncode c5Yes) = true := by
  classical
  simp only [kColorabilityC4TriangleFreeDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨⟨⟨?_, by decide, c5_no_c4 3⟩, c5_cliqueFree 3⟩, ?_⟩
  · simp [MetaMathlibExt.Complexity.NPComplete.GraphColoring.WellFormed]
  · let col : Fin 5 → Fin 3
      | 0 => 0
      | 1 => 1
      | 2 => 0
      | 3 => 1
      | 4 => 2
    refine ⟨SimpleGraph.Coloring.mk col ?_⟩
    intro u v huv
    have hv : ∀ a b : Fin 5, c5Adj a b → col a ≠ col b := by decide
    exact hv u v ((c5_adj_iff 3 u v).1 huv)

private theorem c5No_rejected : kColorabilityC4TriangleFreeDec (bitEncode c5No) = false := by
  classical
  simp only [kColorabilityC4TriangleFreeDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, ⟨col⟩⟩
  have h01 : col 0 ≠ col 1 := col.valid ((c5_adj_iff 2 0 1).2 (by decide))
  have h12 : col 1 ≠ col 2 := col.valid ((c5_adj_iff 2 1 2).2 (by decide))
  have h23 : col 2 ≠ col 3 := col.valid ((c5_adj_iff 2 2 3).2 (by decide))
  have h34 : col 3 ≠ col 4 := col.valid ((c5_adj_iff 2 3 4).2 (by decide))
  have h40 : col 4 ≠ col 0 := col.valid ((c5_adj_iff 2 4 0).2 (by decide))
  have hno : ∀ a0 a1 a2 a3 a4 : Fin 2,
      ¬ (a0 ≠ a1 ∧ a1 ≠ a2 ∧ a2 ≠ a3 ∧ a3 ≠ a4 ∧ a4 ≠ a0) := by decide
  exact hno (col 0) (col 1) (col 2) (col 3) (col 4) ⟨h01, h12, h23, h34, h40⟩

-- A 3-colorable triangle is rejected because it is not triangle-free.
example : kColorabilityC4TriangleFreeDec
    (bitEncode ((3, [(0, 1), (1, 2), (2, 0)], 3) : GraphColoringInstance)) = false := by
  classical
  simp only [kColorabilityC4TriangleFreeDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨⟨-, htf⟩, -⟩
  refine htf {0, 1, 2} (SimpleGraph.is3Clique_triple_iff.2 ⟨?_, ?_, ?_⟩) <;>
    simp [MetaMathlibExt.Complexity.NPComplete.GraphColoring.Graph,
      Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]

-- A 2-colorable 4-cycle is rejected because it contains an induced C4.
example : kColorabilityC4TriangleFreeDec
    (bitEncode ((4, [(0, 1), (1, 2), (2, 3), (3, 0)], 2) : GraphColoringInstance)) = false := by
  classical
  simp only [kColorabilityC4TriangleFreeDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨⟨⟨-, -, hnc4⟩, -⟩, -⟩
  refine hnc4 ⟨⟨⟨id, Function.injective_id⟩, fun {x y} => ?_⟩⟩
  have h : ∀ u v : Fin 4,
      (u ≠ v ∧ ((u.val, v.val) ∈ [(0, 1), (1, 2), (2, 3), (3, 0)] ∨
        (v.val, u.val) ∈ [(0, 1), (1, 2), (2, 3), (3, 0)])) ↔
        (SimpleGraph.cycleGraph 4).Adj u v := by decide
  simpa [MetaMathlibExt.Complexity.NPComplete.GraphColoring.Graph,
    Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj] using h x y

-- An empty graph with K = 0 is rejected because well-formedness requires 0 < K.
example : kColorabilityC4TriangleFreeDec
    (bitEncode ((0, [], 0) : GraphColoringInstance)) = false := by
  classical
  simp [kColorabilityC4TriangleFreeDec, WellFormed,
    MetaMathlibExt.Complexity.NPComplete.ChromaticNumberHFreeGraphs.WellFormed]

-- An undecodable bit string is rejected.
example : kColorabilityC4TriangleFreeDec [true] = false := by
  have hd : bitDecode (α := GraphColoringInstance) [true] = none := rfl
  simp [kColorabilityC4TriangleFreeDec, hd]

-- The polynomial-time verifier from `kColorabilityC4TriangleFree_mem_NP` accepts `c5Yes` and
-- rejects `c5No`.
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode c5Yes).length ∧
      R (bitEncode c5Yes, w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode c5No).length →
      R (bitEncode c5No, w) = false) := by
  obtain ⟨p, R, hR, h⟩ := kColorabilityC4TriangleFree_mem_NP
  refine ⟨p, R, hR, (h _).mp c5Yes_accepted, fun w hw => ?_⟩
  cases hr : R (bitEncode c5No, w) with
  | false => rfl
  | true =>
    have ha := (h _).mpr ⟨w, hw, hr⟩
    rw [c5No_rejected] at ha
    contradiction

#print axioms kColorabilityC4TriangleFree_mem_NP

end CSLibExtTest.Complexity.NPComplete.KColorabilityC4TriangleFree
