/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.BipartiteSubgraphDegreeThreeTriangleFreeBipartiteSubgraphDegreeThreeTriangleFreeMemNP

/-! # Tests for BIPARTITE SUBGRAPH on triangle-free graphs of maximum degree 3 in NP

The theorem gives a polynomial-time verifier. On the `4`-cycle with bound `4` it accepts a short
certificate. It accepts no short certificate on instances that break the bound `0 < K`, the bound
`K ≤ |E|`, the degree bound or triangle-freeness, nor on the `5`-cycle with bound `5`, which is
well formed but has no bipartite subgraph with all five edges.
-/

namespace CSLibExtTest.Complexity.NPComplete.BipartiteSubgraphDegreeThreeTriangleFree

open MetaMathlibExt.Complexity.NPComplete.BipartiteSubgraphDegreeThreeTriangleFree
open MetaMathlibExt.BitstringEncoding (bitEncode bitDecode_bitEncode)

/-- The membership in NP. -/
example : bipartiteSubgraphDegreeThreeTriangleFreeDec ∈ Cslib.Complexity.NP :=
  bipartiteSubgraphDegreeThreeTriangleFree_mem_NP

theorem decide_true_of {p : Prop} (inst : Decidable p) (h : p) : @decide p inst = true := by
  cases inst with
  | isTrue _ => rfl
  | isFalse hn => exact absurd h hn

theorem decide_false_of {p : Prop} (inst : Decidable p) (h : ¬ p) : @decide p inst = false := by
  cases inst with
  | isTrue hp => exact absurd hp h
  | isFalse _ => rfl

theorem adj_iff {n : ℕ} {E : List (ℕ × ℕ)} {u v : Fin n} :
    (Cslib.Complexity.Karp.edgeGraph n E).Adj u v ↔
      u ≠ v ∧ ((u.val, v.val) ∈ E ∨ (v.val, u.val) ∈ E) :=
  Iff.rfl

/-- The `4`-cycle `0 - 1 - 2 - 3 - 0` with bound `K`. -/
abbrev squareInstance (K : ℕ) : BipartiteSubgraphDegreeThreeTriangleFreeInstance :=
  (4, [(0, 1), (1, 2), (2, 3), (3, 0)], K)

/-- No three colours from `Fin 2` are pairwise different. -/
theorem fin_two_triangle : ∀ a b d : Fin 2, a ≠ b → b ≠ d → a ≠ d → False := by decide

theorem square_bipartite :
    (Cslib.Complexity.Karp.edgeGraph 4 [(0, 1), (1, 2), (2, 3), (3, 0)]).IsBipartite := by
  have key : ∀ u v : Fin 4, (u ≠ v ∧ ((u.val, v.val) ∈ [(0, 1), (1, 2), (2, 3), (3, 0)] ∨
      (v.val, u.val) ∈ [(0, 1), (1, 2), (2, 3), (3, 0)])) → u.val % 2 ≠ v.val % 2 := by decide
  refine ⟨SimpleGraph.Coloring.mk (fun v => ⟨v.val % 2, Nat.mod_lt _ (by decide)⟩) ?_⟩
  intro u v h
  exact fun h' => key u v (adj_iff.1 h) (congrArg Fin.val h')

theorem square_wellFormed : WellFormed (squareInstance 4) := by
  refine ⟨⟨by decide, by decide⟩, fun v => ?_, ?_, by decide, by decide⟩
  · rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine Nat.le_of_lt_succ (lt_of_lt_of_le (Finset.card_lt_univ_of_notMem (x := v) ?_) (by simp))
    simp
  · intro s hs
    obtain ⟨a, b, c, hab, hac, hbc, -⟩ := SimpleGraph.is3Clique_iff.1 hs
    obtain ⟨col⟩ := square_bipartite
    exact fin_two_triangle (col a) (col b) (col c) (col.valid hab) (col.valid hbc)
      (col.valid hac)

theorem square_feasible : BipartiteSubgraphDegreeThreeTriangleFreeFeasible (squareInstance 4) :=
  ⟨[(0, 1), (1, 2), (2, 3), (3, 0)], List.Sublist.refl _, le_rfl, square_bipartite⟩

/-- The `4`-cycle with bound `4` is a yes-instance. -/
theorem square_dec :
    bipartiteSubgraphDegreeThreeTriangleFreeDec (bitEncode (squareInstance 4)) = true := by
  unfold bipartiteSubgraphDegreeThreeTriangleFreeDec
  rw [bitDecode_bitEncode]
  exact decide_true_of _ ⟨square_wellFormed, square_feasible⟩

/-- The verifier accepts a short certificate for the `4`-cycle with bound `4`. -/
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧ ∃ w : List Bool,
      w.length ≤ p.eval (bitEncode (squareInstance 4)).length ∧
        R (bitEncode (squareInstance 4), w) = true := by
  obtain ⟨p, R, hR, h⟩ := bipartiteSubgraphDegreeThreeTriangleFree_mem_NP
  exact ⟨p, R, hR, (h _).1 square_dec⟩

/-- The verifier accepts no short certificate for a no-instance. -/
theorem rejects {x : List Bool} (hx : bipartiteSubgraphDegreeThreeTriangleFreeDec x = false) :
    ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
      MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
        ∀ w : List Bool, w.length ≤ p.eval x.length → R (x, w) = false := by
  obtain ⟨p, R, hR, h⟩ := bipartiteSubgraphDegreeThreeTriangleFree_mem_NP
  refine ⟨p, R, hR, fun w hw => ?_⟩
  cases hc : R (x, w)
  · rfl
  · have := (h x).2 ⟨w, hw, hc⟩
    rw [hx] at this
    exact absurd this (by simp)

/-- The bound `0` violates `0 < K`. -/
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧ ∀ w : List Bool,
      w.length ≤ p.eval (bitEncode (squareInstance 0)).length →
        R (bitEncode (squareInstance 0), w) = false := by
  refine rejects ?_
  unfold bipartiteSubgraphDegreeThreeTriangleFreeDec
  rw [bitDecode_bitEncode]
  exact decide_false_of _ fun h => Nat.lt_irrefl 0 h.1.2.2.2.1

/-- The bound `5` violates `K ≤ |E|` on the `4`-cycle. -/
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧ ∀ w : List Bool,
      w.length ≤ p.eval (bitEncode (squareInstance 5)).length →
        R (bitEncode (squareInstance 5), w) = false := by
  refine rejects ?_
  unfold bipartiteSubgraphDegreeThreeTriangleFreeDec
  rw [bitDecode_bitEncode]
  exact decide_false_of _ fun h => absurd h.1.2.2.2.2 (by decide)

/-- The triangle with bound `1`: it has a bipartite subgraph with one edge, but it is not
triangle-free. -/
abbrev triangleInstance : BipartiteSubgraphDegreeThreeTriangleFreeInstance :=
  (3, [(0, 1), (1, 2), (0, 2)], 1)

theorem triangle_not_wellFormed : ¬ WellFormed triangleInstance := by
  intro h
  exact h.2.2.1 _ (SimpleGraph.is3Clique_iff.2 ⟨0, 1, 2, adj_iff.2 ⟨by decide, by decide⟩,
    adj_iff.2 ⟨by decide, by decide⟩, adj_iff.2 ⟨by decide, by decide⟩, rfl⟩)

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧ ∀ w : List Bool,
      w.length ≤ p.eval (bitEncode triangleInstance).length →
        R (bitEncode triangleInstance, w) = false := by
  refine rejects ?_
  unfold bipartiteSubgraphDegreeThreeTriangleFreeDec
  rw [bitDecode_bitEncode]
  exact decide_false_of _ fun h => triangle_not_wellFormed h.1

/-- The star with centre `0` and four leaves, with bound `4`: triangle-free and bipartite, but of
maximum degree `4`. -/
abbrev starInstance : BipartiteSubgraphDegreeThreeTriangleFreeInstance :=
  (5, [(0, 1), (0, 2), (0, 3), (0, 4)], 4)

theorem star_not_wellFormed : ¬ WellFormed starInstance := by
  intro h
  have key : ∀ v : Fin 5, v ∈ ({1, 2, 3, 4} : Finset (Fin 5)) → (0 : Fin 5) ≠ v ∧
      (((0 : Fin 5).val, v.val) ∈ [(0, 1), (0, 2), (0, 3), (0, 4)] ∨
        (v.val, (0 : Fin 5).val) ∈ [(0, 1), (0, 2), (0, 3), (0, 4)]) := by decide
  have h0 := h.2.1 0
  rw [← SimpleGraph.card_neighborFinset_eq_degree] at h0
  have hc := (Finset.card_le_card (s := ({1, 2, 3, 4} : Finset (Fin 5))) fun v hv => ?_).trans h0
  · have h4 : ({1, 2, 3, 4} : Finset (Fin 5)).card = 4 := by decide
    omega
  · rw [SimpleGraph.mem_neighborFinset]
    exact key v hv

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧ ∀ w : List Bool,
      w.length ≤ p.eval (bitEncode starInstance).length →
        R (bitEncode starInstance, w) = false := by
  refine rejects ?_
  unfold bipartiteSubgraphDegreeThreeTriangleFreeDec
  rw [bitDecode_bitEncode]
  exact decide_false_of _ fun h => star_not_wellFormed h.1

/-- The `5`-cycle `0 - 1 - 2 - 3 - 4 - 0` with bound `5`: well formed, but an odd cycle is not
bipartite. -/
abbrev pentagonInstance : BipartiteSubgraphDegreeThreeTriangleFreeInstance :=
  (5, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)], 5)

theorem pentagon_not_feasible :
    ¬ BipartiteSubgraphDegreeThreeTriangleFreeFeasible pentagonInstance := by
  rintro ⟨es, hsub, hlen, ⟨c⟩⟩
  have hes : es = [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)] := hsub.eq_of_length_le hlen
  subst hes
  have h01 : c 0 ≠ c 1 := c.valid (adj_iff.2 ⟨by decide, by decide⟩)
  have h12 : c 1 ≠ c 2 := c.valid (adj_iff.2 ⟨by decide, by decide⟩)
  have h23 : c 2 ≠ c 3 := c.valid (adj_iff.2 ⟨by decide, by decide⟩)
  have h34 : c 3 ≠ c 4 := c.valid (adj_iff.2 ⟨by decide, by decide⟩)
  have h40 : c 4 ≠ c 0 := c.valid (adj_iff.2 ⟨by decide, by decide⟩)
  have h02 : c 0 = c 2 := by
    by_contra h
    exact fin_two_triangle _ _ _ h01 h12 h
  have h24 : c 2 = c 4 := by
    by_contra h
    exact fin_two_triangle _ _ _ h23 h34 h
  exact h40 (h24.symm.trans h02.symm)

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧ ∀ w : List Bool,
      w.length ≤ p.eval (bitEncode pentagonInstance).length →
        R (bitEncode pentagonInstance, w) = false := by
  refine rejects ?_
  unfold bipartiteSubgraphDegreeThreeTriangleFreeDec
  rw [bitDecode_bitEncode]
  exact decide_false_of _ fun h => pentagon_not_feasible h.2

end CSLibExtTest.Complexity.NPComplete.BipartiteSubgraphDegreeThreeTriangleFree
