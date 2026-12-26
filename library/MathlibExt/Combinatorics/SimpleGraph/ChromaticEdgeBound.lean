/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.Linarith

/-!
# Chromatic number and edge count

An optimal coloring maps the edges of a finite graph onto the edges of the complete graph on its colors.
Counting these unordered pairs gives a bound on the chromatic number in terms of the edge count.
-/

namespace SimpleGraph

variable {V : Type*} [Finite V] (G : SimpleGraph V)

/-- **Edge count forced by the chromatic number.** A finite simple graph with chromatic number
$k$ has at least $\binom{k}{2}$ edges.

Reinhard Diestel, *Graph Theory*, 6th ed., §5.2,
[proof of Proposition 5.2.1, p. 126](https://www.math.uni-hamburg.de/home/diestel/books/graph.theory/preview/Ch5.pdf#page=4). -/
public theorem choose_two_chromaticNumber_le_ncard_edgeSet :
    G.chromaticNumber.toNat.choose 2 ≤ G.edgeSet.ncard := by
  classical
  let k := G.chromaticNumber.toNat
  obtain ⟨c : G.Coloring (Fin k)⟩ := G.colorable_chromaticNumber_of_fintype
  -- The graph on the colors still needs all k colors, so it is complete.
  have htop : G.map c = ⊤ := by
    apply eq_top_of_chromaticNumber_eq_card
    apply chromaticNumber_le_card.antisymm
    simpa [k] using (ENat.natCast_toNat_le_self _).trans (chromaticNumber_mono_of_hom c.homMap)
  have hsurj : Function.Surjective c.mapEdgeSet := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | mk a b =>
      have hab : (G.map c).Adj a b := by rw [htop]; exact he
      obtain ⟨_, x, y, hxy, hx, hy⟩ := hab
      refine ⟨⟨s(x, y), hxy⟩, Subtype.ext ?_⟩
      change s(c x, c y) = s(a, b)
      rw [hx, hy]
  calc
    k.choose 2 = (⊤ : SimpleGraph (Fin k)).edgeFinset.card := by
      rw [card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
    _ = Nat.card (completeGraph (Fin k)).edgeSet := by
      rw [completeGraph_eq_top, Nat.card_eq_fintype_card, edgeFinset_card]
    _ ≤ Nat.card G.edgeSet := Nat.card_le_card_of_surjective _ hsurj
    _ = G.edgeSet.ncard := Nat.card_coe_set_eq _

/-- **Chromatic number bounded by the edge count.** For a finite simple graph $G$ with $m$ edges,
$\chi(G) \le \frac{1}{2} + \sqrt{2m + \frac{1}{4}}$.

Reinhard Diestel, *Graph Theory*, 6th ed., §5.2,
[Proposition 5.2.1, p. 126](https://www.math.uni-hamburg.de/home/diestel/books/graph.theory/preview/Ch5.pdf#page=4). -/
public theorem chromaticNumber_le_half_add_sqrt_ncard_edgeSet :
    (G.chromaticNumber.toNat : ℝ) ≤ 1 / 2 + Real.sqrt (2 * G.edgeSet.ncard + 1 / 4) := by
  have h : (G.chromaticNumber.toNat.choose 2 : ℝ) ≤ G.edgeSet.ncard := by
    exact_mod_cast G.choose_two_chromaticNumber_le_ncard_edgeSet
  rw [Nat.cast_choose_two] at h
  rw [add_comm (1 / 2 : ℝ), ← sub_le_iff_le_add]
  apply Real.le_sqrt_of_sq_le
  linarith only [h]

end SimpleGraph
