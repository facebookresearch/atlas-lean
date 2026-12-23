/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license (https://www.apache.org/licenses/LICENSE-2.0), as stated in the
header of the source file.
-/

/-
Source: `src/latest/ErdosProblems/Erdos1019.lean` in plby/lean-proofs
(commit 8822f7ddef30fadbd92e1c6ab4ed897af356af5e). The source names Miklós Simonovits as the
informal author, and Codex and GPT-5.6 Sol as the formal authors, of its solution to Erdős
Problem 1019.

Changes: the `module` header, the namespace, `Erdos1019` in the source, and the module docstring.
This file has the part of the source on the bipyramid itself.
-/

module

public import Mathlib

/-!
# The bipyramid over a cycle

The bipyramid over a cycle with `l` vertices is the join of the cycle with two further vertices that
are not adjacent. For `l ≥ 3` it has `3 * l` edges (`bipyramidGraph_card_edges`), which is
`3 * (l + 2) - 6`, the largest number of edges of a planar graph on its `l + 2` vertices.
-/

@[expose] public section

open scoped SimpleGraph
open Finset

namespace MathlibExt.GraphTheory.SaturatedPlanarSubgraph

lemma edgeSet_ncard_eq_card_edgeFinset {V : Type*} (G : SimpleGraph V)
    [Fintype G.edgeSet] : G.edgeSet.ncard = #G.edgeFinset := by
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  exact (SimpleGraph.edgeFinset_card).symm

/-- The bipyramid over an `l`-cycle.  Its vertices are the equatorial vertices `Fin l` and two
apices indexed by `Bool`. -/
def bipyramidGraph (l : ℕ) : SimpleGraph (Fin l ⊕ Bool) where
  Adj u v := match u, v with
    | Sum.inl i, Sum.inl j => (SimpleGraph.cycleGraph l).Adj i j
    | Sum.inl _, Sum.inr _ => True
    | Sum.inr _, Sum.inl _ => True
    | Sum.inr _, Sum.inr _ => False
  symm := ⟨by
    intro u v h
    rcases u with i | p <;> rcases v with j | q
    · exact ((SimpleGraph.cycleGraph l).adj_comm i j).mp h
    · exact h
    · exact h
    · exact h⟩
  loopless := ⟨by
    intro u
    cases u <;> simp⟩

instance bipyramidGraph_decidableRel (l : ℕ) :
    DecidableRel (bipyramidGraph l).Adj := by
  intro u v
  rcases u with i | b <;> rcases v with j | c
  · change Decidable ((SimpleGraph.cycleGraph l).Adj i j)
    exact inferInstance
  · exact isTrue trivial
  · exact isTrue trivial
  · exact isFalse id

@[simp] lemma bipyramidGraph_adj_left_left {l : ℕ} {i j : Fin l} :
    (bipyramidGraph l).Adj (.inl i) (.inl j) ↔ (SimpleGraph.cycleGraph l).Adj i j :=
  Iff.rfl

@[simp] lemma bipyramidGraph_adj_left_right {l : ℕ} {i : Fin l} {b : Bool} :
    (bipyramidGraph l).Adj (.inl i) (.inr b) :=
  trivial

@[simp] lemma bipyramidGraph_adj_right_left {l : ℕ} {b : Bool} {i : Fin l} :
    (bipyramidGraph l).Adj (.inr b) (.inl i) :=
  trivial

@[simp] lemma not_bipyramidGraph_adj_right_right {l : ℕ} {b c : Bool} :
    ¬(bipyramidGraph l).Adj (.inr b) (.inr c) :=
  id

lemma bipyramidGraph_degree_apex {l : ℕ} (b : Bool) :
    (bipyramidGraph l).degree (Sum.inr b) = l := by
  classical
  let e : (bipyramidGraph l).neighborSet (Sum.inr b) ≃ Fin l :=
    { toFun := fun y ↦ match h : y.1 with
        | .inl i => i
        | .inr c => False.elim (by
            have hy := y.2
            rw [h] at hy
            exact hy)
      invFun := fun i ↦ ⟨Sum.inl i, by simp⟩
      left_inv := by
        intro y
        rcases y with ⟨i | c, hi⟩
        · rfl
        · exact False.elim hi
      right_inv := by intro i; rfl }
  rw [← SimpleGraph.card_neighborSet_eq_degree]
  exact (Fintype.card_congr e).trans (Fintype.card_fin l)

lemma bipyramidGraph_degree_equator {l : ℕ} (hl : 3 ≤ l) (i : Fin l) :
    (bipyramidGraph l).degree (Sum.inl i) = 4 := by
  classical
  let e : (bipyramidGraph l).neighborSet (Sum.inl i) ≃
      (SimpleGraph.cycleGraph l).neighborSet i ⊕ Bool :=
    { toFun := fun y ↦ match h : y.1 with
        | .inl j => Sum.inl ⟨j, by
            have hy := y.2
            rw [h] at hy
            exact hy⟩
        | .inr b => Sum.inr b
      invFun := fun y ↦ match y with
        | .inl j => ⟨Sum.inl j.1, j.2⟩
        | .inr b => ⟨Sum.inr b, by simp⟩
      left_inv := by
        intro y
        rcases y with ⟨j | b, hj⟩ <;> rfl
      right_inv := by
        intro y
        rcases y with j | b <;> rfl }
  have hcycle : (SimpleGraph.cycleGraph l).degree i = 2 := by
    obtain ⟨k, rfl⟩ : ∃ k, l = k + 3 := by
      exact ⟨l - 3, by omega⟩
    exact SimpleGraph.cycleGraph_degree_three_le
  rw [← SimpleGraph.card_neighborSet_eq_degree, Fintype.card_congr e,
    Fintype.card_sum, Fintype.card_bool]
  rw [SimpleGraph.card_neighborSet_eq_degree, hcycle]

lemma bipyramidGraph_card_edges {l : ℕ} (hl : 3 ≤ l) :
    #(bipyramidGraph l).edgeFinset = 3 * l := by
  classical
  have hsum := (bipyramidGraph l).sum_degrees_eq_twice_card_edges
  simp only [Fintype.sum_sum_type, bipyramidGraph_degree_equator hl,
    bipyramidGraph_degree_apex, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul] at hsum
  nlinarith

end MathlibExt.GraphTheory.SaturatedPlanarSubgraph
