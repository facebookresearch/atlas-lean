/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.MatchingExtremal
import MathlibExt.Combinatorics.ErdosProblem180Wanted
import Mathlib.Data.Fin.VecNotation
import Mathlib.Logic.Equiv.Fin.Basic

open SimpleGraph MathlibExt.Combinatorics.Matching

-- On nine vertices both constructions for k = 3 have 21 edges. The first has
-- two isolated vertices, whereas every vertex of the second has a neighbor.
private abbrev clique7 := fromRel (fun x y : Fin 9 => x < 7 ∧ y < 7)
private abbrev split3 := fromRel (fun x _ : Fin 9 => x < 3)

private lemma three {G : SimpleGraph (Fin 9)} (lo : Bool → Fin 3 → Fin 9)
    (inj : Function.Injective (fun z : Fin 3 × Bool => lo z.2 z.1))
    (hit : ∀ i, G.Adj (lo false i) (lo true i)) : 3 ≤ matchingNum G := by
  apply disjointEdgeGraph_isContained_iff.mp
  refine ⟨⟨⟨fun z => lo z.2 z.1, ?_⟩, inj⟩⟩
  rintro ⟨i, d⟩ ⟨j, b⟩ ⟨eq, ne⟩; change i = j at eq; subst j
  cases d <;> cases b <;> first | exact hit i | exact (hit i).symm | exact (ne rfl).elim

private lemma clique_num : matchingNum clique7 = 3 := by
  let ends : Bool → Fin 3 → Fin 9 := fun b => if b then ![3, 4, 5] else ![0, 1, 2]
  apply Nat.le_antisymm _ (three ends (by decide) (by decide))
  by_contra! large
  obtain ⟨f⟩ := (disjointEdgeGraph_isContained_iff.mpr large : disjointEdgeGraph 4 ⊑ clique7)
  have inside (z : Fin 4 × Bool) : (f z).val < 7 := by
    have h := f.toHom.map_adj (show (disjointEdgeGraph 4).Adj z (z.1, !z.2) from
      ⟨rfl, by cases z with | mk i d => change d ≠ !d; cases d <;> decide⟩)
    rcases (fromRel_adj .. |>.mp h).2 with h | h; exact h.1; exact h.2
  let e : (Fin 4 × Bool) ↪ Fin 7 := ⟨fun z => ⟨(f z).val, inside z⟩,
    fun x y h => f.injective (Fin.ext
      (show (f x).val = (f y).val from congrArg (Fin.val (n := 7)) h))⟩
  have := Fintype.card_le_of_embedding e; simp at this

private lemma split_num : matchingNum split3 = 3 := by
  let ends : Bool → Fin 3 → Fin 9 := fun b => if b then ![3, 4, 5] else ![0, 1, 2]
  apply Nat.le_antisymm _ (three ends (by decide) (by decide))
  by_contra! large
  obtain ⟨f⟩ := (disjointEdgeGraph_isContained_iff.mpr large : disjointEdgeGraph 4 ⊑ split3)
  have existsEnd (i : Fin 4) : ∃ d, (f (i, d)).val < 3 := by
    have h := f.toHom.map_adj (show (disjointEdgeGraph 4).Adj (i, false) (i, true) from
      ⟨rfl, Bool.false_ne_true⟩)
    rcases (fromRel_adj .. |>.mp h).2 with h | h; exact ⟨false, h⟩; exact ⟨true, h⟩
  choose d hd using existsEnd
  let e : Fin 4 ↪ Fin 3 := ⟨fun i => ⟨(f (i, d i)).val, hd i⟩, fun i j h => by
    have eq : f (i, d i) = f (j, d j) := Fin.ext (congrArg (Fin.val (n := 3)) h)
    exact congrArg Prod.fst (f.injective eq)⟩
  have := Fintype.card_le_of_embedding e; simp at this

example : clique7.edgeFinset.card = 21 ∧ split3.edgeFinset.card = 21 ∧
    matchingNum clique7 = 3 ∧ matchingNum split3 = 3 ∧ ¬Nonempty (clique7 ≃g split3) ∧
    extremalNumber 9 (disjointEdgeGraph 4) = 21 := by
  refine ⟨by decide +kernel, by decide +kernel, clique_num, split_num, ?_, ?_⟩
  · rintro ⟨iso⟩
    obtain ⟨y, hy⟩ := (by decide +kernel : ∀ x, ∃ y, split3.Adj x y) (iso 8)
    have hit := iso.symm.toHom.map_adj hy
    change clique7.Adj (iso.symm (iso 8)) (iso.symm y) at hit
    rw [iso.symm_apply_apply] at hit
    exact (by decide : ∀ y, ¬clique7.Adj 8 y) (iso.symm y) hit
  · exact extremalNumber_disjointEdgeGraph (k := 3) (by decide : 2 * 3 + 1 ≤ 9)

-- Opposite branches of the maximum, plus a pattern with more endpoints than vertices.
example : extremalNumber 6 (disjointEdgeGraph 3) = 10 ∧
    extremalNumber 7 (disjointEdgeGraph 3) = 11 ∧ extremalNumber 4 (disjointEdgeGraph 3) = 6 := by
  exact ⟨extremalNumber_disjointEdgeGraph (k := 2) (by decide : 2 * 2 + 1 ≤ 6),
    extremalNumber_disjointEdgeGraph (k := 2) (by decide : 2 * 2 + 1 ≤ 7),
    extremalNumber_disjointEdgeGraph_of_small (k := 2) (by decide : 4 ≤ 2 * 2 + 1)⟩

-- At degree sum 2k, closure can fail: adding a leaf-to-leaf edge to the claw
-- creates two disjoint edges. The strict inequality in the closure theorem matters.
private abbrev claw := fromRel (fun x _ : Fin 4 => x = 0)
example : claw.degree 1 + claw.degree 2 = 2 ∧ (disjointEdgeGraph 2).Free claw ∧
    disjointEdgeGraph 2 ⊑ claw ⊔ edge 1 2 := by
  refine ⟨by decide, ?_, ?_⟩
  · rintro ⟨f⟩
    have zero (i : Fin 2) : ∃ d, f (i, d) = 0 := by
      have hit := f.toHom.map_adj (show (disjointEdgeGraph 2).Adj (i, false) (i, true) from
        ⟨rfl, Bool.false_ne_true⟩)
      rcases (fromRel_adj .. |>.mp hit).2 with a | b; exact ⟨false, a⟩; exact ⟨true, b⟩
    obtain ⟨d, hd⟩ := zero 0; obtain ⟨b, hb⟩ := zero 1
    have bad := congrArg Prod.fst (f.injective (hd.trans hb.symm)); exact Fin.zero_ne_one bad
  · let v : Fin 2 × Bool → Fin 4 := fun z => (if z.2 then ![2, 3] else ![1, 0]) z.1
    refine ⟨⟨⟨v, ?_⟩, (by decide +kernel : Function.Injective v)⟩⟩
    intro x y h
    have same := (edge_adj (s := (1 : Fin 4)) (t := 2) (v x) (v y)).mpr
    have choice := (by decide +kernel : ∀ x y, (disjointEdgeGraph 2).Adj x y →
      claw.Adj (v x) (v y) ∨ (((v x = 1 ∧ v y = 2) ∨ (v x = 2 ∧ v y = 1)) ∧ v x ≠ v y)) x y h
    exact choice.imp_right same

-- At even order, the finite graph model in Problem 180 gives the same matching.
open MathlibExt.Combinatorics.ErdosProblem180Wanted

private def pairGraph (k : ℕ) : SimpleGraph (Fin (2 * k)) where
  Adj := (matchGraph (2 * k)).Adj
  symm := ⟨(matchGraph _).symm⟩
  loopless := ⟨(matchGraph _).loopless⟩

example (k : ℕ) : disjointEdgeGraph k ≃g pairGraph k := by
  let e : Fin k × Bool ≃ Fin (2 * k) := ((Equiv.refl (Fin k)).prodCongr finTwoEquiv.symm).trans
    (finProdFinEquiv.trans (finCongr (Nat.mul_comm k 2)))
  refine ⟨e, ?_⟩
  rintro ⟨i, a⟩ ⟨j, b⟩
  change ((e (i, a)).val / 2 = (e (j, b)).val / 2 ∧ e (i, a) ≠ e (j, b)) ↔ i = j ∧ a ≠ b
  rw [e.injective.ne_iff]
  change ((finTwoEquiv.symm a).val + 2 * i.val) / 2 =
    ((finTwoEquiv.symm b).val + 2 * j.val) / 2 ∧ (i, a) ≠ (j, b) ↔ i = j ∧ a ≠ b
  have div (c : Bool) (v : Fin k) : ((finTwoEquiv.symm c).val + 2 * v.val) / 2 = v.val := by
    have := (finTwoEquiv.symm c).isLt; omega
  rw [div, div, ← Fin.ext_iff]
  by_cases eq : i = j <;> simp [eq]
