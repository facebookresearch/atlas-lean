/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.IncidenceImage
import Mathlib.Combinatorics.SimpleGraph.Sum
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Tactic.NormNum

open SimpleGraph Finset

private abbrev K (n : ℕ) := (⊤ : SimpleGraph (Fin n))

private lemma complete_not_bip {n : ℕ} (hn : 2 < n) : ¬(K n).IsBipartite := by
  intro h; have bound := h.chromaticNumber_le; rw [chromaticNumber_top, Fintype.card_fin] at bound
  exact hn.not_ge (by exact_mod_cast bound)

private lemma four_edges : Nat.card (K 4).edgeSet = 6 := by
  rw [Nat.card_eq_fintype_card, card_edgeSet, card_edgeFinset_top_eq_card_choose_two]; decide

-- In K₄ the constant demand one is feasible modulo 4 and has exactly 32
-- solutions (2 times 4²), not just the 16 suggested by the ordinary cycle surplus.
example : Nat.card {w : (K 4).edgeSet → ZMod 4 // (K 4).unsignedBoundary (ZMod 4) w = 1} = 32 := by
  have nb := complete_not_bip (by decide : 2 < 4)
  have ok := ((K 4).mem_range_unsignedBoundary_nonbipartite connected_top nb
    (1 : Fin 4 → ZMod 4)).mpr ⟨0, by decide +kernel⟩
  have count := (((K 4).unsignedBoundary_number_of_solutions connected_top _).2 ok).2 nb
  have tor : Nat.card {a : ZMod 4 // a + a = 0} = 2 := by rw [Nat.card_eq_fintype_card]; decide
  rw [four_edges, tor, Nat.card_zmod, Nat.card_fin] at count; exact count

-- The same connected board over Z/3 has one doubling-kernel element instead of two.
example : Nat.card {w : (K 4).edgeSet → ZMod 3 // (K 4).unsignedBoundary (ZMod 3) w = 1} = 9 := by
  have nb := complete_not_bip (by decide : 2 < 4)
  have ok := ((K 4).mem_range_unsignedBoundary_nonbipartite connected_top nb
    (1 : Fin 4 → ZMod 3)).mpr ⟨2, by decide +kernel⟩
  have count := (((K 4).unsignedBoundary_number_of_solutions connected_top _).2 ok).2 nb
  have tor : Nat.card {a : ZMod 3 // a + a = 0} = 1 := by rw [Nat.card_eq_fintype_card]; decide
  rw [four_edges, tor, Nat.card_zmod, Nat.card_fin] at count; exact count

-- Bipartite balance is stronger than an even ordinary total. The two endpoints
-- of P₃ both demand 1, while their common neighbor demands 0.
private def sides : (pathGraph 3).Coloring (Fin 2) := .mk (fun i => if i = 1 then 1 else 0)
  (by decide +kernel)

example : let b (i : Fin 3) : ℤ := if i = 1 then 0 else 1
    Even (∑ i, b i) ∧ ¬ ∃ x : Sym2 (Fin 3) → ℤ, ((pathGraph 3).incMatrix ℤ).mulVec x = b := by
  dsimp only; refine ⟨⟨1, by decide⟩, ?_⟩
  rw [exists_incMatrix_mulVec_iff, mem_range_unsignedBoundary_bipartite _ (by decide +kernel) sides]
  decide +kernel

-- A triangle realizes even but not odd integer total, even with zero columns
-- for nonedges present. There is no requirement that each coordinate be even.
example : (∃ x : Sym2 (Fin 3) → ℤ, ((K 3).incMatrix ℤ).mulVec x = fun i => if i = 2 then 4 else 1) ∧
    ¬ (∃ x : Sym2 (Fin 3) → ℤ, ((K 3).incMatrix ℤ).mulVec x = 1) := by
  have nb := complete_not_bip (by decide : 2 < 3)
  simp only [exists_incMatrix_mulVec_iff,
    mem_range_unsignedBoundary_nonbipartite _ connected_top nb]
  exact ⟨⟨3, by decide⟩, fun ⟨t, h⟩ => by change 3 = t + t at h; omega⟩

-- Two separate triangles each have one requested unit. The total in F₂ is
-- zero, but these two component obstructions cannot cancel one another.
private abbrev twoTri := (K 3).sum (K 3)
private instance instDecidableRelTwoTriAdj : DecidableRel twoTri.Adj := by
  intro u v; cases u <;> cases v <;> first
    | exact (inferInstance : Decidable (false = true))
    | exact (inferInstance : Decidable ((_ : Fin 3) ≠ _))
private def oddEach : Fin 3 ⊕ Fin 3 → ZMod 2 := Sum.elim (fun i => if i = 0 then 1 else 0)
  (fun i => if i = 0 then 1 else 0)

open Classical in
example : (∑ v, oddEach v) = 0 ∧ ∃ C : twoTri.ConnectedComponent,
    ¬(fun v : C => oddEach v.val) ∈ (C.toSimpleGraph.unsignedBoundary (ZMod 2)).range := by
  classical
  refine ⟨by decide +kernel, ?_⟩; by_contra! all
  have ok := (twoTri.mem_range_unsignedBoundary_iff_components oddEach).mpr all
  have column : ∀ (e : twoTri.edgeSet) (a : ZMod 2),
      (∑ i : Fin 3, if Sum.inl i ∈ e.val then a else 0) = 0 := by decide +kernel
  have reject (w : twoTri.edgeSet → ZMod 2) : twoTri.unsignedBoundary (ZMod 2) w ≠ oddEach := by
    intro eq; have evenLeft : (∑ i : Fin 3, twoTri.unsignedBoundary (ZMod 2) w (.inl i)) = 0 := by
      change ∑ i : Fin 3, ∑ e : twoTri.edgeSet, (if Sum.inl i ∈ e.val then w e else 0) = 0
      rw [sum_comm]; exact sum_eq_zero fun e _ => column e (w e)
    rw [eq] at evenLeft
    exact (by decide : (∑ i : Fin 3, oddEach (.inl i)) ≠ 0) evenLeft
  obtain ⟨w, hw⟩ := ok; exact reject w hw

-- The four-cycle instead has one free alternating weight. For the balanced
-- demand vector with all entries two, exactly four labelings work over Z/4.
example : Nat.card {w : (cycleGraph 4).edgeSet → ZMod 4 //
    (cycleGraph 4).unsignedBoundary (ZMod 4) w = fun _ => 2} = 4 := by
  let G := cycleGraph 4
  have ok : (fun _ : Fin 4 => (2 : ZMod 4)) ∈ (G.unsignedBoundary (ZMod 4)).range :=
    ⟨fun _ => 1, by decide +kernel⟩
  have count := ((G.unsignedBoundary_number_of_solutions connected_cycleGraph_add_one _).2 ok).1
    (IsBipartite.cycleGraph_of_even (by decide))
  have m : Nat.card G.edgeSet = 4 := by rw [Nat.card_eq_fintype_card]; decide +kernel
  rw [m, Nat.card_fin, Nat.card_zmod] at count; exact count
