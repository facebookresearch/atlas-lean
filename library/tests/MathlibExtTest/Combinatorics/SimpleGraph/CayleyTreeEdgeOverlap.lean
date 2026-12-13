/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.CayleyTreeEdgeOverlap
import Mathlib.Tactic.NormNum

/-! # The 256 ordered pairs of four-vertex trees -/

noncomputable section
open Finset SimpleGraph
open MathlibExt.Combinatorics.CayleyTreeEdgeOverlap
open MathlibExt.Combinatorics.SimpleGraph.MatrixTreeWanted
namespace MathlibExtTest.CayleyTreeEdgeOverlap
local notation "LabeledTree" => MathlibExt.Probability.CayleyTreeAdditiveMergers.Tree
private abbrev V := Fin 4
private def edges : Fin 16 → Finset (Sym2 V) := ![
  {s(0,1),s(0,2),s(0,3)}, {s(0,1),s(0,2),s(1,3)}, {s(0,1),s(0,2),s(2,3)},
  {s(0,1),s(0,3),s(1,2)}, {s(0,1),s(0,3),s(2,3)}, {s(0,1),s(1,2),s(1,3)},
  {s(0,1),s(1,2),s(2,3)}, {s(0,1),s(1,3),s(2,3)}, {s(0,2),s(0,3),s(1,2)},
  {s(0,2),s(0,3),s(1,3)}, {s(0,2),s(1,2),s(1,3)}, {s(0,2),s(1,2),s(2,3)},
  {s(0,2),s(1,3),s(2,3)}, {s(0,3),s(1,2),s(1,3)}, {s(0,3),s(1,2),s(2,3)},
  {s(0,3),s(1,3),s(2,3)}]
private def G (i : Fin 16) : SimpleGraph V := fromEdgeSet (edges i : Set (Sym2 V))
private lemma actual (i : Fin 16) : (G i).edgeSet = ↑(edges i) := by
  have loopless : ∀ (i : Fin 16) (u v : V), s(u,v) ∈ edges i → u ≠ v := by decide +kernel
  ext e; induction e using Sym2.inductionOn with
  | _ u v =>
    change (G i).Adj u v ↔ _; rw [G, fromEdgeSet_adj]
    exact and_iff_left_of_imp (loopless i u v)
private lemma tree (i : Fin 16) : (G i).IsTree := by
  classical
  have cross : ∀ (j : Fin 16) (s : Finset V), s.Nonempty → s ≠ univ →
      ∃ a ∈ s, ∃ b ∉ s, s(a,b) ∈ edges j := by decide +kernel
  have conn : (G i).Connected := by
    apply (G i).connected_iff_exists_forall_reachable.mpr; refine ⟨0, fun v ↦ ?_⟩
    let S := univ.filter (fun a : V ↦ (G i).Reachable 0 a)
    have mem (a) : a ∈ S ↔ (G i).Reachable 0 a := by simp [S]
    by_contra h; have ne : S ≠ univ := fun e ↦ h ((mem v).mp (e ▸ mem_univ v))
    obtain ⟨a,ha,b,hb,ab⟩ := cross i S ⟨0,(mem _).mpr (.refl _)⟩ ne
    have ed : (G i).Adj a b := by change s(a,b) ∈ (G i).edgeSet; rwa [actual]
    exact hb ((mem _).mpr (((mem _).mp ha).trans ed.reachable))
  rw [isTree_iff_connected_and_card]; refine ⟨conn, ?_⟩; rw [actual, Nat.card_eq_fintype_card]
  have three : ∀ j : Fin 16, (edges j).card = 3 := by decide +kernel
  simp [Fintype.card_coe, three]
private def tables : Fin 16 ≃ LabeledTree 4 := by
  classical
  let f (i : Fin 16) : LabeledTree 4 := ⟨G i, tree i⟩
  apply Equiv.ofBijective f; apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · intro i j eq; have h := congrArg (fun t : LabeledTree 4 ↦ t.val.edgeSet) eq
    change (G i).edgeSet = (G j).edgeSet at h; rw [actual, actual, Finset.coe_inj] at h
    exact (show ∀ i j : Fin 16, edges i = edges j → i=j by decide +kernel) i j h
  · have h := cayley_formula (n := 4) (by decide); rw [numSpanningTrees_eq_card_trees] at h
    simp only [le_top, true_and] at h; rw [← Nat.card_eq_fintype_card (α := LabeledTree 4)]
    simpa using h.symm
private lemma common (i j : Fin 16) : overlap (tables i).val (tables j).val =
    ((edges i) ∩ (edges j)).card := by
  change overlap (G i) (G j) = _
  rw [show overlap (G i) (G j) = Nat.card ((G i ⊓ G j).edgeSet) by rfl]
  have eq : (G i ⊓ G j).edgeSet = ↑(edges i ∩ edges j) := by
    rw [coe_inter, ←actual, ←actual]; ext e; induction e using Sym2.inductionOn with | _ => rfl
  rw [eq]; exact Nat.card_eq_fintype_card.trans (Fintype.card_coe _)
private def single (i : Fin 16) (k : ℕ) := (univ.filter (fun j : Fin 16 ↦
  (edges i ∩ edges j).card = k)).card
private def pair (k : ℕ) := (univ.filter (fun p : Fin 16 × Fin 16 ↦
  (edges p.1 ∩ edges p.2).card = k)).card
private lemma laws (i : Fin 16) (k : ℕ) : overlapMass (G i) k = single i k / 16 ∧
    pairMass 4 k = pair k / 256 := by
  have h := enumeration tables (tables i).val k; simp_rw [common] at h
  change overlapMass (tables i).val k = _ ∧ _
  convert h using 2 <;> norm_num [single, pair]

-- Row zero is the star at 0; row six is the path 0-1-2-3.
example : G 0 = starGraph 0 := by
  ext a b; change (s(a,b) ∈ (edges 0) ∧ a ≠ b) ↔ a ≠ b ∧ (a=0 ∨ b=0)
  exact (show ∀ a b : V, (s(a,b) ∈ edges 0 ∧ a ≠ b) ↔ a ≠ b ∧ (a=0 ∨ b=0) by decide) a b
example : single 0 0 = 0 ∧ single 0 1 = 9 ∧ single 0 2 = 6 ∧ single 0 3 = 1 ∧
    single 6 0 = 1 ∧ single 6 1 = 7 ∧ single 6 2 = 7 ∧ single 6 3 = 1 := by decide +kernel
example : pair 0 = 12 ∧ pair 1 = 120 ∧ pair 2 = 108 ∧ pair 3 = 16 := by decide +kernel
example : pairMass 4 0 = 12/256 ∧ pairMass 4 1 = 120/256 ∧ pairMass 4 2 = 108/256 ∧
    pairMass 4 3 = 16/256 := by
  simp_rw [fun k ↦ (laws 0 k).2]
  have h : pair 0 = 12 ∧ pair 1 = 120 ∧ pair 2 = 108 ∧ pair 3 = 16 := by decide +kernel
  obtain ⟨a,b,c,d⟩ := h; rw [a,b,c,d]; norm_num
example : average (fun T : LabeledTree 4 ↦ average (fun U : LabeledTree 4 ↦
    (overlap T.val U.val : ℝ))) = 3/2 := (pair_moments (n := 4) (by decide)).1.trans (by norm_num)
example : average (fun T : LabeledTree 4 ↦ average (fun U : LabeledTree 4 ↦
    ((overlap T.val U.val : ℝ) - 3/2)^2)) = 15/32 := by
  have h := (pair_moments (n := 4) (by decide)).2; norm_num at h; exact h
-- No tree can be drawn on zero labels. The empty average is zero, not a law of mass one.
example : overlapMass (⊥ : SimpleGraph (Fin 0)) 0 = 0 ∧ pairMass 0 0 = 0 := by
  classical
  let _ : IsEmpty (LabeledTree 0) := ⟨fun T ↦ Fin.elim0 (Classical.choice T.2.connected.nonempty)⟩
  have e := Equiv.equivOfIsEmpty (Fin 0) (LabeledTree 0)
  simpa using enumeration e (⊥ : SimpleGraph (Fin 0)) 0

-- The two adjacent edge indicators do not give independent Bernoulli trials. Each
-- appears in eight of the sixteen trees, but they occur together in three, not four.
example : (univ.filter fun i : Fin 16 ↦ s(0,1) ∈ edges i).card = 8 ∧
    (univ.filter fun i : Fin 16 ↦ s(0,2) ∈ edges i).card = 8 ∧
    (univ.filter fun i : Fin 16 ↦ s(0,1) ∈ edges i ∧ s(0,2) ∈ edges i).card = 3 := by
  decide +kernel

end MathlibExtTest.CayleyTreeEdgeOverlap
