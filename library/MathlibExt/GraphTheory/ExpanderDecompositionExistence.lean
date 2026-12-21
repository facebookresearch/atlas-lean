/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.EndpointMapMultigraph.FiniteMultigraph
public import Mathlib.Order.Partition.Finpartition
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Existence of expander decompositions

Recursively split a poorly expanding induced subgraph. As an additive upper bound on its volume
use the number of original edge ends in the part, including both ends of a loop. If the two
children have masses $a,b$, the potential $x\lfloor\log_2 x\rfloor$ pays for the smaller mass.
The boundary sum counts each newly separated edge twice.
-/

public section

namespace EndpointMapMultigraph.FiniteMultigraph

open Finset

variable (G : FiniteMultigraph)

private abbrev bit (p : Prop) [Decidable p] : ℕ := if p then 1 else 0

private def endsIn (S : Finset G.Vertex) (e : G.Edge) :=
  bit (G.end₁ e ∈ S) + bit (G.end₂ e ∈ S)

private def mass (S : Finset G.Vertex) : ℕ := ∑ e, endsIn G S e

private theorem mass_split {B C : Finset G.Vertex} (hd : Disjoint B C) :
    mass G B + mass G C = mass G (B ∪ C) := by
  rw [mass, mass, mass, ← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  have bit_union (v : G.Vertex) : bit (v ∈ B ∪ C) = bit (v ∈ B) + bit (v ∈ C) := by
    by_cases h : v ∈ B
    · simp [bit, h, disjoint_left.mp hd h]
    · by_cases h' : v ∈ C <;> simp [bit, h, h']
  simp only [endsIn, bit_union]
  omega

private theorem mass_univ : mass G univ = 2 * Fintype.card G.Edge := by
  simp [mass, endsIn, bit, Nat.mul_comm]

private theorem volume_le_mass (S : Finset G.Vertex) : G.volume S ≤ mass G S := by
  classical
  unfold volume EndpointMapMultigraph.volume EndpointMapMultigraph.weightedDegree
  rw [sum_comm]; simp only [mass, Nat.cast_sum]
  apply sum_le_sum
  intro e _
  have hw : G.loopOnceWeight e ≤ 1 := by unfold loopOnceWeight; split <;> norm_num
  rw [← mul_sum, sum_add_distrib]
  have ind (v : G.Vertex) : (∑ x ∈ S, if v = x then (1 : ℝ) else 0) = bit (v ∈ S) := by
    simp [bit, apply_ite Nat.cast]
  rw [ind, ind, endsIn, Nat.cast_add]
  simpa using mul_le_mul_of_nonneg_right hw (by positivity :
    (0 : ℝ) ≤ (bit (G.end₁ e ∈ S) : ℝ) + (bit (G.end₂ e ∈ S) : ℝ))

private def liftSide {A : Finset G.Vertex} (S : Finset (G.induce A).Vertex) : Finset G.Vertex :=
  S.map (Function.Embedding.subtype _)

private theorem mem_lift {A : Finset G.Vertex} (S : Finset (G.induce A).Vertex) (v : ↥A) :
    v.val ∈ liftSide G S ↔ v ∈ S := by
  exact mem_map' (Function.Embedding.subtype _)

private theorem lift_subset {A : Finset G.Vertex} (S : Finset (G.induce A).Vertex) :
    liftSide G S ⊆ A := by
  exact fun _ h ↦ S.property_of_mem_map_subtype h

private theorem lift_compl {A : Finset G.Vertex} (S : Finset (G.induce A).Vertex) :
    liftSide G (univ \ S) = A \ liftSide G S := by
  change Finset ↥A at S
  change ((univ : Finset ↥A) \ S).map (Function.Embedding.subtype _) =
    A \ S.map (Function.Embedding.subtype _)
  rw [map_sdiff, univ_eq_attach A, attach_map_val]

private theorem induced_volume_le {A : Finset G.Vertex} (S : Finset (G.induce A).Vertex) :
    (G.induce A).volume S ≤ mass G (liftSide G S) := by
  classical
  apply (volume_le_mass (G.induce A) S).trans
  apply Nat.cast_le.mpr
  let f := endsIn G (liftSide G S)
  have eqn : mass (G.induce A) S = ∑ e : (G.induce A).Edge, f e.val := by
    unfold mass
    apply sum_congr rfl; intro e _
    have hx := mem_lift G S ((G.induce A).end₁ e)
    have hy := mem_lift G S ((G.induce A).end₂ e)
    change G.end₁ e.val ∈ liftSide G S ↔ _ at hx
    change G.end₂ e.val ∈ liftSide G S ↔ _ at hy
    have bit_eq {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ q) : bit p = bit q := by
      by_cases hp : p
      · simp [bit, hp, h.mp hp]
      · simp [bit, hp, mt h.mpr hp]
    exact congrArg₂ (· + ·) (bit_eq hx.symm) (bit_eq hy.symm)
  rw [eqn]
  exact (Nat.le_add_right _ _).trans_eq (Fintype.sum_subtype_add_sum_subtype
    (fun e ↦ G.end₁ e ∈ A ∧ G.end₂ e ∈ A) f)

private def between (B C : Finset G.Vertex) : Finset G.Edge :=
  univ.filter fun e ↦ (G.end₁ e ∈ B ∧ G.end₂ e ∈ C) ∨ (G.end₁ e ∈ C ∧ G.end₂ e ∈ B)

private theorem induced_boundary {A : Finset G.Vertex} (S : Finset (G.induce A).Vertex) :
    (G.induce A).cutSize S = (between G (liftSide G S) (A \ liftSide G S)).card := by
  classical
  let B := liftSide G S
  apply card_bij (fun (e : (G.induce A).Edge) _ ↦ e.val)
  · intro e he
    have h := (mem_cut _ _ _ _).mp he
    have hx := mem_lift G S ((G.induce A).end₁ e)
    have hy := mem_lift G S ((G.induce A).end₂ e)
    change G.end₁ e.val ∈ B ↔ _ at hx
    change G.end₂ e.val ∈ B ↔ _ at hy
    simp only [between, mem_filter, mem_univ, true_and, mem_sdiff]
    change (_ ∈ B ∧ _) ∨ _
    have hA := e.prop
    tauto
  · intro _ _ _ _ eqn; exact Subtype.ext eqn
  · intro e he
    have h := (mem_filter.mp he).2
    change (_ ∈ B ∧ _ ∈ A \ B) ∨ (_ ∈ A \ B ∧ _ ∈ B) at h
    simp only [mem_sdiff] at h
    have ha : G.end₁ e ∈ A ∧ G.end₂ e ∈ A := by
      rcases h with ⟨hx,hy,hnot⟩ | ⟨⟨hx,hnot⟩,hy⟩
      · exact ⟨lift_subset G S hx, hy⟩
      · exact ⟨hx, lift_subset G S hy⟩
    let z : (G.induce A).Edge := ⟨e,ha⟩
    refine ⟨z,(mem_cut _ _ _ _).mpr ?_,rfl⟩
    have hx := mem_lift G S ((G.induce A).end₁ z)
    have hy := mem_lift G S ((G.induce A).end₂ z)
    change G.end₁ e ∈ B ↔ _ at hx
    change G.end₂ e ∈ B ↔ _ at hy
    tauto

private theorem cut_split {B C : Finset G.Vertex} (hd : Disjoint B C) :
    G.cutSize B + G.cutSize C = G.cutSize (B ∪ C) + 2 * (between G B C).card := by
  classical
  have count (S : Finset G.Vertex) : G.cutSize S =
      ∑ e, bit (¬ (G.end₁ e ∈ S ↔ G.end₂ e ∈ S)) := by
    have eqn : cut G.end₁ G.end₂ S = univ.filter fun e ↦ ¬ (G.end₁ e ∈ S ↔ G.end₂ e ∈ S) := by
      ext e; simp
    rw [cutSize, eqn, card_filter]
  simp only [count, between, card_filter, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  have nd := disjoint_left.mp hd
  by_cases a : G.end₁ e ∈ B <;> by_cases b : G.end₁ e ∈ C <;>
    by_cases c : G.end₂ e ∈ B <;> by_cases d : G.end₂ e ∈ C <;> simp_all [bit]

private theorem sparse_cut {φ : ℝ} (hφ : φ ≤ 1) (h : G.conductance < φ) :
    ∃ S : Finset G.Vertex, G.IsAdmissibleCut S ∧ (G.cutSize S : ℝ) <
      φ * min (G.volume S) (G.volume (univ \ S)) := by
  classical
  let cuts := (univ : Finset (Finset G.Vertex)).filter G.IsAdmissibleCut
  let values := cuts.attach.image fun S ↦ G.cutConductance S.val (mem_filter.mp S.prop).2
  change (if hv : values.Nonempty then values.min' hv else 1) < φ at h
  split at h
  · rename_i hv
    obtain ⟨S, _, he⟩ := mem_image.mp (values.min'_mem hv)
    have had := (mem_filter.mp S.prop).2
    refine ⟨S.val, had, (div_lt_iff₀ (lt_min had.1 had.2)).mp ?_⟩
    exact he.trans_lt h
  · exact (hφ.not_gt h).elim

private theorem split_bad {φ : ℝ} (hφ : 0 < φ) (hφ' : φ ≤ 1) {A : Finset G.Vertex}
    (hbad : (G.induce A).conductance < φ) :
    ∃ B C : Finset G.Vertex, B.Nonempty ∧ C.Nonempty ∧ Disjoint B C ∧ B ∪ C = A ∧
      (G.cutSize B : ℝ) + G.cutSize C ≤
        G.cutSize A + 2 * φ * min (mass G B : ℝ) (mass G C : ℝ) := by
  classical
  obtain ⟨S, had, hcut⟩ := sparse_cut (G.induce A) hφ' hbad
  let B := liftSide G S
  let C := A \ B
  have hC : liftSide G (univ \ S) = C := lift_compl G S
  have hB := induced_volume_le G S
  have hw := induced_volume_le G (univ \ S)
  rw [hC] at hw
  have posB : 0 < (mass G B : ℝ) := had.1.trans_le hB
  have posC : 0 < (mass G C : ℝ) := had.2.trans_le hw
  have nonempty_of_mass {X : Finset G.Vertex} (hx : 0 < (mass G X : ℝ)) : X.Nonempty := by
    apply nonempty_iff_ne_empty.mpr
    rintro rfl
    simp [mass, endsIn, bit] at hx
  have hd : Disjoint B C := disjoint_sdiff_self_right
  have hu : B ∪ C = A := union_sdiff_of_subset (lift_subset G S)
  refine ⟨B, C, nonempty_of_mass posB, nonempty_of_mass posC, hd, hu, ?_⟩
  have cutle := hcut.le.trans (mul_le_mul_of_nonneg_left (min_le_min hB hw) hφ.le)
  rw [induced_boundary] at cutle
  have split := cut_split G hd
  rw [hu] at split
  have splitR : (G.cutSize B : ℝ) + G.cutSize C = G.cutSize A + 2 * ((between G B C).card : ℝ) :=
    by exact_mod_cast split
  linarith only [splitR, cutle]

private def budget (x : ℕ) := x * Nat.log 2 x

private theorem budget_split (a b : ℕ) : budget a + budget b + min a b ≤ budget (a + b) := by
  wlog hab : a ≤ b generalizing a b
  · simpa only [add_comm, min_comm] using this b a (by omega)
  rw [min_eq_left hab]
  by_cases ha : a = 0
  · simp [ha, budget]
  have double : a * 2 ≤ a + b := by omega
  have grow : Nat.log 2 a + 1 ≤ Nat.log 2 (a + b) := by
    rw [← Nat.log_mul_base (by decide : 1 < 2) ha]; exact Nat.log_mono_right double
  have mono := Nat.log_mono_right (b := 2) (show b ≤ a + b by omega)
  calc
    _ = a * (Nat.log 2 a + 1) + b * Nat.log 2 b := by simp [budget, Nat.mul_add]; omega
    _ ≤ a * Nat.log 2 (a + b) + b * Nat.log 2 (a + b) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ grow) (Nat.mul_le_mul_left _ mono)
    _ = _ := (Nat.add_mul ..).symm

private def splice {α : Type*} [DecidableEq α] {A B C : Finset α}
    (hd : Disjoint B C) (hu : B ∪ C = A) (P : Finpartition B) (Q : Finpartition C) :
    Finpartition A where
  parts := P.parts ∪ Q.parts
  supIndep := P.supIndep.union Q.supIndep (by simpa only [P.sup_parts, Q.sup_parts] using hd)
  sup_parts := by rw [sup_union, P.sup_parts, Q.sup_parts]; exact hu
  bot_notMem := fun h ↦ (mem_union.mp h).elim P.bot_notMem Q.bot_notMem

private theorem partition_piece {φ : ℝ} (hφ : 0 < φ) (hφ' : φ ≤ 1) (A : Finset G.Vertex)
    (hA : A.Nonempty) : ∃ P : Finpartition A, (∀ X ∈ P.parts, φ ≤ (G.induce X).conductance) ∧
      (∑ X ∈ P.parts, (G.cutSize X : ℝ)) ≤ G.cutSize A + 2 * φ * (budget (mass G A) : ℝ) := by
  classical
  by_cases good : φ ≤ (G.induce A).conductance
  · refine ⟨Finpartition.indiscrete hA.ne_empty, ?_, ?_⟩
    · simpa using good
    · simp only [Finpartition.indiscrete_parts, sum_singleton, le_add_iff_nonneg_right]
      positivity
  obtain ⟨B, C, hB, hC, hd, hu, cutle⟩ := split_bad G hφ hφ' (lt_of_not_ge good)
  have sz : B.card + C.card = A.card := (card_union_of_disjoint hd).symm.trans (congrArg card hu)
  obtain ⟨P, hp, hweight⟩ := partition_piece hφ hφ' B hB
  obtain ⟨Q, hq, hweight'⟩ := partition_piece hφ hφ' C hC
  refine ⟨splice hd hu P Q, ?_, ?_⟩
  · intro X hX; exact (mem_union.mp hX).elim (hp X) (hq X)
  have dis : Disjoint P.parts Q.parts := disjoint_left.mpr fun x hx hy ↦
    P.ne_bot hx (disjoint_self.mp (hd.mono (P.le hx) (Q.le hy)))
  change ∑ X ∈ P.parts ∪ Q.parts, _ ≤ _
  rw [sum_union dis]
  have pay := budget_split (mass G B) (mass G C)
  rw [mass_split G hd, hu] at pay
  have payR : (budget (mass G B) : ℝ) + budget (mass G C) + min (mass G B : ℝ) (mass G C : ℝ) ≤
      budget (mass G A) := by exact_mod_cast pay
  have allowance := mul_le_mul_of_nonneg_left payR (show 0 ≤ 2 * φ by positivity)
  linarith only [hweight, hweight', cutle, allowance]
termination_by A.card
decreasing_by all_goals have := card_pos.mpr hB; have := card_pos.mpr hC; omega

/-- **Existence of sparse expander decompositions.**
For every finite undirected multigraph with $m\ge 2$ labelled edges and every $0<\varphi<1$,
there is a partition of all vertices into nonempty parts whose ordinary induced subgraphs have
conductance at least $\varphi$. The sum of the part boundary sizes is at most
$8\varphi m\log_2 m$, counting each inter-part edge twice. Parallel edges count separately,
a self-loop contributes one to the degree, and conductance is one when no cut has positive
volume on both sides.

Source: T. Saranurak and D. Wang, *Expander Decomposition and Pruning: Faster, Stronger, and
Simpler*, [§1, Observation 1.1 and its proof, pp. 1–2](https://arxiv.org/pdf/1812.08958v2#page=2).
The observation is stated with $\log n$; its charging argument bounds crossing edges using
$\log m$. The explicit constant for the boundary sum is proved here. -/
theorem exists_expander_decomposition (hm : 2 ≤ Fintype.card G.Edge) {φ : ℝ}
    (hφ : 0 < φ) (hφ' : φ < 1) :
    ∃ P : Finpartition (univ : Finset G.Vertex),
      (∀ X ∈ P.parts, φ ≤ (G.induce X).conductance) ∧
      (∑ X ∈ P.parts, (G.cutSize X : ℝ)) ≤
        8 * φ * Fintype.card G.Edge * Real.logb 2 (Fintype.card G.Edge) := by
  classical
  obtain ⟨e⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card G.Edge by omega)
  obtain ⟨P, good, cutle⟩ := partition_piece G hφ hφ'.le univ ⟨G.end₁ e, mem_univ _⟩
  refine ⟨P, good, cutle.trans ?_⟩
  have emptyCut : G.cutSize univ = 0 := by
    suffices cut G.end₁ G.end₂ univ = ∅ by simp [cutSize, this]
    ext x; simp
  rw [emptyCut, Nat.cast_zero, zero_add, mass_univ, budget, Nat.mul_comm 2,
    Nat.log_mul_base (by decide : 1 < 2) (by omega)]
  push_cast
  have logle := Real.natLog_le_logb (Fintype.card G.Edge) 2
  norm_num only [Nat.cast_ofNat] at logle
  have one : (1 : ℝ) ≤ Real.logb 2 (Fintype.card G.Edge) := by
    calc
      1 = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
      _ ≤ _ := Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hm)
  have le : (Nat.log 2 (Fintype.card G.Edge) : ℝ) + 1 ≤ 2 * Real.logb 2 (Fintype.card G.Edge) := by
    linarith only [logle, one]
  nlinarith only [mul_le_mul_of_nonneg_left le (show 0 ≤ 4 * φ * Fintype.card G.Edge by positivity)]

end EndpointMapMultigraph.FiniteMultigraph
