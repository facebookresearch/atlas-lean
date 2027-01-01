/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import CSLibExt.Computability.Complexity.Karp.Color
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.Karp.CliqueComplete
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Iteration
import MathlibExt.Combinatorics.SimpleGraph.PathwidthLayout
import Mathlib.Data.Finset.Sum
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Choose
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Tauto
public import CSLibExt.Complexity.NPComplete.PathwidthDefs

/-!
# A polynomial-time reduction from SAT to pathwidth on chordal graphs

`satDec_polyManyOneRed_pathwidthChordalGraphs` composes the SAT-to-CLIQUE reduction with a
polynomial-time construction of a chordal graph. A bag containing the central clique splits the
attached cliques into two groups. The sizes of their combined neighborhoods encode the clique
condition in the input graph.
-/

namespace MetaMathlibExt.Complexity.NPComplete.PathwidthChordalGraphs

@[expose] public section

/-- Well-formedness of an instance: the edge list describes a simple graph on `Fin n` (no
duplicate edges in either orientation, no self-loops, endpoints in range), the graph is chordal
(no induced cycle of length at least `4`), and `0 < K`. -/
def WellFormed (i : PathwidthChordalGraphsInstance) : Prop :=
  (i.2.1.Nodup ∧ ∀ e ∈ i.2.1, e.1 < i.1 ∧ e.2 < i.1 ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ i.2.1) ∧
    (∀ k, 4 ≤ k → ¬ (SimpleGraph.cycleGraph k).IsIndContained (Graph i)) ∧ 0 < i.2.2

open Classical in
/-- PATHWIDTH OF CHORDAL GRAPHS as a decision problem over bitstrings. -/
noncomputable def pathwidthChordalGraphsDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := PathwidthChordalGraphsInstance) x with
  | some i => decide (WellFormed i ∧ PathwidthChordalGraphsFeasible i)
  | none => false

end

open Finset SimpleGraph

section

variable {C J : Type}
variable (N : J → Finset C) (w : ℕ)

abbrev Vertex := C ⊕ (J × Fin w)

/-- An attachment is a clique of size `w` joined to its neighborhood in the central clique. -/
def attachedGraph : SimpleGraph (Vertex (C := C) (J := J) w) where
  Adj
    | .inl a, .inl b => a ≠ b
    | .inl a, .inr b => a ∈ N b.1
    | .inr a, .inl b => b ∈ N a.1
    | .inr a, .inr b => a.1 = b.1 ∧ a.2 ≠ b.2
  symm := ⟨by rintro (a | a) (b | b) <;> simp [eq_comm]⟩
  loopless := ⟨by rintro (a | a) <;> simp⟩

/-- The full clique associated with one attachment, including its central neighbors. -/
def attachment (j : J) : Finset (Vertex (C := C) (J := J) w) :=
  (N j).disjSum ({j} ×ˢ univ)

theorem attachment_clique (j : J) : (attachedGraph N w).IsClique (attachment N w j) := by
  have item (p : J × Fin w) (hp : Sum.inr p ∈ attachment N w j) : p.1 = j := by
    have hh := mem_product.mp (inr_mem_disjSum.mp hp)
    exact mem_singleton.mp hh.1
  rintro (a | a) ha (b | b) hb hab
  · exact fun h => hab (congrArg Sum.inl h)
  · change a ∈ N b.1
    rw [item b hb]
    exact inl_mem_disjSum.mp ha
  · change b ∈ N a.1
    rw [item a ha]
    exact inl_mem_disjSum.mp hb
  · have eq := (item a ha).trans (item b hb).symm
    exact ⟨eq, fun h => hab (congrArg Sum.inr (Prod.ext eq h))⟩

/-- Every nonempty clique is contained in one bag of a path decomposition. -/
theorem clique_bag {V : Type} {G : SimpleGraph V} {r : ℕ} {X : Fin r → Finset V}
    (hX : G.IsPathDecomposition X) {Q : Finset V} (hne : Q.Nonempty)
    (hq : G.IsClique Q) : ∃ t, Q ⊆ X t := by
  classical
  let start (v : V) : Fin r :=
    (univ.filter (fun t => v ∈ X t)).min'
      (let ⟨t, ht⟩ := hX.1 v; ⟨t, mem_filter.mpr ⟨mem_univ _, ht⟩⟩)
  have hs (v : V) : v ∈ X (start v) := by
    have hm : start v ∈ univ.filter (fun t => v ∈ X t) := min'_mem _ _
    exact (mem_filter.mp hm).2
  have hmin (v : V) (t : Fin r) (ht : v ∈ X t) : start v ≤ t :=
    min'_le (univ.filter (fun i : Fin r => v ∈ X i)) t (mem_filter.mpr ⟨mem_univ _, ht⟩)
  obtain ⟨v, hv, hmax⟩ := exists_max_image Q start hne
  refine ⟨start v, fun u hu => ?_⟩
  by_cases h : u = v
  · simpa [h] using hs v
  obtain ⟨t, hut, hvt⟩ := hX.2.1 u v (hq hu hv h)
  exact hX.2.2 u _ _ _ (hmax u hu) (hmin v t hvt) (hs u) hut

variable [DecidableEq C]

/-- The union of the central neighborhoods of a group of attachments. -/
def neighbors (S : Finset J) : Finset C := S.biUnion N

theorem union_fits {r B : ℕ} {X : Fin r → Finset (Vertex (C := C) (J := J) w)}
    (hX : (attachedGraph N w).IsPathDecomposition X)
    (hB : ∀ t, (X t).card ≤ w + B)
    (center : Fin r) (hc : ∀ a, Sum.inl a ∈ X center)
    (time : J → Fin r) (ht : ∀ j, attachment N w j ⊆ X (time j))
    (S : Finset J) (left : Bool)
    (hside : ∀ j ∈ S, if left then time j ≤ center else center ≤ time j) :
    (neighbors N S).card ≤ B := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp [neighbors]
  have chooseTime : ∃ j ∈ S, ∀ i ∈ S,
      if left then time i ≤ time j else time j ≤ time i := by
    cases left
    · simpa using exists_min_image S time hS
    · simpa using exists_max_image S time hS
  obtain ⟨j, hj, hclose⟩ := chooseTime
  let Y : Finset (Vertex (C := C) (J := J) w) :=
    (neighbors N S).disjSum ({j} ×ˢ univ)
  have hsub : Y ⊆ X (time j) := by
    rintro (a | p) hp
    · obtain ⟨i, hi, hai⟩ := mem_biUnion.mp (inl_mem_disjSum.mp hp)
      have ha := ht i (show Sum.inl a ∈ attachment N w i by simpa [attachment] using hai)
      have h₁ := hclose i hi
      have h₂ := hside j hj
      cases left
      · exact hX.2.2 _ _ _ _ h₂ h₁ (hc a) ha
      · exact hX.2.2 _ _ _ _ h₁ h₂ ha (hc a)
    · exact ht j (by simpa [Y, attachment] using hp)
  have hcard := (card_le_card hsub).trans (hB (time j))
  simp [Y] at hcard
  omega

variable [Fintype J] [DecidableEq J]

theorem split_of_decomposition [Finite C] [Nonempty C] {r B : ℕ} (hw : 0 < w)
    {X : Fin r → Finset (Vertex (C := C) (J := J) w)}
    (hX : (attachedGraph N w).IsPathDecomposition X) (hB : ∀ t, (X t).card ≤ w + B) :
    ∃ S : Finset J, (neighbors N S).card ≤ B ∧ (neighbors N Sᶜ).card ≤ B := by
  classical
  let := Fintype.ofFinite C
  let Q : Finset (Vertex (C := C) (J := J) w) := univ.disjSum ∅
  have hq : (attachedGraph N w).IsClique Q := by
    rintro (a | a) ha (b | b) hb hab <;> simp [Q] at ha hb
    exact fun eq => hab (congrArg Sum.inl eq)
  have hne : Q.Nonempty := ⟨Sum.inl (Classical.arbitrary C), by simp [Q]⟩
  obtain ⟨center, hc⟩ := clique_bag hX hne hq
  have ha (j : J) : (attachment N w j).Nonempty :=
    ⟨Sum.inr (j, ⟨0, hw⟩), by simp [attachment]⟩
  choose time ht using fun j => clique_bag hX (ha j) (attachment_clique N w j)
  let S := univ.filter fun j => time j ≤ center
  refine ⟨S, union_fits N w hX hB center (fun a => hc (by simp [Q])) time ht S true ?_,
    union_fits N w hX hB center (fun a => hc (by simp [Q])) time ht Sᶜ false ?_⟩
  · simp [S]
  · intro j hj
    exact (lt_of_not_ge (by simpa [S] using hj)).le

/-- A partition of the attachments gives a path decomposition by listing the attachments on
each side, with a bag containing the central clique between the two lists. -/
theorem decomposition_of_split [Fintype C] {B : ℕ} (hC : Fintype.card C ≤ w + B) (S : Finset J)
    (hL : (neighbors N S).card ≤ B) (hR : (neighbors N Sᶜ).card ≤ B) :
    ∃ r, ∃ X : Fin r → Finset (Vertex (C := C) (J := J) w),
      (attachedGraph N w).IsPathDecomposition X ∧ ∀ t, (X t).card ≤ w + B := by
  classical
  let m := Fintype.card J
  let e : J ≃ Fin m := Fintype.equivFin J
  let r := 2 * m + 1
  let center : Fin r := ⟨m, by dsimp [r]; omega⟩
  let time (j : J) : Fin r :=
    ⟨if j ∈ S then (e j).val else m + 1 + (e j).val, by
      have := (e j).isLt
      dsimp [r]
      split <;> omega⟩
  have tleft (j : J) (h : j ∈ S) : time j < center := by
    simp [time, center, h]
  have tright (j : J) (h : j ∉ S) : center < time j := by
    change m < (if j ∈ S then (e j).val else m + 1 + (e j).val)
    simp only [ite_eq_right h]
    omega
  have ti : Function.Injective time := by
    intro i j eq
    have he := congrArg Fin.val eq
    change (if i ∈ S then (e i).val else m + 1 + (e i).val) =
      (if j ∈ S then (e j).val else m + 1 + (e j).val) at he
    have hi := (e i).isLt
    have hj := (e j).isLt
    apply e.injective
    apply Fin.ext
    split at he <;> split at he <;> omega
  let base (t : Fin r) :=
    if t < center then neighbors N S else if center < t then neighbors N Sᶜ else univ
  let active (t : Fin r) := univ.filter fun j => time j = t
  let X (t : Fin r) : Finset (Vertex (C := C) (J := J) w) :=
    (base t).disjSum (active t ×ˢ univ)
  have at_center : base center = univ := by simp [base]
  have at_time (j : J) : attachment N w j ⊆ X (time j) := by
    rintro (a | p) h
    · have ha : a ∈ N j := by simpa [attachment] using h
      have hmem (T : Finset J) (hj : j ∈ T) : a ∈ neighbors N T :=
        mem_biUnion.mpr ⟨j, hj, ha⟩
      rw [show Sum.inl a ∈ X (time j) ↔ a ∈ base (time j) by simp [X]]
      by_cases hj : j ∈ S
      · simpa [base, tleft j hj] using hmem S hj
      · have hr := tright j hj
        simpa [base, hr, not_lt_of_gt hr] using hmem Sᶜ (by simpa)
    · rcases p with ⟨i, p⟩
      have hp : i = j := by
        simpa only [attachment, inr_mem_disjSum, mem_product, mem_singleton, mem_univ,
          and_true] using h
      simp [X, active, hp]
  refine ⟨r, X, ?_, ?_⟩
  · change (∀ v, ∃ t, v ∈ X t) ∧ _
    refine ⟨?_, ?_, ?_⟩
    · rintro (a | ⟨j, p⟩)
      · exact ⟨center, by simp [X, at_center]⟩
      · exact ⟨time j, by simp [X, active]⟩
    · rintro (a | a) (b | b) hadj
      · exact ⟨center, by simp [X, at_center]⟩
      · exact ⟨time b.1, at_time b.1 (inl_mem_disjSum.mpr hadj), by simp [X, active]⟩
      · exact ⟨time a.1, by simp [X, active], at_time a.1 (inl_mem_disjSum.mpr hadj)⟩
      · obtain ⟨hj, _⟩ := hadj
        exact ⟨time a.1, by simp [X, active], by simp [X, active, ← hj]⟩
    · rintro (a | p) i j k hij hjk hi hk
      · simp only [X, inl_mem_disjSum] at hi hk ⊢
        by_cases h : j < center
        · simpa [base, h] using (show a ∈ neighbors N S from by
            simpa [base, hij.trans_lt h] using hi)
        by_cases h' : center < j
        · have hk' := h'.trans_le hjk
          simpa [base, h, h'] using (show a ∈ neighbors N Sᶜ from by
            simpa [base, not_lt_of_gt hk', hk'] using hk)
        simp [base, h, h']
      · simp only [X, active, inr_mem_disjSum, mem_product, mem_filter, mem_univ, true_and,
          and_true] at hi hk ⊢
        exact (hi.trans_le hij).antisymm (hk.symm ▸ hjk)
  · intro t
    have hactive : (active t).card ≤ 1 := by
      rw [card_le_one]
      intro i hi j hj
      exact ti ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
    have hcard : (X t).card ≤ (base t).card + w := by
      simpa [X] using Nat.add_le_add_left (Nat.mul_le_mul_right w hactive) (base t).card
    by_cases ht : t = center
    · have hn : active center = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro j hj
        have eq := (mem_filter.mp hj).2
        by_cases h : j ∈ S
        · exact (tleft j h).ne eq
        · exact (tright j h).ne eq.symm
      simpa [ht, X, at_center, hn] using hC
    have hb : (base t).card ≤ B := by
      rcases lt_or_gt_of_ne ht with h | h
      · simpa [base, h] using hL
      · simpa [base, h, not_lt_of_gt h] using hR
    omega

omit [DecidableEq C] [Fintype J] [DecidableEq J] in
theorem attachedGraph_chordal {k : ℕ} (hk : 4 ≤ k) :
    ¬(cycleGraph k).IsIndContained (attachedGraph N w) := by
  have : NeZero k := ⟨by omega⟩
  have two_ne_zero : (2 : Fin k) ≠ 0 := by
    intro h
    have := congrArg Fin.val h
    simp [Nat.mod_eq_of_lt (by omega : 2 < k)] at this
  have two_ne_one : (2 : Fin k) ≠ 1 := by
    intro h
    have := congrArg Fin.val h
    simp [Nat.mod_eq_of_lt (by omega : 2 < k), Nat.mod_eq_of_lt (by omega : 1 < k)] at this
  have three_ne_zero : (2 : Fin k) + 1 ≠ 0 := by
    intro h
    have hh := congrArg Fin.val h
    simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 3 < k),
      Nat.mod_eq_of_lt (by omega : 2 < k), Nat.mod_eq_of_lt (by omega : 1 < k)] at hh
  have one_plus_one : (1 : Fin k) + 1 = 2 := by
    apply Fin.ext
    simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 2 < k),
      Nat.mod_eq_of_lt (by omega : 1 < k)]
  rintro ⟨f⟩
  have step (i : Fin k) : (cycleGraph k).Adj i (i + 1) := by
    obtain ⟨d, rfl⟩ : ∃ d, k = d + 3 := ⟨k - 3, by omega⟩
    rw [cycleGraph_adj]
    exact Or.inr (by simp)
  have nonedge (i : Fin k) : ¬(cycleGraph k).Adj i (i + 2) := by
    obtain ⟨d, rfl⟩ : ∃ d, k = d + 3 := ⟨k - 3, by omega⟩
    rw [cycleGraph_adj]
    intro h
    rcases h with h | h
    · apply three_ne_zero
      apply add_left_cancel (a := i)
      rw [add_zero, ← add_assoc]
      simpa only [add_comm (i + 2)] using (sub_eq_iff_eq_add.mp h).symm
    · exact two_ne_one (by simpa using h)
  have distinct (i : Fin k) : f i ≠ f (i + 2) := by
    intro h
    apply two_ne_zero
    apply add_left_cancel (a := i)
    simpa using (f.injective h).symm
  have chord (i : Fin k) (h : (attachedGraph N w).Adj (f i) (f (i + 2))) : False :=
    nonedge i (f.map_rel_iff.mp h)
  by_cases h : ∃ i p, f i = Sum.inr p
  · obtain ⟨i, p, hp⟩ := h
    let t := i - 1
    have ht : t + 1 = i := sub_add_cancel _ _
    have ht' : t + 2 = i + 1 := by rw [← one_plus_one, ← add_assoc, ht]
    have h₁ := f.map_rel_iff.mpr (step t)
    have h₂ := f.map_rel_iff.mpr (step i)
    have hne := distinct t
    rw [ht, hp] at h₁
    rw [hp] at h₂
    rw [ht'] at hne
    apply chord t
    rw [ht']
    cases ha : f t with
    | inl a =>
      cases hb : f (i + 1) with
      | inl b => exact fun e => hne (ha.trans ((congrArg Sum.inl e).trans hb.symm))
      | inr b =>
        rw [ha] at h₁
        rw [hb] at h₂
        change a ∈ N p.1 at h₁
        change p.1 = b.1 ∧ p.2 ≠ b.2 at h₂
        change a ∈ N b.1
        exact h₂.1 ▸ h₁
    | inr a =>
      cases hb : f (i + 1) with
      | inl b =>
        rw [ha] at h₁
        rw [hb] at h₂
        change a.1 = p.1 ∧ a.2 ≠ p.2 at h₁
        change b ∈ N p.1 at h₂
        change b ∈ N a.1
        exact h₁.1.symm ▸ h₂
      | inr b =>
        rw [ha] at h₁
        rw [hb] at h₂
        have he : a.1 = b.1 := (show a.1 = p.1 from h₁.1).trans h₂.1
        exact ⟨he, fun eq => hne (ha.trans ((congrArg Sum.inr (Prod.ext he eq)).trans hb.symm))⟩
  · have hin (i : Fin k) : ∃ a, f i = Sum.inl a := by
      cases e : f i with
      | inl a => exact ⟨a, rfl⟩
      | inr p => exact (h ⟨i, p, e⟩).elim
    obtain ⟨a, ha⟩ := hin 0
    obtain ⟨b, hb⟩ := hin (0 + 2)
    apply chord 0
    rw [ha, hb]
    exact fun eq => distinct 0 (ha.trans ((congrArg Sum.inl eq).trans hb.symm))

end

section

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

/-- The two rows for adjacent vertices share the token indexed by their increasing pair. -/
def token (p : Fin n × Fin n) : Fin n × Fin n :=
  if p.2 < p.1 ∧ G.Adj p.1 p.2 then p.swap else p

def tokens (S : Finset (Fin n)) : Finset (Fin n × Fin n) :=
  (S ×ˢ univ).image (token G)

def descendingPairs (S : Finset (Fin n)) : Finset (Fin n × Fin n) :=
  (S ×ˢ S).filter fun p => p.2 < p.1

theorem descendingPairs_card (S : Finset (Fin n)) :
    (descendingPairs S).card = S.card.choose 2 := by
  rw [← card_powersetCard]
  refine card_bij (fun p _ => {p.1, p.2}) ?_ ?_ ?_
  · intro p hp
    obtain ⟨⟨h₁, h₂⟩, hl⟩ := show (p.1 ∈ S ∧ p.2 ∈ S) ∧ p.2 < p.1 from
      by simpa [descendingPairs] using hp
    exact mem_powersetCard.mpr ⟨by
      intro a ha
      rcases (show a = p.1 ∨ a = p.2 by simpa using ha) with rfl | rfl
      · exact h₁
      · exact h₂, by simp [hl.ne']⟩
  · intro p hp q hq eq
    have pm : p.2 < p.1 := (mem_filter.mp hp).2
    have qm : q.2 < q.1 := (mem_filter.mp hq).2
    have h₁ : p.1 = q.1 ∨ p.1 = q.2 := by
      have : p.1 ∈ ({q.1, q.2} : Finset (Fin n)) := by rw [← eq]; simp
      simpa using this
    have h₂ : p.2 = q.1 ∨ p.2 = q.2 := by
      have : p.2 ∈ ({q.1, q.2} : Finset (Fin n)) := by rw [← eq]; simp
      simpa using this
    rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
    · exact (pm.ne (h₂.trans h₁.symm)).elim
    · exact Prod.ext h₁ h₂
    · rw [h₁, h₂] at pm
      exact ((not_lt_of_ge qm.le) pm).elim
    · exact (pm.ne (h₂.trans h₁.symm)).elim
  · intro s hs
    obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hs
    obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp hcard
    have ha := hsub (show a ∈ ({a, b} : Finset (Fin n)) by simp)
    have hb := hsub (show b ∈ ({a, b} : Finset (Fin n)) by simp)
    rcases lt_or_gt_of_ne hab with h | h
    · exact ⟨(b, a), by simp [descendingPairs, ha, hb, h], by rw [pair_comm]⟩
    · exact ⟨(a, b), by simp [descendingPairs, ha, hb, h], rfl⟩

/-- One ordered token is shared for each edge internal to a set of rows. -/
theorem tokens_card (S : Finset (Fin n)) :
    (tokens G S).card + ((descendingPairs S).filter fun p => G.Adj p.1 p.2).card =
      S.card * n := by
  let rows := S ×ˢ (univ : Finset (Fin n))
  let keep (p : Fin n × Fin n) := ¬(p.2 ∈ S ∧ p.2 < p.1 ∧ G.Adj p.1 p.2)
  have keep_swap {p : Fin n × Fin n} (h : p.2 < p.1) : keep p.swap :=
    fun hp => (lt_asymm h hp.2.1)
  have himage : tokens G S = (rows.filter keep).image (token G) := by
    ext t
    constructor
    · intro ht
      obtain ⟨p, hp, rfl⟩ := mem_image.mp ht
      by_cases h : keep p
      · exact mem_image.mpr ⟨p, mem_filter.mpr ⟨hp, h⟩, rfl⟩
      have ho : p.2 ∈ S ∧ p.2 < p.1 ∧ G.Adj p.1 p.2 := not_not.mp h
      refine mem_image.mpr ⟨p.swap, mem_filter.mpr ⟨by simpa [rows] using ho.1,
        keep_swap ho.2.1⟩, ?_⟩
      simp [token, ho.2, not_lt_of_gt ho.2.1]
    · exact fun ht => mem_image.mpr (by
        obtain ⟨p, hp, he⟩ := mem_image.mp ht
        exact ⟨p, (mem_filter.mp hp).1, he⟩)
  have hinj : Set.InjOn (token G) ↑(rows.filter keep) := by
    intro p hp q hq he
    obtain ⟨hp, hpk⟩ := mem_filter.mp hp
    obtain ⟨hq, hqk⟩ := mem_filter.mp hq
    have hp₁ : p.1 ∈ S := (mem_product.mp hp).1
    have hq₁ : q.1 ∈ S := (mem_product.mp hq).1
    simp only [token] at he
    split at he <;> split at he
    · simpa using congrArg Prod.swap he
    · next h h' =>
        have eq : p.2 = q.1 := congrArg Prod.fst he
        have hp₂ : p.2 ∈ S := eq.symm ▸ hq₁
        exact (hpk ⟨hp₂, h.1, h.2⟩).elim
    · next h h' =>
        have eq : p.1 = q.2 := congrArg Prod.fst he
        have hq₂ : q.2 ∈ S := eq ▸ hp₁
        exact (hqk ⟨hq₂, h'.1, h'.2⟩).elim
    · exact he
  have hremove : rows.filter (fun p => ¬keep p) =
      (descendingPairs S).filter (fun p => G.Adj p.1 p.2) := by
    ext p
    simp only [rows, keep, not_not, descendingPairs, mem_filter, mem_product, mem_univ,
      and_true]
    tauto
  rw [himage, card_image_of_injOn hinj, ← hremove, card_filter_add_card_filter_not]
  simp [rows]

theorem tokens_fit_iff {k : ℕ} {S : Finset (Fin n)} (hk : S.card = k) :
    (tokens G S).card + k.choose 2 ≤ k * n ↔ G.IsClique S := by
  have hn := tokens_card G S
  rw [hk] at hn
  have eq : (descendingPairs S).card = k.choose 2 := by rw [descendingPairs_card, hk]
  constructor
  · intro h a ha b hb hne
    have hsub : descendingPairs S ⊆ (descendingPairs S).filter (fun p => G.Adj p.1 p.2) :=
      (eq_of_subset_of_card_le (filter_subset _ _) (by omega)).ge
    change a ∈ S at ha
    change b ∈ S at hb
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · apply Adj.symm
      exact (mem_filter.mp (hsub (show (b, a) ∈ descendingPairs S by
        simp [descendingPairs, ha, hb, hlt]))).2
    · exact (mem_filter.mp (hsub (show (a, b) ∈ descendingPairs S by
        simp [descendingPairs, ha, hb, hgt]))).2
  · intro hc
    have eq' : (descendingPairs S).filter (fun p => G.Adj p.1 p.2) = descendingPairs S := by
      apply filter_eq_self.mpr
      intro p hp
      obtain ⟨⟨ha, hb⟩, hlt⟩ : (p.1 ∈ S ∧ p.2 ∈ S) ∧ p.2 < p.1 := by
        simpa [descendingPairs] using hp
      exact hc ha hb hlt.ne'
    rw [eq', eq] at hn
    exact hn.le

abbrev LeftCenter (n k : ℕ) := (Fin n × Fin n) ⊕ Fin (n * k + k + 1)
abbrev RightCenter (n m : ℕ) := Fin n ⊕ Fin (n * n + m + 1)
abbrev Center (n k m : ℕ) := LeftCenter n k ⊕ RightCenter n m
abbrev Item (n : ℕ) := Bool ⊕ Fin n

def leftAnchor : Item n := Sum.inl false
def rightAnchor : Item n := Sum.inl true

/-- The two anchors cover opposite halves of the center. Each other item has one private
vertex in the right half and its row of tokens in the left half. -/
def itemNeighbors (k m : ℕ) : Item n → Finset (Center n k m)
  | .inl false => univ.disjSum ∅
  | .inl true => (∅ : Finset (LeftCenter n k)).disjSum univ
  | .inr v => ((tokens G {v}).disjSum ∅).disjSum (({v} : Finset (Fin n)).disjSum ∅)

def chosen (S : Finset (Item n)) : Finset (Fin n) :=
  univ.filter fun v => Sum.inr v ∈ S

theorem chosen_compl (S : Finset (Item n)) : chosen Sᶜ = (chosen S)ᶜ := by
  ext v
  simp [chosen]

theorem token_mem {S : Finset (Fin n)} {p : Fin n × Fin n} :
    p ∈ tokens G S ↔ ∃ v ∈ S, p ∈ tokens G {v} := by
  simp only [tokens, mem_image, mem_product, mem_univ, and_true, mem_singleton]
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨q.1, hq, q, rfl, rfl⟩
  · rintro ⟨v, hv, q, hq, rfl⟩
    exact ⟨q, hq.symm ▸ hv, rfl⟩

theorem left_union (k m : ℕ) {S : Finset (Item n)}
    (hL : leftAnchor ∈ S) (hR : rightAnchor ∉ S) :
    neighbors (itemNeighbors G k m) S = univ.disjSum ((chosen S).disjSum ∅) := by
  ext x
  simp only [neighbors, mem_biUnion]
  rcases x with x | (v | x)
  · simp only [inl_mem_disjSum, mem_univ, iff_true]
    exact ⟨leftAnchor, hL, by simp [leftAnchor, itemNeighbors]⟩
  · simp only [inr_mem_disjSum, inl_mem_disjSum, chosen, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨(b | u), hb, hv⟩
      · cases b
        · simp [itemNeighbors] at hv
        · exact (hR hb).elim
      · have eq : v = u := by simpa [itemNeighbors] using hv
        simpa [eq] using hb
    · exact fun hv => ⟨Sum.inr v, hv, by simp [itemNeighbors]⟩
  · simp only [inr_mem_disjSum, notMem_empty, iff_false]
    rintro ⟨(b | u), hb, hv⟩
    · cases b
      · simp [itemNeighbors] at hv
      · exact hR hb
    · simp [itemNeighbors] at hv

theorem right_union (k m : ℕ) {S : Finset (Item n)}
    (hL : leftAnchor ∉ S) (hR : rightAnchor ∈ S) :
    neighbors (itemNeighbors G k m) S = ((tokens G (chosen S)).disjSum ∅).disjSum univ := by
  ext x
  simp only [neighbors, mem_biUnion]
  rcases x with (p | x) | x
  · simp only [inl_mem_disjSum, token_mem (G := G) (S := chosen S)]
    simp only [chosen, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨(b | u), hb, hv⟩
      · cases b
        · exact (hL hb).elim
        · simp [itemNeighbors] at hv
      · exact ⟨u, hb, by simpa [itemNeighbors] using hv⟩
    · rintro ⟨u, hu, hp⟩
      exact ⟨Sum.inr u, hu, by simpa [itemNeighbors] using hp⟩
  · simp only [inl_mem_disjSum, inr_mem_disjSum, notMem_empty, iff_false]
    rintro ⟨(b | u), hb, hv⟩
    · cases b
      · exact hL hb
      · simp [itemNeighbors] at hv
    · simp [itemNeighbors] at hv
  · simp only [inr_mem_disjSum, mem_univ, iff_true]
    exact ⟨rightAnchor, hR, by simp [rightAnchor, itemNeighbors]⟩

def budget (n k : ℕ) : ℕ := n * n + n + n * k + 1

theorem anchors_separated (k m : ℕ) {S : Finset (Item n)}
    (h : (neighbors (itemNeighbors G k m) S).card ≤ budget n k)
    (hL : leftAnchor ∈ S) (hR : rightAnchor ∈ S) : False := by
  have hall : (univ : Finset (Center n k m)) ⊆ neighbors (itemNeighbors G k m) S := by
    rintro (a | a) _
    · exact mem_biUnion.mpr ⟨leftAnchor, hL, by simp [leftAnchor, itemNeighbors]⟩
    · exact mem_biUnion.mpr ⟨rightAnchor, hR, by simp [rightAnchor, itemNeighbors]⟩
  have hcard := (card_le_card hall).trans h
  simp [Center, LeftCenter, RightCenter, budget] at hcard
  omega

theorem split_iff_clique (k : ℕ) :
    (∃ S : Finset (Item n),
      (neighbors (itemNeighbors G k (k.choose 2)) S).card ≤ budget n k ∧
      (neighbors (itemNeighbors G k (k.choose 2)) Sᶜ).card ≤ budget n k) ↔
      ∃ T, G.IsNClique k T := by
  constructor
  · rintro ⟨S, hS, hSc⟩
    have extract (L : Finset (Item n))
        (hL : (neighbors (itemNeighbors G k (k.choose 2)) L).card ≤ budget n k)
        (hR : (neighbors (itemNeighbors G k (k.choose 2)) Lᶜ).card ≤ budget n k)
        (ha : leftAnchor ∈ L) : ∃ T, G.IsNClique k T := by
      have hb : rightAnchor ∉ L := fun hb => anchors_separated G k _ hL ha hb
      have hcard := hL
      rw [left_union G k _ ha hb] at hcard
      simp [LeftCenter, budget] at hcard
      have hcomp := card_compl (s := chosen L)
      rw [← chosen_compl] at hcomp
      rw [Fintype.card_fin] at hcomp
      have hlarge : k ≤ (chosen Lᶜ).card := by omega
      obtain ⟨T, hT, hk⟩ := exists_subset_card_eq hlarge
      rw [right_union G k _ (by simpa using ha) (by simpa using hb)] at hR
      simp [RightCenter, budget] at hR
      have hmono : (tokens G T).card ≤ (tokens G (chosen Lᶜ)).card :=
        card_le_card (image_mono (token G) (product_subset_product hT Subset.rfl))
      exact ⟨T, (tokens_fit_iff G hk).mp (by rw [Nat.mul_comm k n]; omega), hk⟩
    by_cases h : leftAnchor ∈ S
    · exact extract S hS hSc h
    · exact extract Sᶜ hSc (by simpa using hS) (by simpa using h)
  · rintro ⟨T, hcl, hcard⟩
    let R : Finset (Item n) := ({true} : Finset Bool).disjSum T
    have ha : leftAnchor ∉ R := by simp [R, leftAnchor]
    have hb : rightAnchor ∈ R := by simp [R, rightAnchor]
    have hc : chosen R = T := by ext x; simp [chosen, R]
    have hc' : chosen Rᶜ = Tᶜ := by rw [chosen_compl, hc]
    refine ⟨Rᶜ, ?_, ?_⟩
    · rw [left_union G k _ (by simpa using ha) (by simpa using hb), hc']
      have hcompl := card_compl (s := T)
      rw [Fintype.card_fin] at hcompl
      have hle : k ≤ n := by simpa [← hcard] using card_le_univ T
      simp [LeftCenter, budget]
      omega
    · rw [compl_compl, right_union G k _ ha hb, hc]
      have hfit := (tokens_fit_iff G hcard).mpr hcl
      rw [Nat.mul_comm k n] at hfit
      simp [RightCenter, budget]
      omega

end

section

open MetaMathlibExt BitstringEncoding ComplexityTheory Computability
open Cslib.Complexity.Karp
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueReduction (isPolyTime_cliqueToDensest)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse
  (polyConst polySize polyLengthLe polyDecode polyEncode)

theorem polyId : IsPolyTime (id : List Bool → List Bool) := polyDecode polyEncode

def unary (x : List Bool) : List Bool := x.map fun _ => true

theorem polyUnary : IsPolyTime unary := by
  let step (_ : Unit) (_ : Bool) : Unit × List Bool := ((), [true])
  have he (x : List Bool) : scan step (fun _ => []) () x = unary x := by
    induction x with
    | nil => rfl
    | cons b x ih => simpa [scan, step, unary] using congrArg (true :: ·) ih
  exact (funext he : _).symm ▸ polyScan step (fun _ => []) ()

theorem polyCountBits : IsPolyTime (fun x : List Bool => encodeNat x.length) := by
  have post := (polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame
  have hp := (polyAppend polyUnary (polyConst [false, false])).comp
    (isPolyTime_cliqueToDensest.comp post)
  convert hp using 2 with x
  have h : unary x = List.replicate x.length true := by
    induction x with
    | nil => rfl
    | cons b xs _ => simp [unary, List.replicate_succ]
  simp only [Function.comp_apply, h]
  change _ = firstFrame (afterFrame (afterFrame (cliqueToDensest (encodeKG x.length 0 []))))
  rw [cliqueToDensest, decodeKG_encodeKG]
  simp only [pairs, List.range_zero, List.flatMap_nil, List.length_nil, ite_true]
  change _ = firstFrame (afterFrame (afterFrame (delimit (encodeNat 0) ++
    (delimit (bitEncode (edgesOfBits 0 [])) ++
      (delimit (encodeNat x.length) ++ encodeNat (x.length.choose 2))))))
  simp

/-- The first field contains a decreasing counter. Padding is released as it decreases,
providing space for the pieces already computed. -/
theorem polyTabulate {ticks : List Bool → List Bool} {f : List Bool → ℕ → List Bool}
    (hn : IsPolyTime ticks)
    (hf : IsPolyTime fun s => f (afterFrame s) (firstFrame s).length) :
    IsPolyTime fun x => (List.range (ticks x).length).flatMap (f x) := by
  obtain ⟨q, hq⟩ := hf.length_bound
  let reserve (u c : List Bool) :=
    List.replicate ((Polynomial.X * q).eval (delimit u ++ c).length) false
  let layout (u c out : List Bool) := delimit u ++ (delimit c ++ (delimit (reserve u c) ++ out))
  let output (s : List Bool) := afterFrame (afterFrame (afterFrame s))
  let next (s : List Bool) :=
    let u := (firstFrame s).tail
    let c := firstFrame (afterFrame s)
    layout u c (f c u.length ++ output s)
  let step (s : List Bool) :=
    if !(firstFrame s).isEmpty && decide ((next s).length ≤ s.length) then next s else s
  have hl {u c out : List Bool → List Bool} (hu : IsPolyTime u) (hc : IsPolyTime c)
      (ho : IsPolyTime out) : IsPolyTime fun s => layout (u s) (c s) (out s) :=
    polyPack hu (polyPack hc (polyPack ((polyPack hu hc).comp (polySize _)) ho))
  have ho : IsPolyTime output := polyAfterFrame.comp (polyAfterFrame.comp polyAfterFrame)
  have hu := polyFirstFrame.comp polyTail
  have hc := polyAfterFrame.comp polyFirstFrame
  have hpart : IsPolyTime fun s => f (firstFrame (afterFrame s)) (firstFrame s).tail.length := by
    convert (polyPack hu hc).comp hf using 2 with s
    simp [Function.comp_apply]
  have hnext : IsPolyTime next := hl hu hc (polyAppend hpart ho)
  have hstep : IsPolyTime step :=
    polyIte ((polyNotB (polyFirstFrame.comp polyIsEmpty)).combine Bool.and
      ((polyPair polyId hnext).comp polyLengthLe)) hnext polyId
  have hbound (s : List Bool) : (bitEncode (step s)).length ≤ (bitEncode s).length + 0 := by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    unfold step
    split
    · rename_i h
      exact Nat.mul_le_mul_left _ (decide_eq_true_eq.mp ((Bool.and_eq_true_iff.mp h).2))
    · omega
  have run (u c out : List Bool) (k : ℕ) (hk : u.length ≤ k) :
      step^[k] (layout u c out) = layout [] c ((List.range u.length).flatMap (f c) ++ out) := by
    induction u generalizing out k with
    | nil =>
      rw [Function.iterate_fixed (show step (layout [] c out) = layout [] c out by
        simp [step, layout])]
      simp
    | cons b u ih =>
      cases k with
      | zero => simp at hk
      | succ k =>
        let l := (delimit u ++ c).length
        have hsmall : (f c u.length).length ≤ q.eval l := by
          simpa [l] using hq (delimit u ++ c)
        have hlarge : (delimit (b :: u) ++ c).length = l + 2 := by
          simp only [l, List.length_append, length_delimit, List.length_cons]
          omega
        have hq' := TM2Composition.eval_mono q (Nat.le_add_right l 2)
        have hpay : l * q.eval l + q.eval l ≤ (l + 2) * q.eval (l + 2) := by
          calc
            _ ≤ (l + 2) * q.eval l := by rw [Nat.add_mul, Nat.two_mul]; omega
            _ ≤ _ := Nat.mul_le_mul_left _ hq'
        have hs : next (layout (b :: u) c out) = layout u c (f c u.length ++ out) := by
          simp [next, output, layout]
        have layoutLength (v c out : List Bool) :
            (layout v c out).length =
              2 * v.length + 1 + (2 * c.length + 1 +
                (2 * ((delimit v ++ c).length * q.eval (delimit v ++ c).length) + 1 +
                  out.length)) := by
          simp only [layout, reserve, List.length_append, length_delimit,
            List.length_replicate, Polynomial.eval_mul, Polynomial.eval_X]
        have hspace : (next (layout (b :: u) c out)).length ≤ (layout (b :: u) c out).length := by
          have hout : (f c u.length ++ out).length = (f c u.length).length + out.length :=
            List.length_append
          rw [hs, layoutLength, layoutLength, hlarge, hout, List.length_cons]
          change _ + (_ + (2 * (l * q.eval l) + 1 + _)) ≤ _
          omega
        have hadvance : step (layout (b :: u) c out) = layout u c (f c u.length ++ out) := by
          have hnon : (firstFrame (layout (b :: u) c out)).isEmpty = false := by simp [layout]
          simp only [step, hnon, Bool.not_false, Bool.true_and, decide_eq_true_eq]
          rw [ite_eq_left hspace, hs]
        rw [Function.iterate_succ_apply, hadvance, ih _ _ (by simpa using hk)]
        simp [List.range_succ, List.flatMap_append, List.append_assoc]
  have hpoly := ((hl hn polyId (polyConst [])).comp (hstep.iterate 0 hbound)).comp ho
  convert hpoly using 2 with x
  simp only [Function.comp_apply, id_eq]
  have hlen : (ticks x).length ≤ (bitEncode (layout (ticks x) x [])).length + 1 := by
    simp only [length_bitEncode_bits, layout, List.length_append, length_delimit]
    omega
  rw [run _ _ _ _ hlen]
  simp [output, layout]

def leftPadding (n k : ℕ) := n * k + k + 1
def rightPadding (n m : ℕ) := n * n + m + 1
def leftSize (n k : ℕ) := n * n + leftPadding n k
def centerSize (n k m : ℕ) := leftSize n k + (n + rightPadding n m)
def leafSize (n k m : ℕ) := centerSize n k m + 1
def graphSize (n k m : ℕ) := centerSize n k m + ((2 + n) * leafSize n k m)

abbrev Gadget (n k m : ℕ) :=
  Vertex (C := Center n k m) (J := Item n) (leafSize n k m)

def itemIndex {n : ℕ} : Item n ≃ Fin (2 + n) :=
  (Equiv.sumCongr finTwoEquiv.symm (Equiv.refl _)).trans finSumFinEquiv

def vertexIndex (n k m : ℕ) : Gadget n k m ≃ Fin (graphSize n k m) :=
  let l : LeftCenter n k ≃ Fin (leftSize n k) :=
    (Equiv.sumCongr finProdFinEquiv (Equiv.refl _)).trans finSumFinEquiv
  let c : Center n k m ≃ Fin (centerSize n k m) :=
    (Equiv.sumCongr l finSumFinEquiv).trans finSumFinEquiv
  let t : Item n × Fin (leafSize n k m) ≃ Fin ((2 + n) * leafSize n k m) :=
    (Equiv.prodCongr itemIndex (Equiv.refl _)).trans finProdFinEquiv
  (Equiv.sumCongr c t).trans finSumFinEquiv

def descriptor {n k m : ℕ} : Gadget n k m → ℕ × ℕ × ℕ
  | .inl (.inl (.inl (a,b))) => (0, a, b)
  | .inl (.inl (.inr a)) => (1, a, 0)
  | .inl (.inr (.inl a)) => (2, a, 0)
  | .inl (.inr (.inr a)) => (3, a, 0)
  | .inr (j, b) => (4, itemIndex j, b)

def validCode (n k m : ℕ) (p : ℕ × ℕ × ℕ) : Prop :=
  match p.1 with
  | 0 => p.2.1 < n ∧ p.2.2 < n
  | 1 => p.2.1 < leftPadding n k ∧ p.2.2 = 0
  | 2 => p.2.1 < n ∧ p.2.2 = 0
  | 3 => p.2.1 < rightPadding n m ∧ p.2.2 = 0
  | 4 => p.2.1 < 2 + n ∧ p.2.2 < leafSize n k m
  | _ => False

instance instDecidableValidCode (n k m : ℕ) (p : ℕ × ℕ × ℕ) : Decidable (validCode n k m p) := by
  unfold validCode
  split <;> infer_instance

def vertexNumber (n k m : ℕ) (p : ℕ × ℕ × ℕ) : ℕ :=
  match p.1 with
  | 0 => p.2.2 + n * p.2.1
  | 1 => n * n + p.2.1
  | 2 => leftSize n k + p.2.1
  | 3 => leftSize n k + (n + p.2.1)
  | 4 => centerSize n k m + (p.2.2 + leafSize n k m * p.2.1)
  | _ => 0

theorem number_descriptor {n k m : ℕ} (v : Gadget n k m) :
    vertexNumber n k m (descriptor v) = vertexIndex n k m v := by
  rcases v with ((⟨a,b⟩ | a) | (a | a)) | ⟨j,b⟩ <;> rfl

theorem descriptor_valid {n k m : ℕ} (v : Gadget n k m) :
    validCode n k m (descriptor v) := by
  rcases v with ((⟨a,b⟩ | a) | (a | a)) | ⟨j,b⟩
  · exact ⟨a.isLt, b.isLt⟩
  · exact ⟨a.isLt, rfl⟩
  · exact ⟨a.isLt, rfl⟩
  · exact ⟨a.isLt, rfl⟩
  · exact ⟨(itemIndex j).isLt, b.isLt⟩

theorem valid_descriptor {n k m : ℕ} {p : ℕ × ℕ × ℕ} (h : validCode n k m p) :
    ∃ v : Gadget n k m, descriptor v = p := by
  obtain ⟨tag, a, b⟩ := p
  have ht : tag < 5 := by
    by_contra! hlo
    obtain ⟨d, rfl⟩ : ∃ d, tag = d + 5 := ⟨tag - 5, by omega⟩
    exact h
  interval_cases tag
  · exact ⟨.inl (.inl (.inl (⟨a, h.1⟩, ⟨b, h.2⟩))), rfl⟩
  · exact ⟨.inl (.inl (.inr ⟨a, h.1⟩)), by simp [descriptor, h.2.symm]⟩
  · exact ⟨.inl (.inr (.inl ⟨a, h.1⟩)), by simp [descriptor, h.2.symm]⟩
  · exact ⟨.inl (.inr (.inr ⟨a, h.1⟩)), by simp [descriptor, h.2.symm]⟩
  · exact ⟨.inr (itemIndex.symm ⟨a, h.1⟩, ⟨b, h.2⟩), by simp [descriptor]⟩

def sourceEdge (es : List (ℕ × ℕ)) (a b : ℕ) : Prop := (a, b) ∈ es ∨ (b, a) ∈ es

instance instDecidableSourceEdge (es : List (ℕ × ℕ)) (a b : ℕ) : Decidable (sourceEdge es a b) :=
  inferInstanceAs (Decidable ((a,b) ∈ es ∨ (b,a) ∈ es))

/-- The center-to-attachment relation in integer coordinates. -/
def touchesBy (A : ℕ → ℕ → Bool) (p : ℕ × ℕ × ℕ) (j : ℕ) : Prop :=
  if j = 0 then p.1 < 2
  else if j = 1 then ¬p.1 < 2
  else if p.1 = 0 then
    (p.2.1 + 2 = j ∧ ¬(p.2.2 < p.2.1 ∧ A p.2.1 p.2.2 = true)) ∨
    (p.2.2 + 2 = j ∧ p.2.1 < p.2.2 ∧ A p.2.1 p.2.2 = true)
  else p.1 = 2 ∧ p.2.1 + 2 = j

instance instDecidableTouchesBy (A : ℕ → ℕ → Bool) (p : ℕ × ℕ × ℕ) (j : ℕ) :
    Decidable (touchesBy A p j) := by
  unfold touchesBy
  split_ifs <;> infer_instance

def forwardEdgeBy (A : ℕ → ℕ → Bool) (p q : ℕ × ℕ × ℕ) : Prop :=
  if q.1 = 4 then
    if p.1 = 4 then p.2.1 = q.2.1 else touchesBy A p q.2.1
  else p.1 ≠ 4

instance instDecidableForwardEdgeBy (A : ℕ → ℕ → Bool) (p q : ℕ × ℕ × ℕ) :
    Decidable (forwardEdgeBy A p q) := by
  unfold forwardEdgeBy
  split_ifs <;> infer_instance

def edgeFlag (es : List (ℕ × ℕ)) (a b : ℕ) : Bool := decide (sourceEdge es a b)

abbrev forwardEdge (es : List (ℕ × ℕ)) := forwardEdgeBy (edgeFlag es)

instance instDecidableEdgeGraphAdj (n : ℕ) (es : List (ℕ × ℕ)) :
    DecidableRel (edgeGraph n es).Adj :=
  fun a b => inferInstanceAs (Decidable (a ≠ b ∧ sourceEdge es a b))

theorem token_row {n : ℕ} (es : List (ℕ × ℕ)) (a b v : Fin n) :
    (a,b) ∈ tokens (edgeGraph n es) {v} ↔
    (a = v ∧ ¬(b < a ∧ sourceEdge es a b)) ∨
      (b = v ∧ a < b ∧ sourceEdge es a b) := by
  simp only [tokens, mem_image, mem_product, mem_univ, and_true, mem_singleton]
  constructor
  · rintro ⟨⟨x,y⟩, hx, he⟩
    unfold token at he
    split at he
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      rename_i hs
      exact Or.inr ⟨hx, hs.1, hs.2.2.elim Or.inr Or.inl⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      rename_i hs
      exact Or.inl ⟨hx, fun hb => hs ⟨hb.1, hb.1.ne', hb.2⟩⟩
  · rintro (⟨rfl, h⟩ | ⟨rfl, h, he⟩)
    · exact ⟨(a,b), rfl, ite_eq_right (fun ht => h ⟨ht.1, ht.2.2⟩)⟩
    · exact ⟨(b,a), rfl, ite_eq_left ⟨h, h.ne', he.elim Or.inr Or.inl⟩⟩

theorem itemIndex_false {n : ℕ} : (itemIndex (n := n) (.inl false)).val = 0 := rfl
theorem itemIndex_true {n : ℕ} : (itemIndex (n := n) (.inl true)).val = 1 := rfl
theorem itemIndex_vertex {n : ℕ} (a : Fin n) : (itemIndex (.inr a)).val = 2 + a := rfl

theorem touches_descriptor {n k m : ℕ} (es : List (ℕ × ℕ)) (c : Center n k m) (j : Item n) :
    touchesBy (edgeFlag es) (descriptor (Sum.inl c : Gadget n k m)) (itemIndex j) ↔
      c ∈ itemNeighbors (edgeGraph n es) k m j := by
  rcases j with b | v
  · cases b <;> rcases c with ((⟨a,b⟩ | a) | (a | a)) <;>
      simp [itemNeighbors, touchesBy, descriptor, itemIndex_false, itemIndex_true]
  · have h0 : 2 + v.val ≠ 0 := by omega
    have h1 : 2 + v.val ≠ 1 := by omega
    rcases c with ((⟨a,b⟩ | a) | (a | a))
    · rw [itemIndex_vertex]
      simp only [touchesBy, descriptor, h0, h1, ite_false, ite_true,
        itemNeighbors, inl_mem_disjSum, token_row]
      have heq (z : Fin n) : z.val + 2 = 2 + v.val ↔ z = v := by
        rw [Nat.add_comm z.val, Nat.add_left_cancel_iff, Fin.ext_iff]
      simp only [heq]
      have hflag : (edgeFlag es a b = true) ↔ sourceEdge es a b := by
        unfold edgeFlag
        exact decide_eq_true_iff
      change (a = v ∧ ¬(b < a ∧ edgeFlag es a b = true) ∨
        b = v ∧ a < b ∧ edgeFlag es a b = true) ↔ _
      rw [hflag]
    · simp [itemNeighbors, touchesBy, descriptor, itemIndex_vertex, h1]
    · have eq : (a.val + 2 = 2 + v.val) ↔ a = v := by
        rw [Nat.add_comm a.val, Nat.add_left_cancel_iff, Fin.ext_iff]
      simpa [itemNeighbors, touchesBy, descriptor, itemIndex_vertex, h0, h1] using eq
    · simp [itemNeighbors, touchesBy, descriptor, itemIndex_vertex, h1]

theorem forwardEdge_descriptor {n k m : ℕ} (es : List (ℕ × ℕ)) (x y : Gadget n k m)
    (h : (vertexIndex n k m x).val < (vertexIndex n k m y).val) :
    forwardEdge es (descriptor x) (descriptor y) ↔
      (attachedGraph (itemNeighbors (edgeGraph n es) k m) (leafSize n k m)).Adj x y := by
  rcases x with x | ⟨i,a⟩ <;> rcases y with y | ⟨j,b⟩
  · have hne : x ≠ y := fun e => h.ne (by subst y; rfl)
    rcases x with ((⟨u,v⟩ | d) | (d | d)) <;>
      rcases y with ((⟨x,y⟩ | e) | (e | e)) <;>
      simp [forwardEdge, forwardEdgeBy, descriptor, attachedGraph, hne]
  · have htouch := touches_descriptor es x j
    rcases x with ((⟨u,v⟩ | d) | (d | d)) <;>
      simpa [forwardEdge, forwardEdgeBy, descriptor, attachedGraph] using htouch
  · have hx : centerSize n k m ≤ (vertexIndex n k m (.inr (i,a))).val := by
      change _ ≤ centerSize n k m + _
      omega
    have hy : (vertexIndex n k m (.inl y)).val < centerSize n k m := by
      rcases y with ((⟨u,v⟩ | d) | (d | d))
      · have h' := (finProdFinEquiv (u,v)).isLt
        change _ < centerSize n k m
        unfold centerSize leftSize
        exact h'.trans_le (by omega)
      · have := d.isLt
        change n * n + d.val < centerSize n k m
        unfold centerSize leftSize leftPadding at *
        omega
      · have := d.isLt
        change leftSize n k + d.val < centerSize n k m
        unfold centerSize
        omega
      · have := d.isLt
        change leftSize n k + (n + d.val) < centerSize n k m
        unfold centerSize rightPadding at *
        omega
    omega
  · have h' : i = j → a ≠ b := fun eq he => h.ne (by subst j; subst b; rfl)
    change (itemIndex i).val = (itemIndex j).val ↔ i = j ∧ a ≠ b
    exact ⟨fun eq => ⟨itemIndex.injective (Fin.ext eq), h' (itemIndex.injective (Fin.ext eq))⟩,
      fun eq => congrArg (fun s => (itemIndex s).val) eq.1⟩

def tags : List ℕ := [0, 1, 2, 3, 4]

def codes (cap : ℕ) : List (ℕ × ℕ × ℕ) := tags.product ((List.range cap).product (List.range cap))

def edgeAtBy (n k m : ℕ) (A : ℕ → ℕ → Bool) (p q : ℕ × ℕ × ℕ) : Option (ℕ × ℕ) :=
  let u := vertexNumber n k m p
  let v := vertexNumber n k m q
  if validCode n k m p ∧ validCode n k m q ∧ u < v ∧ forwardEdgeBy A p q then
    some (u,v)
  else none

abbrev edgeAt (n k m : ℕ) (es : List (ℕ × ℕ)) := edgeAtBy n k m (edgeFlag es)

def graphEdges (n k m cap : ℕ) (es : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  ((codes cap).product (codes cap)).filterMap (fun (p,q) => edgeAt n k m es p q)

def instanceOf (n k m cap : ℕ) (es : List (ℕ × ℕ)) : PathwidthChordalGraphsInstance :=
  (graphSize n k m, graphEdges n k m cap es, centerSize n k m + budget n k)

theorem code_mem {n k m cap : ℕ} (v : Gadget n k m)
    (h : n < cap ∧ leftPadding n k < cap ∧ rightPadding n m < cap ∧
      2 + n < cap ∧ leafSize n k m < cap) : descriptor v ∈ codes cap := by
  rcases v with ((⟨a,b⟩ | a) | (a | a)) | ⟨j,b⟩
  · simp [codes, tags, descriptor, a.isLt.trans h.1, b.isLt.trans h.1]
  · simp [codes, tags, descriptor, a.isLt.trans h.2.1, Nat.zero_lt_of_lt h.1]
  · simp [codes, tags, descriptor, a.isLt.trans h.1, Nat.zero_lt_of_lt h.1]
  · simp [codes, tags, descriptor, a.isLt.trans h.2.2.1, Nat.zero_lt_of_lt h.1]
  · simp [codes, tags, descriptor, (itemIndex j).isLt.trans h.2.2.2.1,
      b.isLt.trans h.2.2.2.2]

theorem emitted_edge {n k m cap : ℕ} {es : List (ℕ × ℕ)} {e : ℕ × ℕ}
    (h : e ∈ graphEdges n k m cap es) :
    ∃ x y : Gadget n k m, e = ((vertexIndex n k m x).val, (vertexIndex n k m y).val) ∧
      e.1 < e.2 ∧
        (attachedGraph (itemNeighbors (edgeGraph n es) k m) (leafSize n k m)).Adj x y := by
  obtain ⟨⟨p,q⟩, -, hpq⟩ := List.mem_filterMap.mp h
  simp only [edgeAt, edgeAtBy] at hpq
  split at hpq
  · rename_i hv
    obtain ⟨x, rfl⟩ := valid_descriptor hv.1
    obtain ⟨y, rfl⟩ := valid_descriptor hv.2.1
    rw [number_descriptor, number_descriptor] at hpq
    obtain rfl := (Option.some.inj hpq).symm
    have hlt := hv.2.2.1
    rw [number_descriptor, number_descriptor] at hlt
    exact ⟨x, y, rfl, hlt, (forwardEdge_descriptor es x y hlt).mp hv.2.2.2⟩
  · contradiction

theorem edges_nodup (n k m cap : ℕ) (es : List (ℕ × ℕ)) :
    (graphEdges n k m cap es).Nodup := by
  have hc : (codes cap).Nodup :=
    (by decide : tags.Nodup).product (List.nodup_range.product List.nodup_range)
  apply (hc.product hc).filterMap
  rintro ⟨a,b⟩ ⟨c,d⟩ e ha hb
  simp only [edgeAt, edgeAtBy] at ha hb
  split at ha
  · rename_i ha'
    split at hb
    · rename_i hb'
      obtain ⟨x, rfl⟩ := valid_descriptor ha'.1
      obtain ⟨y, rfl⟩ := valid_descriptor ha'.2.1
      obtain ⟨z, rfl⟩ := valid_descriptor hb'.1
      obtain ⟨w, rfl⟩ := valid_descriptor hb'.2.1
      have eq := Prod.mk.inj ((Option.some.inj ha).trans (Option.some.inj hb).symm)
      simp only [number_descriptor] at eq
      have e₁ := (vertexIndex n k m).injective (Fin.ext eq.1)
      have e₂ := (vertexIndex n k m).injective (Fin.ext eq.2)
      rw [e₁, e₂]
    · contradiction
  · contradiction

def graphIso {n k m cap : ℕ} (es : List (ℕ × ℕ))
    (h : n < cap ∧ leftPadding n k < cap ∧ rightPadding n m < cap ∧
      2 + n < cap ∧ leafSize n k m < cap) :
    attachedGraph (itemNeighbors (edgeGraph n es) k m) (leafSize n k m) ≃g
      Graph (instanceOf n k m cap es) where
  toEquiv := vertexIndex n k m
  map_rel_iff' := by
    intro x y
    let v := vertexIndex n k m
    change (edgeGraph (graphSize n k m) (graphEdges n k m cap es)).Adj (v x) (v y) ↔ _
    have direct (x y : Gadget n k m) (hm : ((v x).val,(v y).val) ∈ graphEdges n k m cap es) :
        (attachedGraph (itemNeighbors (edgeGraph n es) k m) (leafSize n k m)).Adj x y := by
      obtain ⟨a,b,he, -, hadj⟩ := emitted_edge hm
      have eq := Prod.mk.inj he
      have h₁ := v.injective (Fin.ext eq.1)
      have h₂ := v.injective (Fin.ext eq.2)
      simpa [← h₁, ← h₂] using hadj
    have put (x y : Gadget n k m) (hlt : (v x).val < (v y).val)
        (ha : (attachedGraph (itemNeighbors (edgeGraph n es) k m) (leafSize n k m)).Adj x y) :
        ((v x).val,(v y).val) ∈ graphEdges n k m cap es := by
      apply List.mem_filterMap.mpr
      refine ⟨(descriptor x, descriptor y), by simp [code_mem x h, code_mem y h], ?_⟩
      have hp := (forwardEdge_descriptor es x y hlt).mpr ha
      have hlt' : vertexIndex n k m x < vertexIndex n k m y := hlt
      simp [edgeAt, edgeAtBy, number_descriptor, descriptor_valid, hp, hlt', v]
    constructor
    · rintro ⟨_, ha | ha⟩
      · exact direct x y ha
      · exact (direct y x ha).symm
    · intro ha
      have hn := v.injective.ne ha.ne
      refine ⟨hn, ?_⟩
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hn) with hl | hg
      · exact Or.inl (put x y hl ha)
      · exact Or.inr (put y x hg ha.symm)

theorem instance_wf {n k m cap : ℕ} {es : List (ℕ × ℕ)}
    (h : n < cap ∧ leftPadding n k < cap ∧ rightPadding n m < cap ∧
      2 + n < cap ∧ leafSize n k m < cap) : WellFormed (instanceOf n k m cap es) := by
  refine ⟨⟨edges_nodup n k m cap es, ?_⟩, ?_, ?_⟩
  · intro e he
    obtain ⟨x,y,hxy,hlt,-⟩ := emitted_edge he
    refine ⟨hxy ▸ (vertexIndex n k m x).isLt, hxy ▸ (vertexIndex n k m y).isLt, hlt.ne, ?_⟩
    intro bad
    obtain ⟨_,_,_,hlt',_⟩ := emitted_edge bad
    exact (lt_asymm hlt hlt')
  · intro l hl he
    exact attachedGraph_chordal _ _ hl (he.trans (graphIso es h).isIndContained')
  · change 0 < centerSize n k m + budget n k
    simp [budget]

theorem transportPath {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {r : ℕ} {X : Fin r → Finset V} (h : G.IsPathDecomposition X) :
    H.IsPathDecomposition (fun t => (X t).map e.toEquiv.toEmbedding) := by
  have same (x : W) (t : Fin r) :
      x ∈ (X t).map e.toEquiv.toEmbedding ↔ e.symm x ∈ X t := by
    constructor
    · rintro hx
      obtain ⟨a, ha, rfl⟩ := mem_map.mp hx
      simpa using ha
    · exact fun hx => mem_map.mpr ⟨e.symm x, hx, e.apply_symm_apply x⟩
  exact ⟨fun x => (h.1 (e.symm x)).imp fun t => (same x t).mpr,
    fun x y adj => (h.2.1 _ _ (e.symm.map_rel_iff.mpr adj)).imp
      fun t ht => ⟨(same x t).mpr ht.1, (same y t).mpr ht.2⟩,
    fun x a b c ha hb hxa hxc => (same x b).mpr
      (h.2.2 _ _ _ _ ha hb ((same x a).mp hxa) ((same x c).mp hxc))⟩

theorem instance_feasible {n k cap : ℕ} (es : List (ℕ × ℕ))
    (h : n < cap ∧ leftPadding n k < cap ∧ rightPadding n (k.choose 2) < cap ∧
      2 + n < cap ∧ leafSize n k (k.choose 2) < cap) :
    PathwidthChordalGraphsFeasible (instanceOf n k (k.choose 2) cap es) ↔
      ∃ T, (edgeGraph n es).IsNClique k T := by
  let m := k.choose 2
  let e := graphIso es h
  have hK : centerSize n k m + budget n k + 1 = leafSize n k m + budget n k := by
    unfold leafSize
    omega
  rw [← split_iff_clique]
  constructor
  · rintro ⟨r,X,hX,hbound⟩
    have hd := transportPath e.symm hX
    apply split_of_decomposition _ _ (B := budget n k) (Nat.succ_pos _) hd
    intro t
    change #((X t).map e.symm.toEquiv.toEmbedding) ≤ leafSize n k m + budget n k
    rw [card_map, ← hK]
    exact hbound t
  · rintro ⟨S,hS,hSc⟩
    have hc : Fintype.card (Center n k m) ≤ leafSize n k m + budget n k := by
      have he : Fintype.card (Center n k m) = centerSize n k m := by
        simp [Center, LeftCenter, RightCenter, centerSize, leftSize, leftPadding, rightPadding]
      rw [he, leafSize]
      omega
    obtain ⟨r,X,hX,hbound⟩ :=
      decomposition_of_split (itemNeighbors (edgeGraph n es) k m) (leafSize n k m) hc S hS hSc
    refine ⟨r, _, transportPath e hX, fun t => ?_⟩
    change #((X t).map e.toEquiv.toEmbedding) ≤ centerSize n k m + budget n k + 1
    rw [card_map, hK]
    exact hbound t

abbrev FastNat (f : List Bool → ℕ) : Prop := IsPolyTime (fun s => encodeNat (f s))

theorem FastNat.const (c : ℕ) : FastNat (fun _ => c) := polyConst (encodeNat c)

theorem FastNat.add {f g : List Bool → ℕ} (hf : FastNat f) (hg : FastNat g) :
    FastNat (fun s => f s + g s) := by
  simpa only [decode_encodeNat] using polyEncodeAdd hf hg

theorem FastNat.mul {f g : List Bool → ℕ} (hf : FastNat f) (hg : FastNat g) :
    FastNat (fun s => f s * g s) := by
  simpa only [decode_encodeNat] using polyEncodeMul hf hg

theorem FastNat.lt {f g : List Bool → ℕ} (hf : FastNat f) (hg : FastNat g) :
    IsPolyTime (fun s => decide (f s < g s)) := by
  simpa only [decode_encodeNat] using polyNatLt hf hg

theorem FastNat.eq {f g : List Bool → ℕ} (hf : FastNat f) (hg : FastNat g) :
    IsPolyTime (fun s => decide (f s = g s)) := by
  simpa only [decode_encodeNat] using polyNatEq hf hg

theorem FastNat.read {f : List Bool → List Bool} (hf : IsPolyTime f) :
    FastNat (fun s => decodeNat (f s)) := by
  simpa only [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode, Function.comp_def] using
    hf.comp Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat

theorem polyAnd {p q : List Bool → Prop} [DecidablePred p] [DecidablePred q]
    (hp : IsPolyTime fun s => decide (p s)) (hq : IsPolyTime fun s => decide (q s)) :
    IsPolyTime fun s => decide (p s ∧ q s) := by
  simpa only [Bool.decide_and] using hp.combine Bool.and hq

theorem polyOr {p q : List Bool → Prop} [DecidablePred p] [DecidablePred q]
    (hp : IsPolyTime fun s => decide (p s)) (hq : IsPolyTime fun s => decide (q s)) :
    IsPolyTime fun s => decide (p s ∨ q s) := by
  simpa only [Bool.decide_or] using hp.combine Bool.or hq

theorem fastValid {n k m a b : List Bool → ℕ} (hn : FastNat n) (hk : FastNat k)
    (hm : FastNat m) (ha : FastNat a) (hb : FastNat b) (t : ℕ) :
    IsPolyTime fun s => decide (validCode (n s) (k s) (m s) (t,a s,b s)) := by
  let one := FastNat.const 1
  have hz := hb.eq (FastNat.const 0)
  obtain rfl | rfl | rfl | rfl | rfl | ⟨d, rfl⟩ :
      t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ ∃ d, t = d + 5 := by
    by_cases h : t < 5
    · omega
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨t - 5, by omega⟩))))
  · exact polyAnd (ha.lt hn) (hb.lt hn)
  · exact polyAnd (ha.lt (((hn.mul hk).add hk).add one)) hz
  · exact polyAnd (ha.lt hn) hz
  · exact polyAnd (ha.lt (((hn.mul hn).add hm).add one)) hz
  · have hl := (hn.mul hn).add (((hn.mul hk).add hk).add one)
    have hc := hl.add (hn.add (((hn.mul hn).add hm).add one))
    exact polyAnd (ha.lt ((FastNat.const 2).add hn)) (hb.lt (hc.add one))
  · exact polyHead (polyConst [false])

theorem fastNumber {n k m a b : List Bool → ℕ} (hn : FastNat n) (hk : FastNat k)
    (hm : FastNat m) (ha : FastNat a) (hb : FastNat b) (t : ℕ) :
    FastNat fun s => vertexNumber (n s) (k s) (m s) (t,a s,b s) := by
  let one := FastNat.const 1
  have hl := (hn.mul hn).add (((hn.mul hk).add hk).add one)
  have hc := hl.add (hn.add (((hn.mul hn).add hm).add one))
  obtain rfl | rfl | rfl | rfl | rfl | ⟨d, rfl⟩ :
      t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ ∃ d, t = d + 5 := by
    by_cases h : t < 5
    · omega
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨t - 5, by omega⟩))))
  · exact hb.add (hn.mul ha)
  · exact (hn.mul hn).add ha
  · exact hl.add ha
  · exact hl.add (hn.add ha)
  · exact hc.add (hb.add ((hc.add one).mul ha))
  · exact FastNat.const 0

/-- Compare an encoded edge with a query in both orientations during one scan. -/
def matchesEndpoints (query entry : List Bool) : Bool :=
  let a := decodeNat (firstFrame query)
  let b := decodeNat (afterFrame query)
  let u := decodeNat (firstFrame entry)
  let v := decodeNat (afterFrame entry)
  decide ((a = u ∧ b = v) ∨ (b = u ∧ a = v))

theorem polyMatchesEndpoints :
    IsPolyTime (fun s => matchesEndpoints (firstFrame s) (afterFrame s)) := by
  have ha := polyFirstFrame.comp polyFirstFrame
  have hb := polyFirstFrame.comp polyAfterFrame
  have hu := polyAfterFrame.comp polyFirstFrame
  have hv := polyAfterFrame.comp polyAfterFrame
  exact polyOr (polyAnd (polyNatEq ha hu) (polyNatEq hb hv))
    (polyAnd (polyNatEq hb hu) (polyNatEq ha hv))

def scanEdge (es : List Bool) (a b : ℕ) : Bool :=
  anyF matchesEndpoints (delimit (encodeNat a) ++ encodeNat b) es

theorem polyScanEdge {es : List Bool → List Bool} {a b : List Bool → ℕ}
    (he : IsPolyTime es) (ha : FastNat a) (hb : FastNat b) :
    IsPolyTime (fun s => scanEdge (es s) (a s) (b s)) :=
  polyAnyF polyMatchesEndpoints (polyPack ha hb) he

theorem scanEdge_encode (es : List (ℕ × ℕ)) (a b : ℕ) :
    scanEdge (bitEncode es) a b = edgeFlag es a b := by
  have read : scanEdge (bitEncode es) a b =
      es.any (fun p => decide ((a,b) = p ∨ (b,a) = p)) := by
    apply anyF_decode (bitDecode_bitEncode es)
    rintro w ⟨u,v⟩ hw
    obtain ⟨hx,hy⟩ := decode_pair_fields hw
    have hu : decodeNat (firstFrame w) = u := Option.some.inj hx
    have hv : decodeNat (afterFrame w) = v := Option.some.inj hy
    simp [matchesEndpoints, hu, hv, Prod.ext_iff]
  rw [read]
  apply Bool.eq_iff_iff.mpr
  have edge : edgeFlag es a b = true ↔ sourceEdge es a b := decide_eq_true_iff
  rw [edge]
  simp only [sourceEdge, List.any_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨p, hp, rfl | rfl⟩
    · exact Or.inl hp
    · exact Or.inr hp
  · rintro (h | h)
    · exact ⟨(a,b), h, Or.inl rfl⟩
    · exact ⟨(b,a), h, Or.inr rfl⟩

theorem fastTouches {es : List Bool → List Bool} {a b j : List Bool → ℕ}
    (he : IsPolyTime es) (ha : FastNat a) (hb : FastNat b) (hj : FastNat j)
    (t : ℕ) :
    IsPolyTime fun s => decide (touchesBy (scanEdge (es s)) (t,a s,b s) (j s)) := by
  have h0 := hj.eq (FastNat.const 0)
  have h1 := hj.eq (FastNat.const 1)
  have hab : IsPolyTime fun s => decide (scanEdge (es s) (a s) (b s) = true) := by
    simpa using polyScanEdge he ha hb
  have heq := (ha.add (FastNat.const 2)).eq hj
  have hnab : IsPolyTime
      (fun s => decide (¬(b s < a s ∧ scanEdge (es s) (a s) (b s) = true))) := by
    simpa only [decide_not] using polyNotB (polyAnd (hb.lt ha) hab)
  have h' := polyOr
    (polyAnd heq hnab)
    (polyAnd ((hb.add (FastNat.const 2)).eq hj) (polyAnd (ha.lt hb) hab))
  have h'' := polyAnd (polyHead (polyConst [decide (t = 2)])) heq
  have h := polyIteB h0 (polyHead (polyConst [decide (t < 2)]))
    (polyIteB h1 (polyHead (polyConst [decide (¬ t < 2)])) (polyIteB
      (polyHead (polyConst [decide (t = 0)])) h' h''))
  convert h using 2 with s
  simp only [touchesBy, decide_eq_true_eq]
  split_ifs <;> simp_all

theorem fastForward {es : List Bool → List Bool} {a b c d : List Bool → ℕ}
    (he : IsPolyTime es) (ha : FastNat a) (hb : FastNat b) (hc : FastNat c)
    (t u : ℕ) :
    IsPolyTime fun s => decide (forwardEdgeBy (scanEdge (es s)) (t,a s,b s) (u,c s,d s)) := by
  by_cases hu : u = 4
  · by_cases ht : t = 4
    · simpa [forwardEdgeBy, hu, ht] using ha.eq hc
    · simpa [forwardEdgeBy, hu, ht] using fastTouches he ha hb hc t
  · simpa [forwardEdgeBy, hu] using (polyHead (polyConst [decide (t ≠ 4)]))

theorem polySerialize {n k m a b c d : List Bool → ℕ} {es : List Bool → List Bool}
    (hn : FastNat n) (hk : FastNat k) (hm : FastNat m) (he : IsPolyTime es)
    (ha : FastNat a) (hb : FastNat b) (hc : FastNat c) (hd : FastNat d) (t u : ℕ) :
    IsPolyTime fun s =>
      match edgeAtBy (n s) (k s) (m s) (scanEdge (es s)) (t,a s,b s) (u,c s,d s) with
      | none => []
      | some e => delimit (bitEncode e) := by
  have h₁ := fastNumber hn hk hm ha hb t
  have h₂ := fastNumber hn hk hm hc hd u
  have hv := polyAnd (fastValid hn hk hm ha hb t) (polyAnd (fastValid hn hk hm hc hd u)
    (polyAnd (h₁.lt h₂) (fastForward (d := d) he ha hb hc t u)))
  have hp := polyIte hv ((polyPack h₁ h₂).comp polyDelimit) (polyConst [])
  convert hp using 2 with s
  simp only [edgeAtBy, Function.comp_apply, decide_eq_true_eq]
  split_ifs <;> rfl

def atLoop (fuel body : List Bool → List Bool) (s : List Bool) : List Bool :=
  (List.range (fuel s).length).flatMap (fun i => body (delimit (encodeNat i) ++ s))

theorem polyAtLoop {fuel body : List Bool → List Bool}
    (hf : IsPolyTime fuel) (hb : IsPolyTime body) :
    IsPolyTime (atLoop fuel body) := by
  have h := (polyPack (polyFirstFrame.comp polyCountBits) polyAfterFrame).comp hb
  apply polyTabulate hf
  simpa only [firstFrame_delimit, afterFrame_delimit, Function.comp_def] using h

theorem polyConcat {α : Type} (L : List α) (f : α → List Bool → List Bool)
    (hf : ∀ a ∈ L, IsPolyTime (f a)) :
    IsPolyTime fun s => L.flatMap (f · s) := by
  induction L with
  | nil => exact polyConst []
  | cons a as ih =>
    exact polyAppend (hf a (by simp))
      (ih (fun b hb => hf b (List.mem_cons_of_mem a hb)))

def fieldAt (i : ℕ) : List Bool → List Bool := firstFrame ∘ afterFrame^[i]

theorem polyReadAfter {f : List Bool → List Bool} (hf : IsPolyTime f) (i : ℕ) :
    IsPolyTime (f ∘ afterFrame^[i]) :=
  Nat.recOn i hf fun _ ih => polyAfterFrame.comp ih

theorem polyFieldAt (i : ℕ) : IsPolyTime (fieldAt i) := polyReadAfter polyFirstFrame i

def readField (i : ℕ) (s : List Bool) : ℕ := decodeNat (fieldAt i s)

def readTail (i : ℕ) (s : List Bool) : ℕ := decodeNat (afterFrame^[i] s)

theorem fastField (i : ℕ) : FastNat (readField i) := FastNat.read (polyFieldAt i)
theorem fastTail (i : ℕ) : FastNat (readTail i) := FastNat.read (polyReadAfter polyId i)

/-- Serializing an edge reads its four indices followed by the counter and source fields. -/
def emitCode (t u : ℕ) (s : List Bool) : List Bool :=
  match edgeAtBy (readField 5 s) (readField 7 s) (readTail 8 s) (scanEdge (fieldAt 6 s))
      (t, readField 3 s, readField 2 s) (u, readField 1 s, readField 0 s) with
  | none => []
  | some e => delimit (bitEncode e)

theorem polyEmitCode (t u : ℕ) : IsPolyTime (emitCode t u) :=
  polySerialize (fastField 5) (fastField 7) (fastTail 8) (polyFieldAt 6)
    (fastField 3) (fastField 2) (fastField 1) (fastField 0) t u

/-- Enumerate one vertex descriptor by its tag and its two bounded coordinates. Each
coordinate occupies one frame, so the second loop reads the fuel one frame later. -/
def forVertices (depth : ℕ) (visit : ℕ → List Bool → List Bool) (s : List Bool) : List Bool :=
  tags.flatMap fun tag =>
    atLoop (fieldAt depth) (atLoop (fieldAt (depth + 1)) (visit tag)) s

theorem polyForVertices (depth : ℕ) {visit : ℕ → List Bool → List Bool}
    (hv : ∀ tag ∈ tags, IsPolyTime (visit tag)) : IsPolyTime (forVertices depth visit) :=
  polyConcat tags _ fun tag ht =>
    polyAtLoop (polyFieldAt depth) (polyAtLoop (polyFieldAt (depth + 1)) (hv tag ht))

def emitGrid : List Bool → List Bool := forVertices 0 fun t => forVertices 2 (emitCode t)

theorem polyEmitGrid : IsPolyTime emitGrid :=
  polyForVertices 0 fun t _ => polyForVertices 2 fun u _ => polyEmitCode t u

def emitInstance (fuel payload : List Bool) : List Bool :=
  if payload.isEmpty then [] else
    let field (f : ℕ → ℕ → ℕ → ℕ) :=
      encodeNat (f (readField 0 payload) (readField 2 payload) (readTail 3 payload))
    let edges := emitGrid (delimit fuel ++ payload)
    let bound := field (fun n k m => centerSize n k m + budget n k)
    delimit (field graphSize) ++ (delimit edges ++ bound)

theorem polyEmitInstance {fuel payload : List Bool → List Bool}
    (hf : IsPolyTime fuel) (hp : IsPolyTime payload) :
    IsPolyTime fun x => emitInstance (fuel x) (payload x) := by
  have hn : FastNat (fun x => readField 0 (payload x)) := hp.comp (fastField 0)
  have hk : FastNat (fun x => readField 2 (payload x)) := hp.comp (fastField 2)
  have hm : FastNat (fun x => readTail 3 (payload x)) := hp.comp (fastTail 3)
  let hnn := hn.mul hn
  let hnk := hn.mul hk
  let one := FastNat.const 1
  have hl := hnn.add ((hnk.add hk).add one)
  have hcenter := hl.add (hn.add ((hnn.add hm).add one))
  have hbag := ((hnn.add hn).add hnk).add one
  have hgraph := hcenter.add (((FastNat.const 2).add hn).mul (hcenter.add one))
  have edges := (polyPack hf hp).comp polyEmitGrid
  exact polyIte (hp.comp polyIsEmpty) (polyConst [])
    (polyPack hgraph (polyPack edges (hcenter.add hbag)))

theorem frames_of_filterMap {α β : Type} [BitstringEncoding β] (f : α → Option β)
    (xs : List α) : (xs.flatMap fun x => match f x with
      | none => []
      | some e => delimit (bitEncode e)) = bitEncode (xs.filterMap f) := by
  change _ = (((xs.filterMap f).map bitEncode).map delimit).flatten
  rw [List.map_map]
  induction xs with
  | nil => rfl
  | cons a xs ih => cases e : f a <;> simp [e, ih]

theorem emitInstance_encode (fuel : List Bool) (n k m : ℕ) (es : List (ℕ × ℕ)) :
    emitInstance fuel (bitEncode (n,es,k,m)) =
      bitEncode (instanceOf n k m fuel.length es) := by
  let payload := delimit (encodeNat n) ++ (delimit (bitEncode es) ++
    (delimit (encodeNat k) ++ encodeNat m))
  change emitInstance fuel payload =
    delimit (encodeNat (graphSize n k m)) ++
      (delimit (bitEncode (graphEdges n k m fuel.length es)) ++
        encodeNat (centerSize n k m + budget n k))
  have hgrid :
      emitGrid (delimit fuel ++ payload) = bitEncode (graphEdges n k m fuel.length es) := by
    rw [graphEdges, ← frames_of_filterMap]
    simp only [emitGrid, forVertices, atLoop, emitCode, readField, readTail, codes, List.product,
      List.flatMap_assoc, List.flatMap_map, fieldAt, Function.iterate_succ_apply,
      Function.iterate_zero_apply, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
      payload, decode_encodeNat]
    have hscan : scanEdge (bitEncode es) = edgeFlag es := by
      funext a b
      exact scanEdge_encode es a b
    rw [hscan]
    simp only [edgeAt]
    apply List.flatMap_congr
    intro t _
    apply List.flatMap_congr
    intro a _
    apply List.flatMap_congr
    intro b _
    apply List.flatMap_congr
    intro u _
    apply List.flatMap_congr
    intro c _
    apply List.flatMap_congr
    intro d _
    cases edgeAtBy n k m (edgeFlag es) (t,a,b) (u,c,d) <;> rfl
  have valid : payload.isEmpty = false := by
    dsimp only [payload]
    cases h : encodeNat n <;> rfl
  simp only [emitInstance, valid, Bool.false_eq_true, ite_false, hgrid]
  simp [readField, readTail, fieldAt, Function.iterate_succ_apply, payload, decode_encodeNat]

def reserveCounter (x : List Bool) : List Bool := List.replicate (10 * (x.length + 1)^2) false

theorem polyReserveCounter : IsPolyTime reserveCounter := by
  unfold reserveCounter
  convert polySize (Polynomial.C 10 * (Polynomial.X + 1)^2) using 1
  funext x
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_one]

def reducePathwidth (x : List Bool) : List Bool :=
  emitInstance (reserveCounter x) (cliqueToDensest x)

theorem polyReducePathwidth : IsPolyTime reducePathwidth :=
  polyEmitInstance polyReserveCounter isPolyTime_cliqueToDensest

theorem counter_big {n k l : ℕ} (hn : n ≤ l) (hk : k ≤ l) :
    let q := 10 * (l + 1)^2
    n < q ∧ leftPadding n k < q ∧ rightPadding n (k.choose 2) < q ∧
      2 + n < q ∧ leafSize n k (k.choose 2) < q := by
  have nn := Nat.mul_le_mul hn hn
  have nk := Nat.mul_le_mul hn hk
  have mm : k.choose 2 ≤ l * l := by
    rw [Nat.choose_two_right]
    exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul hk (by omega))
  dsimp [leftPadding, rightPadding, leafSize, centerSize, leftSize]
  constructor
  · nlinarith
  constructor
  · nlinarith
  constructor
  · nlinarith
  constructor <;> nlinarith

theorem sourceGraph_eq {n : ℕ} {bs : List Bool} (hb : bs.length = (pairs n).length) :
    edgeGraph n (edgesOfBits n bs) = toGraph n bs := by
  let table := (pairs n).zip bs
  have keys : (table.map Prod.fst).Nodup := by
    rw [List.map_fst_zip (by omega : (pairs n).length ≤ bs.length)]
    exact pairs_nodup n
  have present (p : ℕ × ℕ) :
      p ∈ edgesOfBits n bs ↔ (p,true) ∈ table := by
    simp only [edgesOfBits, Cslib.Complexity.DensestKSubgraph.Internal.markedEdges,
      List.mem_filterMap]
    constructor
    · rintro ⟨⟨q,b⟩, he, heq⟩
      cases b
      · contradiction
      · cases heq
        exact he
    · exact fun hp => ⟨(p,true), hp, rfl⟩
  have increasing {a b : ℕ} (h : (a,b) ∈ edgesOfBits n bs) : a < b := by
    have he := List.mem_map_of_mem (f := Prod.fst) ((present _).mp h)
    rw [List.map_fst_zip (by omega : (pairs n).length ≤ bs.length)] at he
    exact (mem_pairs.mp he).1
  ext x y
  by_cases he : x = y
  · subst y; exact ⟨fun h => (h.ne rfl).elim, fun h => (h.ne rfl).elim⟩
  have test {a b : ℕ} (hab : a < b) :
      (a,b) ∈ edgesOfBits n bs ↔ adjBits n bs a b = true := by
    rw [present, adjBits, min_eq_left hab.le, max_eq_right hab.le]
    change ((a,b),true) ∈ table ↔ (table.lookup (a,b)).getD false = true
    constructor
    · intro hm
      simp [KGVerify.lookup_of_mem keys hm]
    · cases hl : table.lookup (a,b) with
      | none => simp
      | some b =>
        cases b
        · simp
        · intro _
          obtain ⟨before, after, h, _⟩ := List.lookup_eq_some_iff.mp hl
          simp [h]
  change (x ≠ y ∧ sourceEdge _ x y) ↔ (x ≠ y ∧ adjBits n bs x y = true)
  rw [and_congr_right_iff]
  intro _
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne he) with hlt | hgt
  · simp [sourceEdge, test hlt, show ((y : ℕ),(x : ℕ)) ∉ edgesOfBits n bs from
      fun h => lt_asymm hlt (increasing h)]
  · rw [adjBits_comm]
    simp [sourceEdge, test hgt, show ((x : ℕ),(y : ℕ)) ∉ edgesOfBits n bs from
      fun h => lt_asymm hgt (increasing h)]

theorem reducePathwidth_correct (x : List Bool) :
    cliqueDec x = pathwidthChordalGraphsDec (reducePathwidth x) := by
  classical
  have blank : pathwidthChordalGraphsDec [] = false := rfl
  have rejected : emitInstance (reserveCounter x) [] = [] := rfl
  cases hx : decodeKG x with
  | none =>
    simp only [reducePathwidth, cliqueToDensest, hx, rejected, blank]
    exact (kgDec_of_decodeKG_eq_none (P := fun _ k G => ∃ T, G.IsNClique k T) hx)
  | some p =>
    obtain ⟨k,n,bs⟩ := p
    by_cases hb : bs.length = (pairs n).length
    · have henc := decodeKG_eq_some_iff.mp hx
      have hn : n ≤ x.length := by rw [henc]; simp [encodeKG]; omega
      have hk : k ≤ x.length := by rw [henc]; simp [encodeKG]
      have hbig := counter_big hn hk
      have h := instance_feasible (es := edgesOfBits n bs) (cap := (reserveCounter x).length)
        (by simpa [reserveCounter] using hbig)
      have hw := instance_wf (es := edgesOfBits n bs) (cap := (reserveCounter x).length)
        (by simpa [reserveCounter] using hbig)
      simp only [reducePathwidth, cliqueToDensest, hx, ite_eq_left hb,
        emitInstance_encode, pathwidthChordalGraphsDec, bitDecode_bitEncode]
      apply Bool.eq_iff_iff.mpr
      have hsource : cliqueDec x = true ↔
          bs.length = (pairs n).length ∧ ∃ T, (toGraph n bs).IsNClique k T := by
        rw [henc]
        exact kgDec_encodeKG_eq_true
      rw [hsource,
        decide_eq_true_eq, h, sourceGraph_eq hb, and_iff_right hb, and_iff_right hw]
    · simp only [reducePathwidth, cliqueToDensest, hx, ite_eq_right hb, rejected, blank]
      rw [decodeKG_eq_some_iff.mp hx]
      exact Bool.eq_false_iff.mpr fun ha =>
        hb ((kgDec_encodeKG_eq_true.mp ha).1)

end

/-- **SAT reduces to PATHWIDTH OF CHORDAL GRAPHS.** The reduction is polynomial-time and preserves
the decision on every bit string.

For the underlying NP-hardness result: Gustedt (1993). -/
public theorem satDec_polyManyOneRed_pathwidthChordalGraphs :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec pathwidthChordalGraphsDec
    := by
  obtain ⟨f, hf, he⟩ := Cslib.Complexity.Karp.satDec_polyManyOneRed_cliqueDec
  exact ⟨reducePathwidth ∘ f, hf.comp polyReducePathwidth,
    fun x => (he x).trans (reducePathwidth_correct (f x))⟩

open BitstringEncoding Cslib.Complexity.Karp
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect

public theorem satDec_polyManyOneRed_of_chordal_agreement {L : ComplexityTheory.DecisionProblem}
    (blank : L [] = false)
    (agree : ∀ i, WellFormed i → pathwidthChordalGraphsDec (bitEncode i) = L (bitEncode i)) :
    Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec L := by
  refine satDec_polyManyOneRed_cliqueDec.trans ⟨reducePathwidth, polyReducePathwidth, fun x => ?_⟩
  rw [reducePathwidth_correct, reducePathwidth, cliqueToDensest]
  split
  next k n bits hx =>
    split
    · rw [emitInstance_encode]
      refine agree _ (instance_wf ?_)
      have bounds : n ≤ x.length ∧ k ≤ x.length := by
        rw [decodeKG_eq_some_iff.mp hx]
        simp [encodeKG]
        omega
      simpa [reserveCounter] using counter_big bounds.1 bounds.2
    · exact blank.symm
  next => exact blank.symm

end MetaMathlibExt.Complexity.NPComplete.PathwidthChordalGraphs
