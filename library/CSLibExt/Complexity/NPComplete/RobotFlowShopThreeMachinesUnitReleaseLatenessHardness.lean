/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.RobotFlowShopThreeMachinesUnitReleaseLatenessDefs

import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Block
import CSLibExt.Computability.Complexity.Host
import CSLibExt.Computability.Complexity.Karp.EqualCardinalityPartition
import CSLibExt.Computability.Complexity.Karp.PartitionComplete
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.Copy
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Tactic.Linarith
import MathlibExt.Computability.TuringMachine.Recursive.OfTM2

/-!
# SAT reduces to ROBOT FLOW SHOP, MAXIMUM LATENESS WITH RELEASE DATES `F3;R1|p_ij=1;t_ik;r_i|L_max`

This module proves `satDec_polyManyOneRed_robotFlowShopThreeMachinesUnitReleaseLateness`: SAT
polynomial-time many-one reduces to `F3;R1|p_ij=1;t_ik;r_i|L_max`
(`robotFlowShopThreeMachinesUnitReleaseLatenessDec`).

## References

* [P. Brucker and S. Knust, *Complexity Results for Scheduling Problems: Flow-shop problems with
  transportation times and a single robot* (class `f_1ro`, section `minimal NP-hard`, entry
  `* F3;R1 | p_{ij}=1; t_{ik}; r_i | L_{max}`, credited to Knust 1999)][brucker_knust_f1ro].
* [S. Knust, *Shop-Scheduling Problems with Transportation* (PhD thesis, Universität Osnabrück,
  1999)][knust1999transportation] (not read; unverified).
* [J. Hurink and S. Knust, *Makespan Minimization for Flow-Shop Problems with Transportation Times
  and a Single Robot* (Discrete Applied Mathematics 112 (2001), pp. 199-216)][hurink2001robot]
  (not read; unverified).

## Construction

This binary PARTITION reduction for ordinary NP-hardness is derived here. It reduces binary-coded
PARTITION (`MetaMathlibExt.Complexity.NPComplete.Partition.partitionDec`) to
`robotFlowShopThreeMachinesUnitReleaseLatenessDec` via a single-blocker scheduling gadget, and
composes that reduction with the library's polynomial-time many-one chain from SAT to PARTITION
(`CliqueComplete`, `SubsetSumComplete`, `PartitionComplete`). Because
`robotFlowShopThreeMachinesUnitReleaseLatenessDec` uses binary encoding, a polynomial-time
reduction from binary PARTITION establishes `Cslib.Complexity.PolyManyOneRed`.

Given a PARTITION list `as`, zero entries are removed to obtain `as'`, every remaining entry is
doubled to `ds = as'.map (· * 2)`, and `b = as'.sum` (so `ds.sum = 2 * b` and every `d ∈ ds` is
positive). The gadget has bound `(0, 0)`, one blocker job `(1, 0, b, b + 4)` whose first transport
is forced onto `[b + 1, b + 2)`, and one item job `(d, 0, 0, 2 * b + 4)` per `d ∈ ds` whose first
transport must fit inside `[1, b + 1) ∪ [b + 2, 2 * b + 2)` and whose second transport takes time
`0`. Disjoint transport intervals split `ds` into two subsets of sum at most `b`, hence each equal
to `b`; conversely, a half-sum sublist of `ds` packs into `[1, b + 1)` and its complement into
`[b + 2, 2 * b + 2)`, pipelining operations on `M_1`, `M_2`, `M_3` with distinct unit slots
because every `d ∈ ds` is at least `1`.

On raw bit strings, zero frames are filtered by a finite-state scan (`StreamScan.blocks`),
`Partition.reduceToSubsetSum` computes `(b, ds)`, finite-state scans compute `b + 4` and
`2 * b + 4`, and a 6-stack Turing machine (`EmitItems`) copies `2 * b + 4` into each item job
frame. The bit-stack helper lemmas in `EmitItems` follow the pattern of
`CSLibExt.Computability.Complexity.Karp.WeightedTardyJobs`, and `placeSublist` follows the
two-window placement pattern of `CSLibExt.Computability.Complexity.Karp.FlowShop.Hardness`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.RobotFlowShopThreeMachinesUnitReleaseLateness

open BitstringEncoding ComplexityTheory Computability
open MetaMathlibExt.Complexity.NPComplete.Partition
open RobotFlowShopThreeMachinesWeightedTardiness (IsRobotSchedule)
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop

/-! ### Scheduling gadget and correctness -/

/-- Removing zero entries preserves `PartitionFeasible`. -/
private theorem partitionFeasible_filter_ne_zero (as : List ℕ) :
    PartitionFeasible (as.filter (· != 0)) ↔ PartitionFeasible as := by
  constructor
  · rintro ⟨s, hs, hsum⟩
    refine ⟨s, hs.trans List.filter_sublist, ?_⟩
    rwa [List.sum_filter_bne_zero] at hsum
  · rintro ⟨s, hs, hsum⟩
    refine ⟨s.filter (· != 0), hs.filter _, ?_⟩
    rw [List.sum_filter_bne_zero, List.sum_filter_bne_zero]
    exact hsum

/-- The scheduling gadget for a list `ds` of positive transport times and half-sum `b`: one
blocker job `(1, 0, b, b + 4)` followed by item jobs `(d, 0, 0, 2 * b + 4)`, with lateness bound
`0 = 0 - 0`. -/
private def gadget (ds : List ℕ) (b : ℕ) :
    RobotFlowShopThreeMachinesUnitReleaseLatenessInstance :=
  ((1, 0, b, b + 4) :: ds.map (fun d => (d, 0, 0, 2 * b + 4)), (0, 0))

private theorem gadget_wellFormed (ds : List ℕ) (b : ℕ) : WellFormed (gadget ds b) :=
  List.cons_ne_nil _ _

private theorem gadget_length (ds : List ℕ) (b : ℕ) : (gadget ds b).1.length = ds.length + 1 := by
  simp [gadget]

private theorem gadget_get_zero (ds : List ℕ) (b : ℕ) (h : 0 < (gadget ds b).1.length) :
    (gadget ds b).1.get ⟨0, h⟩ = (1, 0, b, b + 4) := rfl

private theorem gadget_get_succ (ds : List ℕ) (b : ℕ) (k : ℕ)
    (h : k + 1 < (gadget ds b).1.length) :
    (gadget ds b).1.get ⟨k + 1, h⟩ =
      (ds.get ⟨k, by rw [gadget_length] at h; omega⟩, 0, 0, 2 * b + 4) := by
  simp [gadget]

/-- Total length of pairwise disjoint intervals contained in `[lo, hi)` is at most `hi - lo`. -/
private theorem sum_le_window {ι : Type} (S : Finset ι) (t d : ι → ℕ)
    {lo hi : ℕ} (hlo : ∀ k ∈ S, lo ≤ t k) (hhi : ∀ k ∈ S, t k + d k ≤ hi)
    (hdisj : ∀ k ∈ S, ∀ k' ∈ S, k ≠ k' →
      Disjoint (Finset.Ico (t k) (t k + d k)) (Finset.Ico (t k') (t k' + d k'))) :
    ∑ k ∈ S, d k ≤ hi - lo := by
  classical
  let I (k : ι) := Finset.Ico (t k) (t k + d k)
  have hpw : (S : Set ι).PairwiseDisjoint I := fun k hk k' hk' hne => hdisj k hk k' hk' hne
  have hsub : S.biUnion I ⊆ Finset.Ico lo hi := by
    intro z hz
    obtain ⟨k, hk, hz⟩ := Finset.mem_biUnion.mp hz
    obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hz
    exact Finset.mem_Ico.mpr ⟨(hlo k hk).trans h1, h2.trans_le (hhi k hk)⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_biUnion hpw, Nat.card_Ico] at hcard
  simpa [I] using hcard

/-- Soundness of the gadget: any feasible schedule splits `ds` into a sublist summing to `b`. -/
private theorem gadget_backward {ds : List ℕ} {b : ℕ} (hsum : ds.sum = 2 * b)
    (h : RobotFlowShopThreeMachinesUnitReleaseLatenessFeasible (gadget ds b)) :
    ∃ s : List ℕ, s.Sublist ds ∧ s.sum = b := by
  obtain ⟨a, bt, c, e, f, ⟨hstep, _, _, _, hdisjB, _, _⟩, hrel, hdue⟩ := h
  let j₀ : Job (gadget ds b) := ⟨0, by simp [gadget]⟩
  let jk (k : Fin ds.length) : Job (gadget ds b) := ⟨k.1 + 1, by simp [gadget]⟩
  have hg0 : (gadget ds b).1.get j₀ = (1, 0, b, b + 4) := gadget_get_zero ds b _
  have hgk (k : Fin ds.length) : (gadget ds b).1.get (jk k) = (ds.get k, 0, 0, 2 * b + 4) :=
    gadget_get_succ ds b k.1 _
  have hbt0 : bt j₀ = b + 1 := by
    have h0 := hstep j₀
    have hr := hrel j₀
    have hd := hdue j₀
    change a j₀ + 1 ≤ bt j₀ ∧ bt j₀ + ((gadget ds b).1.get j₀).1 ≤ c j₀ ∧ c j₀ + 1 ≤ e j₀ ∧
      e j₀ + ((gadget ds b).1.get j₀).2.1 ≤ f j₀ at h0
    change ((gadget ds b).1.get j₀).2.2.1 ≤ a j₀ at hr
    change f j₀ + 1 + 0 ≤ ((gadget ds b).1.get j₀).2.2.2 + 0 at hd
    rw [hg0] at h0 hr hd
    dsimp only at h0 hr hd
    omega
  let t (k : Fin ds.length) := bt (jk k)
  let d (k : Fin ds.length) := ds.get k
  have hbounds (k : Fin ds.length) : 1 ≤ t k ∧ t k + d k ≤ 2 * b + 2 := by
    have hk := hstep (jk k)
    have hd := hdue (jk k)
    change a (jk k) + 1 ≤ bt (jk k) ∧ bt (jk k) + ((gadget ds b).1.get (jk k)).1 ≤ c (jk k) ∧
      c (jk k) + 1 ≤ e (jk k) ∧ e (jk k) + ((gadget ds b).1.get (jk k)).2.1 ≤ f (jk k) at hk
    change f (jk k) + 1 + 0 ≤ ((gadget ds b).1.get (jk k)).2.2.2 + 0 at hd
    rw [hgk k] at hk hd
    dsimp only at hk hd
    change 1 ≤ bt (jk k) ∧ bt (jk k) + ds.get k ≤ 2 * b + 2
    omega
  have hsplit (k : Fin ds.length) : t k + d k ≤ b + 1 ∨ b + 2 ≤ t k := by
    have hne : j₀ ≠ jk k := by
      intro heq
      have := congrArg Fin.val heq
      simp [j₀, jk] at this
    have hd0 := hdisjB j₀ (jk k) hne
    change Disjoint (Finset.Ico (bt j₀) (bt j₀ + ((gadget ds b).1.get j₀).1))
      (Finset.Ico (bt (jk k)) (bt (jk k) + ((gadget ds b).1.get (jk k)).1)) at hd0
    rw [hg0, hgk k, hbt0] at hd0
    have hnot : b + 1 ∉ Finset.Ico (t k) (t k + d k) :=
      Finset.disjoint_left.mp hd0 (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩)
    rw [Finset.mem_Ico] at hnot
    omega
  have hdisj (k : Fin ds.length) (k' : Fin ds.length) (hne : k ≠ k') :
      Disjoint (Finset.Ico (t k) (t k + d k)) (Finset.Ico (t k') (t k' + d k')) := by
    have hne' : jk k ≠ jk k' := fun heq => hne (Fin.ext (by
      have := congrArg Fin.val heq
      simp only [jk] at this
      omega))
    have hd := hdisjB (jk k) (jk k') hne'
    change Disjoint (Finset.Ico (bt (jk k)) (bt (jk k) + ((gadget ds b).1.get (jk k)).1))
      (Finset.Ico (bt (jk k')) (bt (jk k') + ((gadget ds b).1.get (jk k')).1)) at hd
    rw [hgk k, hgk k'] at hd
    exact hd
  let before (k : Fin ds.length) := t k + d k ≤ b + 1
  let left : Finset (Fin ds.length) := Finset.univ.filter before
  let right : Finset (Fin ds.length) := Finset.univ.filter (fun k => ¬before k)
  have hls : ∑ k ∈ left, d k ≤ b := by
    have hcap := sum_le_window left t d (lo := 1) (hi := b + 1)
      (fun k _ => (hbounds k).1)
      (fun k hk => (Finset.mem_filter.mp hk).2)
      (fun k _ k' _ hne => hdisj k k' hne)
    omega
  have hrs : ∑ k ∈ right, d k ≤ b := by
    have hcap := sum_le_window right t d (lo := b + 2) (hi := 2 * b + 2)
      (fun k hk => (hsplit k).resolve_left (Finset.mem_filter.mp hk).2)
      (fun k _ => (hbounds k).2)
      (fun k _ k' _ hne => hdisj k k' hne)
    omega
  have htot : (∑ k ∈ left, d k) + (∑ k ∈ right, d k) = 2 * b := by
    rw [Finset.sum_filter_add_sum_filter_not Finset.univ before d]
    change (∑ k : Fin ds.length, ds.get k) = 2 * b
    rw [← List.sum_ofFn, List.ofFn_get, hsum]
  let picked := (List.finRange ds.length).filter (fun k => decide (before k))
  have hset : picked.toFinset = left := by
    ext k
    simp [picked, left]
  have hnodup : picked.Nodup := (List.nodup_finRange ds.length).filter _
  have hsub : (picked.map d).Sublist ds := by
    have hs := (List.filter_sublist (p := fun k => decide (before k))
      (l := List.finRange ds.length)).map d
    simpa [d, List.map_get_finRange] using hs
  refine ⟨picked.map d, hsub, ?_⟩
  rw [← List.sum_toFinset d hnodup, hset]
  change ∑ k ∈ left, d k = b
  omega

/-- Pack a sublist `s` of `ds` consecutively into `[l, B)` and its complement into `[r, D)`. -/
private theorem placeSublist {s ds : List ℕ} (hs : s.Sublist ds) {l r B D : ℕ}
    (hr : B ≤ r) (hl : l + s.sum ≤ B) (hrest : r + (ds.sum - s.sum) ≤ D) :
    ∃ t : List ℕ, t.length = ds.length ∧
      (∀ (k : Fin ds.length),
        (l ≤ t.getD k.1 0 ∧ t.getD k.1 0 + ds.get k ≤ B) ∨
        (r ≤ t.getD k.1 0 ∧ t.getD k.1 0 + ds.get k ≤ D)) ∧
      ∀ (k k' : Fin ds.length), k.1 < k'.1 →
        t.getD k.1 0 + ds.get k ≤ t.getD k'.1 0 ∨
        t.getD k'.1 0 + ds.get k' ≤ t.getD k.1 0 := by
  induction hs generalizing l r with
  | slnil =>
    exact ⟨[], rfl, fun k => k.elim0, fun k => k.elim0⟩
  | @cons s ds a hs ih =>
    have hsmall := hs.sum_le_sum (fun _ _ => Nat.zero_le _)
    simp only [List.sum_cons] at hrest
    obtain ⟨t, ht, hwin, hpair⟩ := ih (l := l) (r := r + a) (by omega) hl (by omega)
    refine ⟨r :: t, by simp [ht], ?_, ?_⟩
    · intro k
      refine Fin.cases ?_ ?_ k
      · exact Or.inr ⟨le_rfl, by simp only [Fin.val_zero, List.getD_cons_zero, List.get_eq_getElem,
          List.getElem_cons_zero]; omega⟩
      · intro k'
        simp only [Fin.val_succ, List.getD_cons_succ, List.get_eq_getElem, List.getElem_cons_succ]
        rcases hwin k' with h | h
        · exact Or.inl h
        · exact Or.inr ⟨by omega, h.2⟩
    · intro k
      refine Fin.cases ?_ ?_ k
      · intro k'
        refine Fin.cases (fun h => by simp at h) ?_ k'
        intro j _
        simp only [Fin.val_zero, Fin.val_succ, List.getD_cons_zero, List.getD_cons_succ,
          List.get_eq_getElem, List.getElem_cons_zero, List.getElem_cons_succ]
        rcases hwin j with h | h
        · exact Or.inr (h.2.trans hr)
        · exact Or.inl h.1
      · intro i k'
        refine Fin.cases (fun h => by simp at h) ?_ k'
        intro j hkk
        simp only [Fin.val_succ, List.getD_cons_succ, List.get_eq_getElem, List.getElem_cons_succ]
        exact hpair i j (by simpa using hkk)
  | @cons_cons s ds a hs ih =>
    simp only [List.sum_cons] at hl hrest
    obtain ⟨t, ht, hwin, hpair⟩ := ih (l := l + a) (r := r) hr (by omega) (by omega)
    refine ⟨l :: t, by simp [ht], ?_, ?_⟩
    · intro k
      refine Fin.cases ?_ ?_ k
      · exact Or.inl ⟨le_rfl, by simp only [Fin.val_zero, List.getD_cons_zero, List.get_eq_getElem,
          List.getElem_cons_zero]; omega⟩
      · intro k'
        simp only [Fin.val_succ, List.getD_cons_succ, List.get_eq_getElem, List.getElem_cons_succ]
        rcases hwin k' with h | h
        · exact Or.inl ⟨by omega, h.2⟩
        · exact Or.inr h
    · intro k
      refine Fin.cases ?_ ?_ k
      · intro k'
        refine Fin.cases (fun h => by simp at h) ?_ k'
        intro j _
        simp only [Fin.val_zero, Fin.val_succ, List.getD_cons_zero, List.getD_cons_succ,
          List.get_eq_getElem, List.getElem_cons_zero, List.getElem_cons_succ]
        rcases hwin j with h | h
        · exact Or.inl h.1
        · exact Or.inl (by omega)
      · intro i k'
        refine Fin.cases (fun h => by simp at h) ?_ k'
        intro j hkk
        simp only [Fin.val_succ, List.getD_cons_succ, List.get_eq_getElem, List.getElem_cons_succ]
        exact hpair i j (by simpa using hkk)

private theorem disjoint_Ico_of_sep {x₁ x₂ y₁ y₂ : ℕ} (h : x₂ ≤ y₁ ∨ y₂ ≤ x₁) :
    Disjoint (Finset.Ico x₁ x₂) (Finset.Ico y₁ y₂) := by
  rw [Finset.disjoint_left]
  intro z hz1 hz2
  rw [Finset.mem_Ico] at hz1 hz2
  omega

/-- Completeness of the gadget: for positive `ds` summing to `2 * b`, a sublist summing to `b`
yields a feasible schedule with zero lateness. -/
private theorem gadget_forward {ds : List ℕ} {b : ℕ} (hpos : ∀ d ∈ ds, 1 ≤ d)
    (hsum : ds.sum = 2 * b) (h : ∃ s : List ℕ, s.Sublist ds ∧ s.sum = b) :
    RobotFlowShopThreeMachinesUnitReleaseLatenessFeasible (gadget ds b) := by
  obtain ⟨s, hs, hsb⟩ := h
  obtain ⟨t, _, hwin, hpair⟩ :=
    placeSublist hs (l := 1) (r := b + 2) (B := b + 1) (D := 2 * b + 2)
      (by omega) (by omega) (by omega)
  have hpos' (k : ℕ) (hk : k < ds.length) : 1 ≤ ds.get ⟨k, hk⟩ :=
    hpos (ds.get ⟨k, hk⟩) (List.get_mem ds ⟨k, hk⟩)
  have hwin' (k : ℕ) (hk : k < ds.length) :
      (1 ≤ t.getD k 0 ∧ t.getD k 0 + ds.get ⟨k, hk⟩ ≤ b + 1) ∨
      (b + 2 ≤ t.getD k 0 ∧ t.getD k 0 + ds.get ⟨k, hk⟩ ≤ 2 * b + 2) :=
    hwin ⟨k, hk⟩
  have hsep (k k' : ℕ) (hk : k < ds.length) (hk' : k' < ds.length) (hne : k ≠ k') :
      t.getD k 0 + ds.get ⟨k, hk⟩ ≤ t.getD k' 0 ∨
      t.getD k' 0 + ds.get ⟨k', hk'⟩ ≤ t.getD k 0 := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hpair ⟨k, hk⟩ ⟨k', hk'⟩ hlt
    · exact (hpair ⟨k', hk'⟩ ⟨k, hk⟩ hgt).symm
  let a : Job (gadget ds b) → ℕ := fun j =>
    match j with
    | ⟨0, _⟩ => b
    | ⟨k + 1, _⟩ => t.getD k 0 - 1
  let bt : Job (gadget ds b) → ℕ := fun j =>
    match j with
    | ⟨0, _⟩ => b + 1
    | ⟨k + 1, _⟩ => t.getD k 0
  let c : Job (gadget ds b) → ℕ := fun j =>
    match j with
    | ⟨0, _⟩ => b + 2
    | ⟨k + 1, hk⟩ => t.getD k 0 + ds.get ⟨k, by rw [gadget_length] at hk; omega⟩
  let e : Job (gadget ds b) → ℕ := fun j => c j + 1
  let f : Job (gadget ds b) → ℕ := fun j => c j + 1
  have hta_inj : Function.Injective a := by
    rintro ⟨_ | k, hk⟩ ⟨_ | k', hk'⟩ heq
    · rfl
    · exfalso
      have hk'd : k' < ds.length := by rw [gadget_length] at hk'; omega
      have h1 := hpos' k' hk'd
      rcases hwin' k' hk'd with h | h <;> simp only [a] at heq <;> omega
    · exfalso
      have hkd : k < ds.length := by rw [gadget_length] at hk; omega
      have h1 := hpos' k hkd
      rcases hwin' k hkd with h | h <;> simp only [a] at heq <;> omega
    · congr 1
      by_contra hne
      have hkd : k < ds.length := by rw [gadget_length] at hk; omega
      have hk'd : k' < ds.length := by rw [gadget_length] at hk'; omega
      have hp1 := hpos' k hkd
      have hp2 := hpos' k' hk'd
      have hw1 := hwin' k hkd
      have hw2 := hwin' k' hk'd
      have hs12 := hsep k k' hkd hk'd (by omega)
      simp only [a] at heq
      rcases hw1 with h1 | h1 <;> rcases hw2 with h2 | h2 <;> rcases hs12 with hs | hs <;> omega
  have hc_inj : Function.Injective c := by
    rintro ⟨_ | k, hk⟩ ⟨_ | k', hk'⟩ heq
    · rfl
    · exfalso
      have hk'd : k' < ds.length := by rw [gadget_length] at hk'; omega
      have h1 := hpos' k' hk'd
      rcases hwin' k' hk'd with h | h <;> simp only [c] at heq <;> omega
    · exfalso
      have hkd : k < ds.length := by rw [gadget_length] at hk; omega
      have h1 := hpos' k hkd
      rcases hwin' k hkd with h | h <;> simp only [c] at heq <;> omega
    · congr 1
      by_contra hne
      have hkd : k < ds.length := by rw [gadget_length] at hk; omega
      have hk'd : k' < ds.length := by rw [gadget_length] at hk'; omega
      have hp1 := hpos' k hkd
      have hp2 := hpos' k' hk'd
      have hs12 := hsep k k' hkd hk'd (by omega)
      simp only [c] at heq
      rcases hs12 with hs | hs <;> omega
  have hf_inj : Function.Injective f := fun j j' heq => hc_inj (by dsimp only [f] at heq; omega)
  have ht2 (j : Job (gadget ds b)) : ((gadget ds b).1.get j).2.1 = 0 := by
    rcases j with ⟨_ | k, hk⟩
    · rfl
    · exact congrArg (fun q => q.2.1) (gadget_get_succ ds b k hk)
  refine ⟨a, bt, c, e, f, ⟨?_, hta_inj, hc_inj, hf_inj, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rintro ⟨_ | k, hk⟩
    · change b + 1 ≤ b + 1 ∧ (b + 1) + 1 ≤ b + 2 ∧ (b + 2) + 1 ≤ b + 2 + 1 ∧
        (b + 2 + 1) + 0 ≤ b + 2 + 1
      omega
    · have hkd : k < ds.length := by rw [gadget_length] at hk; omega
      have hg := gadget_get_succ ds b k hk
      have h1 : 1 ≤ t.getD k 0 := by rcases hwin' k hkd with h | h <;> omega
      change a ⟨k + 1, hk⟩ + 1 ≤ bt ⟨k + 1, hk⟩ ∧
        bt ⟨k + 1, hk⟩ + ((gadget ds b).1.get ⟨k + 1, hk⟩).1 ≤ c ⟨k + 1, hk⟩ ∧
        c ⟨k + 1, hk⟩ + 1 ≤ e ⟨k + 1, hk⟩ ∧
        e ⟨k + 1, hk⟩ + ((gadget ds b).1.get ⟨k + 1, hk⟩).2.1 ≤ f ⟨k + 1, hk⟩
      rw [hg]
      simp only [a, bt, c, e, f]
      omega
  · rintro ⟨_ | k, hk⟩ ⟨_ | k', hk'⟩ hne
    · exact absurd rfl hne
    · have hk'd : k' < ds.length := by rw [gadget_length] at hk'; omega
      have hg0 := gadget_get_zero ds b hk
      have hg' := gadget_get_succ ds b k' hk'
      change Disjoint (Finset.Ico (bt ⟨0, hk⟩) (bt ⟨0, hk⟩ + ((gadget ds b).1.get ⟨0, hk⟩).1))
        (Finset.Ico (bt ⟨k' + 1, hk'⟩) (bt ⟨k' + 1, hk'⟩ + ((gadget ds b).1.get ⟨k' + 1, hk'⟩).1))
      rw [hg0, hg']
      apply disjoint_Ico_of_sep
      rcases hwin' k' hk'd with h | h
      · exact Or.inr h.2
      · exact Or.inl h.1
    · have hkd : k < ds.length := by rw [gadget_length] at hk; omega
      have hg0 := gadget_get_zero ds b hk'
      have hg := gadget_get_succ ds b k hk
      change Disjoint
        (Finset.Ico (bt ⟨k + 1, hk⟩) (bt ⟨k + 1, hk⟩ + ((gadget ds b).1.get ⟨k + 1, hk⟩).1))
        (Finset.Ico (bt ⟨0, hk'⟩) (bt ⟨0, hk'⟩ + ((gadget ds b).1.get ⟨0, hk'⟩).1))
      rw [hg, hg0]
      apply disjoint_Ico_of_sep
      rcases hwin' k hkd with h | h
      · exact Or.inl h.2
      · exact Or.inr h.1
    · have hkd : k < ds.length := by rw [gadget_length] at hk; omega
      have hk'd : k' < ds.length := by rw [gadget_length] at hk'; omega
      have hne' : k ≠ k' := fun h => hne (Fin.ext (by simp [h]))
      have hg := gadget_get_succ ds b k hk
      have hg' := gadget_get_succ ds b k' hk'
      change Disjoint
        (Finset.Ico (bt ⟨k + 1, hk⟩) (bt ⟨k + 1, hk⟩ + ((gadget ds b).1.get ⟨k + 1, hk⟩).1))
        (Finset.Ico (bt ⟨k' + 1, hk'⟩) (bt ⟨k' + 1, hk'⟩ + ((gadget ds b).1.get ⟨k' + 1, hk'⟩).1))
      rw [hg, hg']
      exact disjoint_Ico_of_sep (hsep k k' hkd hk'd hne')
  · intro j j' _
    change Disjoint (Finset.Ico (e j) (e j + ((gadget ds b).1.get j).2.1))
      (Finset.Ico (e j') (e j' + ((gadget ds b).1.get j').2.1))
    rw [ht2 j, ht2 j']
    simp
  · intro j j'
    change Disjoint (Finset.Ico (bt j) (bt j + ((gadget ds b).1.get j).1))
      (Finset.Ico (e j') (e j' + ((gadget ds b).1.get j').2.1))
    rw [ht2 j']
    simp
  · rintro ⟨_ | k, hk⟩
    · change b ≤ b
      exact le_rfl
    · have hg := gadget_get_succ ds b k hk
      change ((gadget ds b).1.get ⟨k + 1, hk⟩).2.2.1 ≤ a ⟨k + 1, hk⟩
      rw [hg]
      exact Nat.zero_le _
  · rintro ⟨_ | k, hk⟩
    · change b + 2 + 1 + 1 + 0 ≤ b + 4 + 0
      omega
    · have hkd : k < ds.length := by rw [gadget_length] at hk; omega
      have hg := gadget_get_succ ds b k hk
      have hhi : t.getD k 0 + ds.get ⟨k, hkd⟩ ≤ 2 * b + 2 := by
        rcases hwin' k hkd with h | h <;> omega
      change f ⟨k + 1, hk⟩ + 1 + 0 ≤ ((gadget ds b).1.get ⟨k + 1, hk⟩).2.2.2 + 0
      rw [hg]
      simp only [f, c]
      omega

/-- Exact equivalence between `PartitionFeasible` and feasibility of the gadget on the nonzero
doubled entries. -/
private theorem gadget_feasible (as : List ℕ) :
    let as' := as.filter (· != 0)
    RobotFlowShopThreeMachinesUnitReleaseLatenessFeasible (gadget (as'.map (· * 2)) as'.sum) ↔
      PartitionFeasible as := by
  intro as'
  have hpos : ∀ d ∈ as'.map (· * 2), 1 ≤ d := by
    intro d hd
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hd
    have hne : a ≠ 0 := by simpa using (List.mem_filter.mp ha).2
    omega
  have hsum : (as'.map (· * 2)).sum = 2 * as'.sum := by
    simpa [Nat.mul_comm] using List.sum_map_mul_right as' id 2
  rw [← partitionFeasible_filter_ne_zero as, Partition.feasible_iff_doubled_sublist]
  exact ⟨gadget_backward hsum, gadget_forward hpos hsum⟩

/-! ### Bit-level scans: filtering zeros, incrementing, doubling -/

/-- Drop every empty self-delimiting frame and preserve every nonempty frame. -/
private def stripZerosRaw : List Bool → List Bool :=
  blocks [] (fun b => [true, b]) (fun last => if last.isSome then [false] else [])

private theorem stripZerosRaw_frames (ps : List (List Bool)) :
    stripZerosRaw (ps.map delimit).flatten =
      ((ps.filter (fun p => decide (p ≠ []))).map delimit).flatten := by
  induction ps with
  | nil => simp [stripZerosRaw]
  | cons p ps ih =>
    simp only [List.map_cons, List.flatten_cons]
    unfold stripZerosRaw at ih ⊢
    rw [blocks_frame, ih]
    cases p with
    | nil => simp
    | cons b p =>
      have hne : (b :: p).getLast?.isSome = true := by simp
      simp only [List.nil_append, hne, ↓reduceIte, List.filter_cons, decide_eq_true_eq]
      rw [← Cslib.Complexity.DenseSAT.Converter.delimit_eq]
      simp

/-- Total zero-filtering pass on raw bit strings, preserving undecodable framing. -/
private def stripZeros (x : List Bool) : List Bool :=
  stripZerosRaw x ++ listRejectSuffix x

private theorem polyStripZeros : IsPolyTime stripZeros :=
  polyAppend (polyBlocks _ _ _) polyListRejectSuffix

private theorem bitDecode_stripZeros_some {x : List Bool} {as : List ℕ}
    (h : bitDecode (α := List ℕ) x = some as) :
    bitDecode (α := List ℕ) (stripZeros x) = some (as.filter (· != 0)) := by
  rw [decode_list_nat] at h
  obtain ⟨ps, hps, rfl⟩ := Option.map_eq_some_iff.mp h
  have hx := blocks_decode_sound hps
  have hsf : stripZeros x = ((ps.filter (fun p => decide (p ≠ []))).map delimit).flatten := by
    rw [stripZeros, listRejectSuffix, hps]
    simpa [hx] using stripZerosRaw_frames ps
  rw [hsf, decode_list_nat, undelimitBlocks_flatten_delimit]
  simp only [Option.map_some, Option.some.injEq]
  clear h hps hx hsf
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.filter_cons, List.map_cons]
    have hiff : decide (p ≠ []) = (decodeNat p != 0) := by
      rw [Bool.eq_iff_iff, decide_eq_true_eq, bne_iff_ne, ne_eq, ne_eq, decodeNat_eq_zero_iff]
    rw [hiff]
    cases decodeNat p != 0 <;> simp only [↓reduceIte, Bool.false_eq_true, List.map_cons, ih]

private theorem bitDecode_stripZeros_none {x : List Bool}
    (h : bitDecode (α := List ℕ) x = none) :
    bitDecode (α := List ℕ) (stripZeros x) = none := by
  rw [decode_list_nat, Option.map_eq_none_iff] at h
  rw [stripZeros, listRejectSuffix, h]
  simpa using EqualCardinalityPartition.decode_append_true (stripZerosRaw x)

/-- Little-endian binary increment as a two-state finite-state scan. -/
private def incStep : Bool → Bool → Bool × List Bool
  | true, true => (true, [false])
  | true, false => (false, [true])
  | false, b => (false, [b])

private def incFinish : Bool → List Bool
  | true => [true]
  | false => []

private def incBits : List Bool → List Bool := scan incStep incFinish true

private theorem polyIncBits : IsPolyTime incBits := polyScan incStep incFinish true

private theorem scan_inc_false (l : List Bool) : scan incStep incFinish false l = l := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [scan, incStep, ih]

private theorem incBits_encodeNat (n : ℕ) : incBits (encodeNat n) = encodeNat (n + 1) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h0 : n = 0
    · subst h0
      rfl
    · have hL := TM2Recursive.encodeNat_eq_cons h0
      have hR := TM2Recursive.encodeNat_eq_cons (Nat.succ_ne_zero n)
      rw [hL, hR]
      by_cases hp : n % 2 = 0
      · have h1 : (n + 1) % 2 = 1 := by omega
        have h2 : (n + 1) / 2 = n / 2 := by omega
        have hd0 : decide (n % 2 = 1) = false := by rw [hp]; decide
        have hd1 : decide ((n + 1) % 2 = 1) = true := by rw [h1]; decide
        change incBits (decide (n % 2 = 1) :: encodeNat (n / 2)) =
          decide ((n + 1) % 2 = 1) :: encodeNat ((n + 1) / 2)
        rw [hd0, hd1, h2]
        simp only [incBits, scan, incStep, scan_inc_false, List.singleton_append]
      · have h1 : n % 2 = 1 := by omega
        have h2 : (n + 1) % 2 = 0 := by omega
        have h3 : (n + 1) / 2 = n / 2 + 1 := by omega
        have hd1 : decide (n % 2 = 1) = true := by rw [h1]; decide
        have hd0 : decide ((n + 1) % 2 = 1) = false := by rw [h2]; decide
        have hlt : n / 2 < n := Nat.div_lt_self (by omega) (by decide)
        change incBits (decide (n % 2 = 1) :: encodeNat (n / 2)) =
          decide ((n + 1) % 2 = 1) :: encodeNat ((n + 1) / 2)
        rw [hd1, hd0, h3]
        simp only [incBits, scan, incStep, List.singleton_append]
        exact congrArg (false :: ·) (ih (n / 2) hlt)

/-- Add `4` to a canonically encoded natural number. -/
private def add4Bits (p : List Bool) : List Bool := incBits (incBits (incBits (incBits p)))

private theorem polyAdd4Bits : IsPolyTime add4Bits :=
  ((polyIncBits.comp polyIncBits).comp polyIncBits).comp polyIncBits

private theorem add4Bits_encodeNat (n : ℕ) : add4Bits (encodeNat n) = encodeNat (n + 4) := by
  simp only [add4Bits, incBits_encodeNat]

/-- Double a canonically encoded natural number as a two-state finite-state scan. -/
private def doubleBits : List Bool → List Bool :=
  scan (fun q b => (true, if q then [b] else [false, b])) (fun _ => []) false

private theorem polyDoubleBits : IsPolyTime doubleBits := polyScan _ _ _

private theorem scan_double_true (l : List Bool) :
    scan (fun q b => (true, if q then [b] else [false, b])) (fun _ => []) true l = l := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [scan, ih]

private theorem doubleBits_encodeNat (n : ℕ) : doubleBits (encodeNat n) = encodeNat (2 * n) := by
  by_cases h0 : n = 0
  · subst h0
    rfl
  · rw [TM2Recursive.encodeNat_eq_cons (by omega : 2 * n ≠ 0)]
    have hm : (2 * n) % 2 = 0 := by omega
    have hd : (2 * n) / 2 = n := by omega
    simp only [hm, hd]
    have hne : encodeNat n ≠ [] := by
      intro h
      have := decode_encodeNat n
      rw [h] at this
      exact h0 this.symm
    obtain ⟨b, bs, he⟩ := List.exists_cons_of_ne_nil hne
    rw [he]
    simp [doubleBits, scan, scan_double_true]

/-- Compute `2 * b + 4` on a canonically encoded natural number. -/
private def doubleAdd4Bits (p : List Bool) : List Bool := add4Bits (doubleBits p)

private theorem polyDoubleAdd4Bits : IsPolyTime doubleAdd4Bits :=
  polyDoubleBits.comp polyAdd4Bits

private theorem doubleAdd4Bits_encodeNat (n : ℕ) :
    doubleAdd4Bits (encodeNat n) = encodeNat (2 * n + 4) := by
  rw [doubleAdd4Bits, doubleBits_encodeNat, add4Bits_encodeNat]

/-! ### Multi-stack machine copying the common due date into each item job -/

namespace EmitItems

open Turing Function TM2Program Cslib.Complexity

private def lift₁ (b : Bool) : List Bool := [true, b]

private def lift₂ (b : Bool) : List Bool := [true, true, true, b]

private def itemEntry (p q : List Bool) : List Bool :=
  (p.flatMap lift₂ ++ [true, false, true, false, true, false]) ++ (q.flatMap lift₁ ++ [false])

private theorem itemEntry_eq (p q : List Bool) :
    itemEntry p q = delimit (delimit p ++ [false, false] ++ q) := by
  rw [DenseSAT.Converter.delimit_eq (delimit p ++ [false, false] ++ q),
    DenseSAT.Converter.delimit_eq p]
  simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.flatMap_assoc,
    List.append_assoc, List.append_nil, itemEntry]
  rfl

private theorem itemEntry_length (p q : List Bool) :
    (itemEntry p q).length = 4 * p.length + 2 * q.length + 7 := by
  have h1 (l : List Bool) : (l.flatMap lift₁).length = 2 * l.length := by
    induction l with
    | nil => rfl
    | cons _ l ih => simp only [List.flatMap_cons, lift₁, List.length_append, List.length_cons,
        List.length_nil, ih]; omega
  have h2 (l : List Bool) : (l.flatMap lift₂).length = 4 * l.length := by
    induction l with
    | nil => rfl
    | cons _ l ih => simp only [List.flatMap_cons, lift₂, List.length_append, List.length_cons,
        List.length_nil, ih]; omega
  simp only [itemEntry, List.length_append, List.length_cons, List.length_nil, h1, h2]
  omega

private inductive K | input | due | tmp | part | jobs | out
  deriving DecidableEq

private inductive Lab
  | readDue | moveDue | loop | readPart | revPart | emitPart
  | copyDue | restoreDue | emitDue | output | done
  deriving DecidableEq

private def moveBits (a b : K) (self next : Lab) : TM2.Stmt (fun _ : K => Bool) Lab Bool :=
  moveB a b some id self next

private def readFrame (a b : K) (self next bad : Lab) : TM2.Stmt (fun _ : K => Bool) Lab Bool :=
  FramedCNF.Block.read a b some id self next bad

private def splitBits (s a b : K) (self next : Lab) : TM2.Stmt (fun _ : K => Bool) Lab Bool :=
  splitB s a b some id id self next

private def writeBits (a b : K) (chunk : Bool → List Bool) (suffix : List Bool)
    (self next : Lab) : TM2.Stmt (fun _ : K => Bool) Lab Bool :=
  .peek a (fun _ v => v.isSome) <| .branch id
    (.pop a (fun _ v => v.getD false) <| .branch id
      (emit b (chunk true) self) (emit b (chunk false) self))
    (emit b suffix next)

private def prog : Lab → TM2.Stmt (fun _ : K => Bool) Lab Bool
  | .readDue => readFrame .input .tmp .readDue .moveDue .done
  | .moveDue => moveBits .tmp .due .moveDue .loop
  | .loop => .peek .input (fun _ o => o.isSome) <| .branch id
      (.goto fun _ => .readPart) (.goto fun _ => .output)
  | .readPart => readFrame .input .tmp .readPart .revPart .done
  | .revPart => moveBits .tmp .part .revPart .emitPart
  | .emitPart =>
      writeBits .part .jobs lift₂ [true, false, true, false, true, false] .emitPart .copyDue
  | .copyDue => moveBits .due .tmp .copyDue .restoreDue
  | .restoreDue => splitBits .tmp .due .part .restoreDue .emitDue
  | .emitDue => writeBits .part .jobs lift₁ [false] .emitDue .loop
  | .output => moveBits .jobs .out .output .done
  | .done => .halt

private theorem update_update_eq {S T : K → List Bool} {a b : K} {x y : List Bool}
    (hab : a ≠ b) (ha : T a = x) (hb : T b = y) (hk : ∀ k, k ≠ a → k ≠ b → T k = S k) :
    update (update S a x) b y = T := by
  funext k
  by_cases hka : k = a
  · subst k; simp [ha, hab]
  by_cases hkb : k = b
  · subst k; simp [hb]
  simp [hka, hkb, hk k hka hkb]

private theorem moveBits_run {a b : K} {self next : Lab}
    (hp : prog self = moveBits a b self next) (hab : a ≠ b) (v : Bool) (S : K → List Bool) :
    ∃ v', Run prog ((S a).length + 1) ⟨some self, v, S⟩
      ⟨some next, v', update (update S a []) b ((S a).reverse ++ S b)⟩ := by
  obtain ⟨v', T, hr, ha, hb, hk⟩ := moveB_run hp hab (S a) (S a) [] v S (by simp)
    (by simp [IsBitBlock]) (by simp [EndsBitBlock])
  refine ⟨v', ?_⟩
  convert hr using 2
  exact update_update_eq hab ha (by simpa using hb) hk

private theorem readFrame_run {a b : K} {self next bad : Lab}
    (hp : prog self = readFrame a b self next bad) (hab : a ≠ b)
    (v : Bool) (S : K → List Bool) (p rest : List Bool) (h : S a = delimit p ++ rest) :
    Run prog (p.length + 1) ⟨some self, v, S⟩
      ⟨some next, false, update (update S a rest) b (p.reverse ++ S b)⟩ := by
  obtain ⟨T, hr, ha, hb, hk⟩ :=
    FramedCNF.Block.run_delimit hp hab id (fun _ => rfl) p rest v S (by simpa using h)
  convert hr using 2
  exact update_update_eq hab ha (by simpa using hb) hk

private theorem splitBits_run {s a b : K} {self next : Lab}
    (hp : prog self = splitBits s a b self next) (hsa : s ≠ a) (hsb : s ≠ b)
    (hab : a ≠ b) (v : Bool) (S : K → List Bool) :
    Run prog ((S s).length + 1) ⟨some self, v, S⟩
      ⟨some next, false,
        update (update (update S s []) a ((S s).reverse ++ S a)) b ((S s).reverse ++ S b)⟩ := by
  obtain ⟨T, hr, hs, ha, hb, hk⟩ := splitB_run hp hsa hsb hab id (fun _ => rfl)
    (S s) [] v S (by simp [EndsBitBlock]) (by simp)
  have hk' : ∀ k, k ≠ a → k ≠ b → T k = update S s [] k := by
    intro k hka hkb
    by_cases hks : k = s
    · subst k; simp [hs]
    simp [hks, hk k hks hka hkb]
  convert hr using 2
  exact update_update_eq hab (by simpa [hab] using ha) (by simpa using hb) hk'

private theorem writeBits_run {a b : K} {self next : Lab}
    {chunk : Bool → List Bool} {suffix : List Bool}
    (hp : prog self = writeBits a b chunk suffix self next) (hab : a ≠ b)
    (v : Bool) (S : K → List Bool) :
    Run prog ((S a).length + 1) ⟨some self, v, S⟩
      ⟨some next, false,
        update (update S a []) b (((S a).flatMap chunk ++ suffix).reverse ++ S b)⟩ := by
  generalize hx : S a = xs
  induction xs generalizing v S with
  | nil =>
    apply Run.single
    have hu : update S a [] = S := by rw [← hx, update_eq_self]
    simp [hp, writeBits, TM2.stepAux, hx, hu, emit, stepAux_pushList]
  | cons bit xs ih =>
    let T := update (update S a xs) b ((chunk bit).reverse ++ S b)
    have h₁ : Run prog 1 ⟨some self, v, S⟩ ⟨some self, bit, T⟩ := by
      apply Run.single
      cases bit <;> simp [hp, writeBits, TM2.stepAux, hx, T, emit, stepAux_pushList, hab.symm]
    have h₂ := ih bit T (by simp [T, hab])
    have hr := (h₁.trans h₂).of_eq (Nat.add_comm 1 (xs.length + 1))
    convert hr using 2
    exact update_update_eq hab (by simp [hab])
      (by simp [T, List.reverse_append, List.append_assoc])
      (fun k hka hkb => by simp [T, hka, hkb])

private def st (input due jobs : List Bool) : K → List Bool
  | .input => input
  | .due => due
  | .jobs => jobs
  | _ => []

private theorem round_run (p r q acc : List Bool) (v : Bool) :
    ∃ v', Run prog (3 * p.length + 3 * q.length + 7)
      ⟨some .loop, v, st (delimit p ++ r) q acc⟩
      ⟨some .loop, v', st r q ((itemEntry p q).reverse ++ acc)⟩ := by
  let S := st (delimit p ++ r) q acc
  have h₀ : Run prog 1 ⟨some .loop, v, S⟩ ⟨some .readPart, true, S⟩ := by
    apply Run.single
    cases p <;> rfl
  have h₁ := readFrame_run (self := .readPart) (a := .input) (b := .tmp) (next := .revPart)
    (bad := .done) rfl (by decide) true S p r rfl
  let S₁ := update (update S .input r) .tmp (p.reverse ++ S .tmp)
  obtain ⟨v₂, h₂⟩ := moveBits_run (self := .revPart) (a := .tmp) (b := .part)
    (next := .emitPart) rfl (by decide) false S₁
  let S₂ := update (update S₁ .tmp []) .part ((S₁ .tmp).reverse ++ S₁ .part)
  have h₃ := writeBits_run (self := .emitPart) (a := .part) (b := .jobs) (next := .copyDue)
    (chunk := lift₂) (suffix := [true, false, true, false, true, false]) rfl (by decide) v₂ S₂
  let S₃ := update (update S₂ .part []) .jobs
    (((S₂ .part).flatMap lift₂ ++ [true, false, true, false, true, false]).reverse ++ S₂ .jobs)
  obtain ⟨v₄, h₄⟩ := moveBits_run (self := .copyDue) (a := .due) (b := .tmp)
    (next := .restoreDue) rfl (by decide) false S₃
  let S₄ := update (update S₃ .due []) .tmp ((S₃ .due).reverse ++ S₃ .tmp)
  have h₅ := splitBits_run (self := .restoreDue) (s := .tmp) (a := .due) (b := .part)
    (next := .emitDue) rfl (by decide) (by decide) (by decide) v₄ S₄
  let S₅ := update (update (update S₄ .tmp []) .due ((S₄ .tmp).reverse ++ S₄ .due))
    .part ((S₄ .tmp).reverse ++ S₄ .part)
  have h₆ := writeBits_run (self := .emitDue) (a := .part) (b := .jobs) (next := .loop)
    (chunk := lift₁) (suffix := [false]) rfl (by decide) false S₅
  have hr := h₀.trans h₁ |>.trans h₂ |>.trans h₃ |>.trans h₄ |>.trans h₅ |>.trans h₆
  have htime : 1 + (p.length + 1) + ((S₁ .tmp).length + 1) + ((S₂ .part).length + 1) +
      ((S₃ .due).length + 1) + ((S₄ .tmp).length + 1) + ((S₅ .part).length + 1) =
      3 * p.length + 3 * q.length + 7 := by
    simp only [S₅, S₄, S₃, S₂, S₁, S, st, update_self, update_of_ne, ne_eq, reduceCtorEq,
      not_false_eq_true, List.append_nil, List.reverse_reverse, List.length_reverse]
    omega
  refine ⟨false, ?_⟩
  convert hr.of_eq htime using 2
  funext k
  cases k <;> simp [st, S₅, S₄, S₃, S₂, S₁, S, itemEntry, List.reverse_append, List.append_assoc]

private theorem end_run (q acc : List Bool) (v : Bool) :
    ∃ v' S, RunLe prog (acc.length + 2) ⟨some .loop, v, st [] q acc⟩ ⟨some .done, v', S⟩ ∧
      S .out = acc.reverse := by
  have h₁ : Run prog 1 ⟨some .loop, v, st [] q acc⟩ ⟨some .output, false, st [] q acc⟩ :=
    Run.single rfl
  obtain ⟨v₂, h₂⟩ := moveBits_run (self := .output) (a := .jobs) (b := .out) (next := .done)
    rfl (by decide) false (st [] q acc)
  refine ⟨v₂, _, (h₁.trans h₂).le (by simp [st]; omega), by simp [st]⟩

private def emitItems (x : List Bool) : List Bool :=
  match undelimit x with
  | none => []
  | some (q, r) =>
    match undelimitBlocks r with
    | none => []
    | some ps => ps.flatMap (itemEntry · q)

private theorem loop_run (q : List Bool) : ∀ (n : ℕ) (r acc : List Bool) (v : Bool),
    r.length ≤ n →
    ∃ v' S, RunLe prog (acc.length + 15 * (r.length + 1) * (q.length + 1))
      ⟨some .loop, v, st r q acc⟩ ⟨some .done, v', S⟩ ∧
      S .out = ((undelimitBlocksAux n r).map
        (fun ps => acc.reverse ++ ps.flatMap (itemEntry · q))).getD [] := by
  intro n
  induction n with
  | zero =>
    intro r acc v hn
    obtain rfl : r = [] := List.eq_nil_of_length_eq_zero (by omega)
    obtain ⟨v', S, hr, ho⟩ := end_run q acc v
    exact ⟨v', S, hr.mono (by simp; nlinarith), by simpa [undelimitBlocksAux] using ho⟩
  | succ n ih =>
    intro r acc v hn
    cases r with
    | nil =>
      obtain ⟨v', S, hr, ho⟩ := end_run q acc v
      exact ⟨v', S, hr.mono (by simp; nlinarith), by simpa [undelimitBlocksAux] using ho⟩
    | cons b bs =>
      generalize hr : b :: bs = r at *
      have h₀ : Run prog 1 ⟨some .loop, v, st r q acc⟩ ⟨some .readPart, true, st r q acc⟩ := by
        rw [← hr]; exact Run.single rfl
      have hAux : undelimitBlocksAux (n + 1) r =
          (undelimit r).bind fun p => (undelimitBlocksAux n p.2).map (p.1 :: ·) := by
        rw [← hr]; rfl
      cases hd : undelimit r with
      | none =>
        obtain ⟨v', S, hbad, hk⟩ := FramedCNF.Block.run_none_preserve (M := prog)
          (self := Lab.readPart) (a := K.input) (b := K.tmp) (good := Lab.revPart) (bad := Lab.done)
          rfl (by decide) id (fun _ => rfl) r true (st r q acc) (by simp [st]) hd
        have hout : S .out = [] := hk .out (by decide) (by decide)
        refine ⟨v', S, (h₀.le le_rfl |>.trans hbad).mono (by nlinarith), ?_⟩
        simp [hAux, hd, hout]
      | some pair =>
        obtain ⟨p, r'⟩ := pair
        have he := (Cslib.CookLevin.undelimit_eq_some_iff r p r').1 hd
        rw [he] at hn ⊢
        rw [he] at hAux hd
        have hlen : (delimit p ++ r').length = 2 * p.length + 1 + r'.length := by simp
        obtain ⟨v₁, h₁⟩ := round_run p r' q acc v
        obtain ⟨v₂, S, h₂, ho⟩ := ih r' ((itemEntry p q).reverse ++ acc) v₁ (by omega)
        refine ⟨v₂, S, (h₁.le le_rfl |>.trans h₂).mono ?_, ?_⟩
        · rw [hlen]
          simp only [List.length_append, List.length_reverse, itemEntry_length]
          nlinarith
        · rw [ho, hAux, hd]
          cases h : undelimitBlocksAux n r' <;>
            simp [h, List.reverse_append, List.append_assoc]

private theorem run (x : List Bool) :
    ∃ v S, RunLe prog (18 * (x.length + 1) ^ 2)
      ⟨some .readDue, false, update (fun _ => []) .input x⟩
      ⟨some .done, v, S⟩ ∧ S .out = emitItems x := by
  have hinit : update (fun _ => []) K.input x = st x [] [] := by
    funext k; cases k <;> rfl
  rw [hinit]
  cases h : undelimit x with
  | none =>
    obtain ⟨v, S, hr, hk⟩ := FramedCNF.Block.run_none_preserve (M := prog)
      (self := Lab.readDue) (a := K.input) (b := K.tmp) (good := Lab.moveDue) (bad := Lab.done)
      rfl (by decide) id (fun _ => rfl) x false (st x [] []) (by simp [st]) h
    refine ⟨v, S, hr.mono (by nlinarith), ?_⟩
    simpa [emitItems, h, st] using hk .out (by decide) (by decide)
  | some pair =>
    obtain ⟨q, r⟩ := pair
    obtain rfl := (Cslib.CookLevin.undelimit_eq_some_iff x q r).1 h
    let S := st (delimit q ++ r) [] []
    let T := update (update S .input r) .tmp (q.reverse ++ S .tmp)
    have h₁ := readFrame_run (self := .readDue) (a := .input) (b := .tmp) (next := .moveDue)
      (bad := .done) rfl (by decide) false S q r rfl
    obtain ⟨v₁, h₂⟩ := moveBits_run (self := .moveDue) (a := .tmp) (b := .due) (next := .loop)
      rfl (by decide) false T
    have he : update (update T .tmp []) .due ((T .tmp).reverse ++ T .due) = st r q [] := by
      funext k; cases k <;> simp [T, S, st]
    rw [he] at h₂
    obtain ⟨v₂, U, hr, ho⟩ := loop_run q r.length r [] v₁ le_rfl
    refine ⟨v₂, U, ((h₁.trans h₂).le le_rfl |>.trans hr).mono ?_, ?_⟩
    · simp only [List.length_append, length_delimit, T, S, st, update_self, List.append_nil,
        List.length_reverse, List.length_nil]
      nlinarith
    · rw [ho, emitItems, h]
      simp only [undelimitBlocks]
      cases undelimitBlocksAux r.length r <;> simp

private def ks : List K := [.input, .due, .tmp, .part, .jobs, .out]

private noncomputable instance kFintype : Fintype K :=
  Fintype.ofList ks (fun k => by cases k <;> decide)

private noncomputable instance labFintype : Fintype Lab :=
  Fintype.ofList [.readDue, .moveDue, .loop, .readPart, .revPart, .emitPart,
    .copyDue, .restoreDue, .emitDue, .output, .done]
    (fun l => by cases l <;> decide)

private noncomputable def comp : Host.Comp where
  K := K
  Γ := fun _ => Bool
  L := Lab
  prog := prog
  ks := ks
  ks_nodup := by decide
  mem_ks := fun k => by cases k <;> decide

private theorem polyEmitItems : IsPolyTime emitItems :=
  Host.isPolyTime_reduction (c := comp) (cX := .input) (cO := .out)
    (gX := id) (start := .readDue) (done := .done) (Equiv.refl Bool)
    emitItems (Polynomial.C 18 * (Polynomial.X + 1) ^ 2)
    rfl fun x => by
      obtain ⟨v, S, hr, ho⟩ := run x
      refine ⟨v, S, ?_, ?_⟩
      · change RunLe prog _ ⟨some .readDue, false, update (fun _ => []) .input (x.map id)⟩
          ⟨some .done, v, S⟩
        rw [List.map_id]
        exact hr.mono (by simp)
      · change S .out = (emitItems x).map id
        rwa [List.map_id]

private theorem emitItems_encode (ds : List ℕ) (D : ℕ) :
    emitItems (delimit (encodeNat D) ++ ds.flatMap fun d => delimit (encodeNat d)) =
      bitEncode (ds.map fun d => (d, 0, 0, D)) := by
  have hs : undelimitBlocks (ds.flatMap fun d => delimit (encodeNat d)) =
      some (ds.map encodeNat) := by
    simpa only [List.flatMap_def, List.map_map, Function.comp_def] using
      undelimitBlocks_flatten_delimit (ds.map encodeNat)
  simp only [emitItems, undelimit_delimit, hs]
  clear hs
  change (ds.map encodeNat).flatMap (itemEntry · (encodeNat D)) =
    (((ds.map fun d => (d, 0, 0, D)).map bitEncode).map delimit).flatten
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    simp only [List.map_cons, List.flatMap_cons, List.flatten_cons, ih]
    congr 1
    rw [itemEntry_eq]
    have hjob : delimit (encodeNat d) ++ [false, false] ++ encodeNat D =
        bitEncode ((d, 0, 0, D) : ℕ × ℕ × ℕ × ℕ) := by
      change delimit (encodeNat d) ++ [false, false] ++ encodeNat D =
        delimit (encodeNat d) ++ (delimit [] ++ (delimit [] ++ encodeNat D))
      simp only [delimit, List.cons_append, List.nil_append, List.append_assoc]
    rw [hjob]

end EmitItems

/-! ### Assembling the polynomial-time reduction from PARTITION and SAT -/

/-- Build the encoded gadget from a `Partition.reduceToSubsetSum` output `y = encodeSS ds b`. -/
private def buildGadget (y : List Bool) : List Bool :=
  let bBits := firstFrame y
  let rBits := afterFrame y
  let blocker := delimit ([true, true, false, false] ++ delimit bBits ++ add4Bits bBits)
  let items := EmitItems.emitItems (delimit (doubleAdd4Bits bBits) ++ rBits)
  delimit (blocker ++ items) ++ [false]

private theorem polyBuildGadget : IsPolyTime buildGadget := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hBlocker : IsPolyTime fun y =>
      delimit ([true, true, false, false] ++ delimit (firstFrame y) ++
        add4Bits (firstFrame y)) :=
    (polyAppend (polyAppend (KeyTheorems.PHCollapse.polyConst [true, true, false, false])
      (hF.comp polyDelimit)) (hF.comp polyAdd4Bits)).comp polyDelimit
  have hItems : IsPolyTime fun y =>
      EmitItems.emitItems (delimit (doubleAdd4Bits (firstFrame y)) ++ afterFrame y) :=
    (polyPack (hF.comp polyDoubleAdd4Bits) hA).comp EmitItems.polyEmitItems
  exact polyAppend ((polyAppend hBlocker hItems).comp polyDelimit)
    (KeyTheorems.PHCollapse.polyConst [false])

private theorem buildGadget_encodeSS (ds : List ℕ) (b : ℕ) :
    buildGadget (Cslib.Complexity.Karp.encodeSS ds b) = bitEncode (gadget ds b) := by
  rw [buildGadget, Cslib.Complexity.Karp.encodeSS, firstFrame_delimit, afterFrame_delimit,
    add4Bits_encodeNat, doubleAdd4Bits_encodeNat, EmitItems.emitItems_encode]
  change delimit (delimit ([true, true, false, false] ++ delimit (encodeNat b) ++
      encodeNat (b + 4)) ++ bitEncode (ds.map fun d => (d, 0, 0, 2 * b + 4))) ++ [false] =
    delimit (delimit (bitEncode ((1, 0, b, b + 4) : ℕ × ℕ × ℕ × ℕ)) ++
      bitEncode (ds.map fun d => (d, 0, 0, 2 * b + 4))) ++ bitEncode ((0, 0) : ℕ × ℕ)
  have h1 : [true, true, false, false] ++ delimit (encodeNat b) ++ encodeNat (b + 4) =
      bitEncode ((1, 0, b, b + 4) : ℕ × ℕ × ℕ × ℕ) := by
    have h_quad : bitEncode ((1, 0, b, b + 4) : ℕ × ℕ × ℕ × ℕ) =
        delimit (bitEncode (1 : ℕ)) ++
          (delimit (bitEncode (0 : ℕ)) ++ (delimit (bitEncode b) ++ bitEncode (b + 4))) := rfl
    rw [h_quad]
    have h1' : bitEncode (1 : ℕ) = [true] := rfl
    have h0' : bitEncode (0 : ℕ) = [] := rfl
    rw [h1', h0', BinaryNatEncoding.bitEncode_nat, BinaryNatEncoding.bitEncode_nat]
    simp only [delimit, List.cons_append, List.nil_append]
  rw [h1]
  rfl

/-- Total reduction from PARTITION to `F3;R1|p_ij=1;t_ik;r_i|L_max`: invalid inputs map to `[]`. -/
private def reduceFromPartition (x : List Bool) : List Bool :=
  let y := Partition.reduceToSubsetSum (stripZeros x)
  if (afterFrame y).isEmpty && !(firstFrame y).isEmpty then [] else buildGadget y

private theorem polyReduceFromPartition : IsPolyTime reduceFromPartition := by
  have hy : IsPolyTime (fun x => Partition.reduceToSubsetSum (stripZeros x)) :=
    polyStripZeros.comp Partition.MembershipMachine.isPolyTime_reduceToSubsetSum
  have hBad : IsPolyTime fun y => (afterFrame y).isEmpty && !(firstFrame y).isEmpty :=
    IsPolyTime.combine Bool.and (polyAfterFrame.comp polyIsEmpty)
      (polyNotB (polyFirstFrame.comp polyIsEmpty))
  exact hy.comp (polyIte hBad (KeyTheorems.PHCollapse.polyConst []) polyBuildGadget)

private theorem dec_nil : robotFlowShopThreeMachinesUnitReleaseLatenessDec [] = false := rfl

private theorem reduceFromPartition_correct (x : List Bool) :
    Partition.partitionDec x =
      robotFlowShopThreeMachinesUnitReleaseLatenessDec (reduceFromPartition x) := by
  classical
  cases hd : bitDecode (α := List ℕ) x with
  | none =>
    have hsn := bitDecode_stripZeros_none hd
    have hy : Partition.reduceToSubsetSum (stripZeros x) = Cslib.Complexity.Karp.noSS := by
      simp [Partition.reduceToSubsetSum, hsn]
    have hred : reduceFromPartition x = [] := by
      simp only [reduceFromPartition, hy]
      rfl
    rw [hred, dec_nil]
    simp [Partition.partitionDec, hd]
  | some as =>
    have hss := bitDecode_stripZeros_some hd
    set as' := as.filter (· != 0)
    have hy : Partition.reduceToSubsetSum (stripZeros x) =
        Cslib.Complexity.Karp.encodeSS (as'.map (· * 2)) as'.sum := by
      simp [Partition.reduceToSubsetSum, hss, as']
    have hnotbad : ((afterFrame (Cslib.Complexity.Karp.encodeSS (as'.map (· * 2)) as'.sum)).isEmpty
        && !(firstFrame (Cslib.Complexity.Karp.encodeSS (as'.map (· * 2)) as'.sum)).isEmpty) =
        false := by
      rw [Cslib.Complexity.Karp.encodeSS, firstFrame_delimit, afterFrame_delimit]
      cases as' with
      | nil => rfl
      | cons a tl =>
        simp only [List.map_cons, List.flatMap_cons]
        cases encodeNat (a * 2) <;> rfl
    have hred : reduceFromPartition x = bitEncode (gadget (as'.map (· * 2)) as'.sum) := by
      simp only [reduceFromPartition, hy, hnotbad, Bool.false_eq_true, ↓reduceIte]
      exact buildGadget_encodeSS (as'.map (· * 2)) as'.sum
    rw [hred]
    simp only [Partition.partitionDec, hd, robotFlowShopThreeMachinesUnitReleaseLatenessDec,
      bitDecode_bitEncode]
    rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
    rw [and_iff_right (gadget_wellFormed _ _)]
    exact (gadget_feasible as).symm

private theorem satDec_polyManyOneRed_partition :
    Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec Partition.partitionDec :=
  (((Cslib.Complexity.Karp.satDec_polyManyOneRed_cliqueDec.trans
    Cslib.Complexity.Karp.cliqueDec_polyManyOneRed_indSetDec).trans
    Cslib.Complexity.Karp.indSetDec_polyManyOneRed_vertexCoverDec).trans
    Cslib.Complexity.Karp.vertexCoverDec_polyManyOneRed_subsetSumDec).trans
    Partition.subsetSum_polyManyOneRed_partition

/-- **SAT reduces to ROBOT FLOW SHOP, MAXIMUM LATENESS WITH RELEASE DATES
`F3;R1|p_ij=1;t_ik;r_i|L_max`.** The reduction is polynomial-time and preserves the decision on
every bit string.

For the underlying NP-hardness result: Knust (1999), as recorded by Brucker and Knust; Hurink and
Knust (2001) for the model. -/
public theorem satDec_polyManyOneRed_robotFlowShopThreeMachinesUnitReleaseLateness :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec robotFlowShopThreeMachinesUnitReleaseLatenessDec :=
  satDec_polyManyOneRed_partition.trans
    ⟨reduceFromPartition, polyReduceFromPartition, reduceFromPartition_correct⟩

/-! ### Concrete checks of `reduceFromPartition` on encoded inputs -/

-- Zero total: `[0, 0]` strips to `[]` and emits the single-blocker yes-instance `gadget [] 0`.
example :
    stripZerosRaw (bitEncode ([0, 0] : List ℕ)) = [] ∧
      reduceFromPartition (bitEncode ([0, 0] : List ℕ)) = bitEncode (gadget [] 0) ∧
      robotFlowShopThreeMachinesUnitReleaseLatenessDec
        (reduceFromPartition (bitEncode ([0, 0] : List ℕ))) = true := by
  have hd : bitDecode (α := List ℕ) (bitEncode ([0, 0] : List ℕ)) = some [0, 0] :=
    bitDecode_bitEncode _
  have hss := bitDecode_stripZeros_some hd
  have hy : Partition.reduceToSubsetSum (stripZeros (bitEncode ([0, 0] : List ℕ))) =
      Cslib.Complexity.Karp.encodeSS [] 0 := by
    simp [Partition.reduceToSubsetSum, hss]
  have hred : reduceFromPartition (bitEncode ([0, 0] : List ℕ)) = bitEncode (gadget [] 0) := by
    rw [reduceFromPartition, hy]
    have hnb : ((afterFrame (Cslib.Complexity.Karp.encodeSS [] 0)).isEmpty &&
        !(firstFrame (Cslib.Complexity.Karp.encodeSS [] 0)).isEmpty) = false := by
      rw [Cslib.Complexity.Karp.encodeSS, firstFrame_delimit, afterFrame_delimit]; rfl
    rw [hnb]; exact buildGadget_encodeSS [] 0
  refine ⟨?_, hred, ?_⟩
  · change stripZerosRaw (([[], []] : List (List Bool)).map delimit).flatten = []
    exact stripZerosRaw_frames [[], []]
  · rw [← reduceFromPartition_correct]
    classical
    simp only [Partition.partitionDec, hd, decide_eq_true_eq]
    exact ⟨[], List.nil_sublist _, rfl⟩

-- Valid frame followed by a truncated frame: fails decoding and maps to the rejected `[]`.
example :
    bitDecode (α := List ℕ) (delimit (bitEncode (1 : ℕ)) ++ [true]) = none ∧
      reduceFromPartition (delimit (bitEncode (1 : ℕ)) ++ [true]) = [] ∧
      robotFlowShopThreeMachinesUnitReleaseLatenessDec
        (reduceFromPartition (delimit (bitEncode (1 : ℕ)) ++ [true])) = false := by
  have hd : bitDecode (α := List ℕ) (delimit (bitEncode (1 : ℕ)) ++ [true]) = none := rfl
  have hsn := bitDecode_stripZeros_none hd
  have hy : Partition.reduceToSubsetSum (stripZeros (delimit (bitEncode (1 : ℕ)) ++ [true])) =
      Cslib.Complexity.Karp.noSS := by
    rw [Partition.reduceToSubsetSum, hsn]
  have hred : reduceFromPartition (delimit (bitEncode (1 : ℕ)) ++ [true]) = [] := by
    simp only [reduceFromPartition, hy]; rfl
  exact ⟨hd, hred, by rw [hred]; exact dec_nil⟩

-- Noncanonical positive payload: `[false]` decodes to `2`, is kept by `stripZeros`, and emits the
-- canonical gadget for `[4]` with half-sum `2` (a no-instance); two copies `[2, 2]` emit the
-- canonical gadget for `[4, 4]` with half-sum `4` (a yes-instance).
example :
    stripZerosRaw (delimit [false]) = delimit [false] ∧
      bitDecode (α := List ℕ) (delimit [false]) = some [2] ∧
      reduceFromPartition (delimit [false]) = bitEncode (gadget [4] 2) ∧
      robotFlowShopThreeMachinesUnitReleaseLatenessDec
        (reduceFromPartition (delimit [false])) = false := by
  have hd : bitDecode (α := List ℕ) (delimit [false]) = some [2] := rfl
  have hss := bitDecode_stripZeros_some hd
  have hy : Partition.reduceToSubsetSum (stripZeros (delimit [false])) =
      Cslib.Complexity.Karp.encodeSS [4] 2 := by
    simp [Partition.reduceToSubsetSum, hss]
  have hred : reduceFromPartition (delimit [false]) = bitEncode (gadget [4] 2) := by
    rw [reduceFromPartition, hy]
    have hnb : ((afterFrame (Cslib.Complexity.Karp.encodeSS [4] 2)).isEmpty &&
        !(firstFrame (Cslib.Complexity.Karp.encodeSS [4] 2)).isEmpty) = false := by
      rw [Cslib.Complexity.Karp.encodeSS, firstFrame_delimit, afterFrame_delimit]; rfl
    rw [hnb]; exact buildGadget_encodeSS [4] 2
  refine ⟨?_, hd, hred, ?_⟩
  · simpa using stripZerosRaw_frames [[false]]
  · rw [← reduceFromPartition_correct]
    classical
    simp only [Partition.partitionDec, hd, decide_eq_false_iff_not]
    rintro ⟨s, hs, hsum⟩
    rcases List.sublist_cons_iff.mp hs with hnil | ⟨t, rfl, hsub⟩
    · cases List.sublist_nil.mp hnil; simp at hsum
    · cases List.sublist_nil.mp hsub; simp at hsum

example :
    bitDecode (α := List ℕ) (delimit [false] ++ delimit [false]) = some [2, 2] ∧
      reduceFromPartition (delimit [false] ++ delimit [false]) = bitEncode (gadget [4, 4] 4) ∧
      robotFlowShopThreeMachinesUnitReleaseLatenessDec
        (reduceFromPartition (delimit [false] ++ delimit [false])) = true := by
  have hd : bitDecode (α := List ℕ) (delimit [false] ++ delimit [false]) = some [2, 2] := rfl
  have hss := bitDecode_stripZeros_some hd
  have hy : Partition.reduceToSubsetSum (stripZeros (delimit [false] ++ delimit [false])) =
      Cslib.Complexity.Karp.encodeSS [4, 4] 4 := by
    simp [Partition.reduceToSubsetSum, hss]
  have hred : reduceFromPartition (delimit [false] ++ delimit [false]) =
      bitEncode (gadget [4, 4] 4) := by
    rw [reduceFromPartition, hy]
    have hnb : ((afterFrame (Cslib.Complexity.Karp.encodeSS [4, 4] 4)).isEmpty &&
        !(firstFrame (Cslib.Complexity.Karp.encodeSS [4, 4] 4)).isEmpty) = false := by
      rw [Cslib.Complexity.Karp.encodeSS, firstFrame_delimit, afterFrame_delimit]; rfl
    rw [hnb]; exact buildGadget_encodeSS [4, 4] 4
  refine ⟨hd, hred, ?_⟩
  rw [← reduceFromPartition_correct]
  classical
  simp only [Partition.partitionDec, hd, decide_eq_true_eq]
  exact ⟨[2], List.Sublist.cons_cons 2 (List.nil_sublist _), rfl⟩

-- Exact fit in both scheduling windows: `[1, 2, 3]` doubles to `ds = [2, 4, 6]` with half-sum
-- `b = 6`, filling `[1, 7)` with `2 + 4 = 6` and `[8, 14)` with `6` around blocker `[7, 8)`.
example :
    reduceFromPartition (bitEncode ([1, 2, 3] : List ℕ)) = bitEncode (gadget [2, 4, 6] 6) ∧
      bitDecode (α := RobotFlowShopThreeMachinesUnitReleaseLatenessInstance)
        (reduceFromPartition (bitEncode ([1, 2, 3] : List ℕ))) =
        some ([(1, 0, 6, 10), (2, 0, 0, 16), (4, 0, 0, 16), (6, 0, 0, 16)], (0, 0)) ∧
      robotFlowShopThreeMachinesUnitReleaseLatenessDec
        (reduceFromPartition (bitEncode ([1, 2, 3] : List ℕ))) = true := by
  have hd : bitDecode (α := List ℕ) (bitEncode ([1, 2, 3] : List ℕ)) = some [1, 2, 3] :=
    bitDecode_bitEncode _
  have hss := bitDecode_stripZeros_some hd
  have hy : Partition.reduceToSubsetSum (stripZeros (bitEncode ([1, 2, 3] : List ℕ))) =
      Cslib.Complexity.Karp.encodeSS [2, 4, 6] 6 := by
    simp [Partition.reduceToSubsetSum, hss]
  have hred : reduceFromPartition (bitEncode ([1, 2, 3] : List ℕ)) =
      bitEncode (gadget [2, 4, 6] 6) := by
    rw [reduceFromPartition, hy]
    have hnb : ((afterFrame (Cslib.Complexity.Karp.encodeSS [2, 4, 6] 6)).isEmpty &&
        !(firstFrame (Cslib.Complexity.Karp.encodeSS [2, 4, 6] 6)).isEmpty) = false := by
      rw [Cslib.Complexity.Karp.encodeSS, firstFrame_delimit, afterFrame_delimit]; rfl
    rw [hnb]; exact buildGadget_encodeSS [2, 4, 6] 6
  refine ⟨hred, ?_, ?_⟩
  · rw [hred, bitDecode_bitEncode]; rfl
  · rw [← reduceFromPartition_correct]
    classical
    simp only [Partition.partitionDec, hd, decide_eq_true_eq]
    exact ⟨[1, 2], List.Sublist.cons_cons 1 (List.Sublist.cons_cons 2 (List.nil_sublist _)), rfl⟩

end MetaMathlibExt.Complexity.NPComplete.RobotFlowShopThreeMachinesUnitReleaseLateness
