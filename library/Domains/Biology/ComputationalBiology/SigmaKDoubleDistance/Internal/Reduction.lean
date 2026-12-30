/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.IndependentSetCubicPlanarDefs
public import Domains.Biology.ComputationalBiology.SigmaKDoubleDistance.Internal.Independence
public import Domains.Biology.ComputationalBiology.SigmaKDoubleDistance.Internal.LinearInstance
public import Domains.Biology.ComputationalBiology.SigmaKDoubleDistanceUnboundedNpComplete
import Mathlib.Tactic.Ring

/-!
# The reduction from INDEPENDENT SET on cubic planar graphs

A well-formed instance `(n, E, K)` of INDEPENDENT SET on cubic planar graphs lists the edges of a
simple cubic graph. For cutoff `.finite m` with `m ≥ 3`, it is sent to the circular instance of the
completed network of this graph for polygons of `m + 1` switches, with bound `4 M - 4 (K + 6 |E|)`
on twice the distance, where `M` is the number of switches. The answers agree in the circular layout
and with no restriction on the layout. For linear genomes the reduction uses the linear instance of
the same port permutation, with the same bound. Planarity is not used.
-/

@[expose] public section

namespace Cslib.Bioinformatics.SigmaKDoubleDistance.Internal.Gadget

open MetaMathlibExt.Complexity.NPComplete.IndependentSetCubicPlanar

/-- The `e`-th listed edge of an instance, or `(0, 0)` when there is none. -/
def edgeAt (i : IndependentSetCubicPlanarInstance) (e : ℕ) : ℕ × ℕ := i.2.1.getD e (0, 0)

/-- The indices of the listed edges at the vertex `v`. -/
def incList (i : IndependentSetCubicPlanarInstance) (v : ℕ) : List ℕ :=
  (List.range i.2.1.length).filter fun e => (edgeAt i e).1 = v ∨ (edgeAt i e).2 = v

/-- The tables of the graph of an instance. -/
def cubicOf (i : IndependentSetCubicPlanarInstance) : Cubic where
  nv := i.1
  ne := i.2.1.length
  ends e d := if d = 0 then (edgeAt i e).1 else (edgeAt i e).2
  inc v s := (incList i v).getD s 0

private theorem mem_incList {i : IndependentSetCubicPlanarInstance} {v e : ℕ} :
    e ∈ incList i v ↔ e < i.2.1.length ∧ ((edgeAt i e).1 = v ∨ (edgeAt i e).2 = v) := by
  simp [incList]

private theorem edgeAt_mem {i : IndependentSetCubicPlanarInstance} {e : ℕ} (he : e < i.2.1.length) :
    edgeAt i e ∈ i.2.1 := by
  unfold edgeAt; rw [List.getD_eq_getElem _ _ he]; exact List.getElem_mem he

/-- The end other than `v` of an edge at `v`. -/
private def otherEnd (i : IndependentSetCubicPlanarInstance) (v e : ℕ) : ℕ :=
  if (edgeAt i e).1 = v then (edgeAt i e).2 else (edgeAt i e).1

private theorem graph_adj {i : IndependentSetCubicPlanarInstance} (u w : Fin i.1) :
    (Graph i).Adj u w ↔ u ≠ w ∧ ((u.val, w.val) ∈ i.2.1 ∨ (w.val, u.val) ∈ i.2.1) := by
  simp [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]

/-- **Each vertex of a well-formed instance lies on three listed edges.** -/
private theorem length_incList {i : IndependentSetCubicPlanarInstance}
    (hi : MetaMathlibExt.Complexity.NPComplete.IndependentSetCubicPlanar.WellFormed i) {v : ℕ}
    (hv : v < i.1) : (incList i v).length = 3 := by
  classical
  obtain ⟨⟨hnd, hedge⟩, hreg, -, -, -⟩ := hi
  have hdeg := hreg.degree_eq ⟨v, hv⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree] at hdeg
  have hnodup : (incList i v).Nodup := List.nodup_range.filter _
  rw [← List.toFinset_card_of_nodup hnodup, ← hdeg]
  refine Finset.card_bij (fun e he => (⟨otherEnd i v e, ?_⟩ : Fin i.1)) ?_ ?_ ?_
  · rw [List.mem_toFinset, mem_incList] at he
    obtain ⟨h1, h2, h3, -⟩ := hedge _ (edgeAt_mem he.1)
    unfold otherEnd; split_ifs <;> omega
  · intro e he
    rw [List.mem_toFinset, mem_incList] at he
    rw [SimpleGraph.mem_neighborFinset, graph_adj]
    obtain ⟨h1, h2, h3, -⟩ := hedge _ (edgeAt_mem he.1)
    have hm := edgeAt_mem he.1
    unfold otherEnd
    simp only [ne_eq, Fin.mk.injEq]
    split_ifs with h
    · refine ⟨by omega, .inl ?_⟩
      rw [← h]; exact hm
    · refine ⟨by omega, .inr ?_⟩
      have h' : (edgeAt i e).2 = v := he.2.resolve_left h
      rw [← h']; exact hm
  · intro e he e' he' heq
    rw [List.mem_toFinset, mem_incList] at he he'
    simp only [Fin.mk.injEq] at heq
    have hm := edgeAt_mem he.1
    have hm' := edgeAt_mem he'.1
    have hp : edgeAt i e = edgeAt i e' := by
      obtain ⟨-, -, hne, hrev⟩ := hedge _ hm
      obtain ⟨-, -, hne', hrev'⟩ := hedge _ hm'
      unfold otherEnd at heq
      rcases he.2 with h1 | h1 <;> rcases he'.2 with h2 | h2
      · rw [ite_eq_left h1, ite_eq_left h2] at heq; exact Prod.ext (h1.trans h2.symm) heq
      · rw [ite_eq_left h1, ite_eq_right (by omega)] at heq
        exfalso; apply hrev'
        rw [show ((edgeAt i e').2, (edgeAt i e').1) = edgeAt i e from
          Prod.ext (h2.trans h1.symm) heq.symm]
        exact hm
      · rw [ite_eq_right (by omega), ite_eq_left h2] at heq
        exfalso; apply hrev
        rw [show ((edgeAt i e).2, (edgeAt i e).1) = edgeAt i e' from
          Prod.ext (h1.trans h2.symm) heq]
        exact hm'
      · rw [ite_eq_right (by omega), ite_eq_right (by omega)] at heq
        exact Prod.ext heq (h1.trans h2.symm)
    unfold edgeAt at hp
    rw [List.getD_eq_getElem _ _ he.1, List.getD_eq_getElem _ _ he'.1] at hp
    exact (hnd.getElem_inj_iff).mp hp
  · intro w hw
    rw [SimpleGraph.mem_neighborFinset, graph_adj] at hw
    obtain ⟨hne, h | h⟩ := hw
    · obtain ⟨e, he, hel⟩ := List.getElem_of_mem h
      have hed : edgeAt i e = (v, w.val) := by unfold edgeAt; rw [List.getD_eq_getElem _ _ he, hel]
      refine ⟨e, List.mem_toFinset.mpr (mem_incList.mpr ⟨he, .inl (by rw [hed])⟩), ?_⟩
      apply Fin.ext
      simp [otherEnd, hed]
    · obtain ⟨e, he, hel⟩ := List.getElem_of_mem h
      have hed : edgeAt i e = (w.val, v) := by unfold edgeAt; rw [List.getD_eq_getElem _ _ he, hel]
      refine ⟨e, List.mem_toFinset.mpr (mem_incList.mpr ⟨he, .inr (by rw [hed])⟩), ?_⟩
      apply Fin.ext
      have : w.val ≠ v := fun h' => hne (Fin.ext h'.symm)
      simp [otherEnd, hed, this]

local notation "ISWF" => MetaMathlibExt.Complexity.NPComplete.IndependentSetCubicPlanar.WellFormed

/-- **The tables of a well-formed instance are consistent.** -/
theorem cubicOf_ok {i : IndependentSetCubicPlanarInstance} (hi : ISWF i) : (cubicOf i).Ok := by
  have hedge := hi.1.2
  have hnd := hi.1.1
  have hlen := fun v (hv : v < i.1) => length_incList hi hv
  have hmem : ∀ v s, v < i.1 → s < 3 → (cubicOf i).inc v s ∈ incList i v := by
    intro v s hv hs
    simp only [cubicOf]
    rw [List.getD_eq_getElem _ _ (by rw [hlen v hv]; exact hs)]
    exact List.getElem_mem _
  refine ⟨fun v s hv hs => (mem_incList.mp (hmem v s hv hs)).1, fun e d he hd => ?_,
    fun v s s' hv hs hs' h => ?_, fun e he => ?_, fun v s hv hs => ?_, fun e d he hd => ?_⟩
  · obtain ⟨h1, h2, -, -⟩ := hedge _ (edgeAt_mem he)
    simp only [cubicOf]; split_ifs <;> assumption
  · simp only [cubicOf] at h
    rw [List.getD_eq_getElem _ _ (by rw [hlen v hv]; exact hs),
      List.getD_eq_getElem _ _ (by rw [hlen v hv]; exact hs')] at h
    exact ((List.nodup_range.filter _).getElem_inj_iff).mp h
  · obtain ⟨-, -, h3, -⟩ := hedge _ (edgeAt_mem he)
    simp only [cubicOf, ite_true, one_ne_zero, ite_false]
    exact h3
  · have := (mem_incList.mp (hmem v s hv hs)).2
    simp only [cubicOf, ite_true, one_ne_zero, ite_false]
    exact this
  · have hv : (cubicOf i).ends e d < i.1 := by
      obtain ⟨h1, h2, -, -⟩ := hedge _ (edgeAt_mem he)
      simp only [cubicOf]; split_ifs <;> assumption
    have hm : e ∈ incList i ((cubicOf i).ends e d) := by
      rw [mem_incList]
      refine ⟨he, ?_⟩
      simp only [cubicOf]
      split_ifs <;> simp
    obtain ⟨s, hs, hse⟩ := List.getElem_of_mem hm
    refine ⟨s, by rw [hlen _ hv] at hs; exact hs, ?_⟩
    change (incList i ((cubicOf i).ends e d)).getD s 0 = e
    rw [List.getD_eq_getElem _ _ hs, hse]

/-- For a well-formed instance, the graph has an independent set of at least `K` vertices exactly
when its tables have one. -/
private theorem indep_iff {i : IndependentSetCubicPlanarInstance} (hi : ISWF i) (K : ℕ) :
    (∃ s : Finset (Fin i.1), K ≤ s.card ∧ (Graph i).IsIndepSet (s : Set (Fin i.1))) ↔
      ∃ S, (cubicOf i).Indep S ∧ K ≤ S.card := by
  classical
  have hedge := hi.1.2
  constructor
  · rintro ⟨s, hK, hs⟩
    refine ⟨s.map Fin.valEmbedding, ⟨fun v hv => ?_, fun e he ⟨h0, h1⟩ => ?_⟩, by simpa⟩
    · obtain ⟨w, -, rfl⟩ := Finset.mem_map.mp hv; exact w.isLt
    · obtain ⟨a, ha, hae⟩ := Finset.mem_map.mp h0
      obtain ⟨b, hb, hbe⟩ := Finset.mem_map.mp h1
      simp only [cubicOf, ite_true, one_ne_zero, ite_false, Fin.valEmbedding_apply] at hae hbe
      obtain ⟨-, -, hne, -⟩ := hedge _ (edgeAt_mem he)
      apply hs ha hb (fun h => hne (by rw [← hae, ← hbe, h]))
      rw [graph_adj]
      refine ⟨fun h => hne (by rw [← hae, ← hbe, h]), .inl ?_⟩
      rw [hae, hbe]; exact edgeAt_mem he
  · rintro ⟨S, ⟨hS1, hS2⟩, hK⟩
    refine ⟨Finset.univ.filter fun w : Fin i.1 => w.val ∈ S, ?_, ?_⟩
    · calc K ≤ S.card := hK
        _ = (Finset.univ.filter fun w : Fin i.1 => w.val ∈ S).card := by
          apply Finset.card_bij (fun v hv => (⟨v, hS1 v hv⟩ : Fin i.1))
          · intro v hv; simpa using hv
          · intro v _ w _ h; exact congrArg Fin.val h
          · intro w hw; exact ⟨w.val, by simpa using hw, rfl⟩
    · intro a ha b hb hab hadj
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ha hb
      rw [graph_adj] at hadj
      obtain ⟨-, h | h⟩ := hadj
      · obtain ⟨e, he, hel⟩ := List.getElem_of_mem h
        have hed : edgeAt i e = (a.val, b.val) := by
          unfold edgeAt; rw [List.getD_eq_getElem _ _ he, hel]
        exact hS2 e he ⟨by simp [cubicOf, hed, ha], by simp [cubicOf, hed, hb]⟩
      · obtain ⟨e, he, hel⟩ := List.getElem_of_mem h
        have hed : edgeAt i e = (b.val, a.val) := by
          unfold edgeAt; rw [List.getD_eq_getElem _ _ he, hel]
        exact hS2 e he ⟨by simp [cubicOf, hed, hb], by simp [cubicOf, hed, ha]⟩

/-! ### The reduction -/

open MetaMathlibExt.BitstringEncoding (bitEncode bitDecode)

/-- The circular instance and the bound of the reduction, for cutoff `.finite m`. -/
def red (m : ℕ) (i : IndependentSetCubicPlanarInstance) : InstanceData × ℕ :=
  (portInstance ((cubicOf i).cnodes (m + 1)).length
      (nxL ((cubicOf i).cnodes (m + 1)) (.fill 0 0) ((cubicOf i).cnx (m + 1))),
    4 * ((cubicOf i).cnodes (m + 1)).length - 4 * (i.2.2 + 6 * (cubicOf i).ne))

/-- The linear instance and the bound of the reduction, for cutoff `.finite m`. -/
def redLin (m : ℕ) (i : IndependentSetCubicPlanarInstance) : InstanceData × ℕ :=
  (linInstance ((cubicOf i).cnodes (m + 1)).length
      (nxL ((cubicOf i).cnodes (m + 1)) (.fill 0 0) ((cubicOf i).cnx (m + 1))),
    4 * ((cubicOf i).cnodes (m + 1)).length - 4 * (i.2.2 + 6 * (cubicOf i).ne))

private theorem two_ne_le {G : Cubic} (hG : G.Ok) : 2 * G.ne ≤ 3 * G.nv := by
  classical
  have := Finset.card_le_card_of_injOn (s := Finset.range G.ne ×ˢ Finset.range 2)
    (t := Finset.range (3 * G.nv)) (fun x => 3 * G.ends x.1 x.2 + G.slotAt x.1 x.2) ?_ ?_
  · simp only [Finset.card_product, Finset.card_range] at this
    omega
  · intro x hx
    simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hx
    simp only [Finset.coe_range, Set.mem_Iio]
    have := hG.ends_lt x.1 x.2 hx.1 hx.2
    have := Cubic.slotAt_lt (G := G) (e := x.1) (d := x.2)
    omega
  · intro x hx y hy h
    simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hx hy
    simp only at h
    have h1 := Cubic.slotAt_lt (G := G) (e := x.1) (d := x.2)
    have h2 := Cubic.slotAt_lt (G := G) (e := y.1) (d := y.2)
    have he : G.ends x.1 x.2 = G.ends y.1 y.2 := by omega
    have hs : G.slotAt x.1 x.2 = G.slotAt y.1 y.2 := by omega
    have hx1 := hG.inc_slotAt hx.1 hx.2
    have hy1 := hG.inc_slotAt hy.1 hy.2
    rw [he, hs] at hx1
    have hee : x.1 = y.1 := hx1.symm.trans hy1
    have hdd : x.2 = y.2 := by
      by_contra hne
      have hn := hG.ends_ne _ hy.1
      rw [hee] at he
      have : (x.2 = 0 ∧ y.2 = 1) ∨ (x.2 = 1 ∧ y.2 = 0) := by omega
      rcases this with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · rw [h0, h1] at he; exact hn he
      · rw [h0, h1] at he; exact hn he.symm
    exact Prod.ext hee hdd

private theorem nodes1_length_ge {G : Cubic} {N : ℕ} (hN : 4 ≤ N) :
    24 * G.nv ≤ (G.nodes1 N).length := by
  have hc : ((List.range 3).map fun s => last N s - 3).sum = (6 * N - 14) + (6 * N - 15) +
      (6 * N - 16) := by
    simp only [List.range_succ, List.range_zero, List.nil_append, List.map_append, List.map_cons,
      List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, last]
    omega
  unfold Cubic.nodes1
  simp only [List.length_append, List.length_flatMap, List.length_map, List.length_range,
    List.length_cons, List.length_nil, hc, List.map_const', List.sum_replicate, smul_eq_mul]
  have : 24 ≤ (6 * N - 14) + (6 * N - 15) + (6 * N - 16) := by omega
  have := Nat.mul_le_mul_left G.nv this
  omega

private theorem cnodes_length_ge {G : Cubic} {N : ℕ} :
    2 * (G.nodes1 N).length ≤ (G.cnodes N).length := by
  unfold Cubic.cnodes
  simp only [List.length_append, List.length_map]
  omega

/-- For `m ≥ 3` and a well-formed source instance, the subtraction in the bound is not truncated. -/
private theorem red_bound {m : ℕ} (hm : 3 ≤ m) {i : IndependentSetCubicPlanarInstance}
    (hi : ISWF i) :
    ((4 * ((cubicOf i).cnodes (m + 1)).length - 4 * (i.2.2 + 6 * (cubicOf i).ne) : ℕ) : ℤ) =
      4 * (((cubicOf i).cnodes (m + 1)).length : ℤ) - 4 * (i.2.2 + 6 * (cubicOf i).ne) := by
  have hn1 := nodes1_length_ge (G := cubicOf i) (N := m + 1) (by omega)
  have hn2 := cnodes_length_ge (G := cubicOf i) (N := m + 1)
  have hne := two_ne_le (cubicOf_ok hi)
  have hK : i.2.2 ≤ i.1 := hi.2.2.2.2
  have hnv : (cubicOf i).nv = i.1 := rfl
  rw [Nat.cast_sub (by omega)]
  push_cast; ring

/-- **The reduction is correct with circular genomes and with no restriction on the layout.** For
`m ≥ 3` and a well-formed source instance `i`, INDEPENDENT SET answers yes on `i` exactly when the
threshold problem at cutoff `.finite m` answers yes on `red m i`. -/
theorem red_correct {m : ℕ} (hm : 3 ≤ m) {layout : Layout}
    (hl : layout = .circular ∨ layout = .unrestricted) {i : IndependentSetCubicPlanarInstance}
    (hi : ISWF i) :
    independentSetCubicPlanarDec (bitEncode i) =
      language layout (.finite m) (bitEncode (red m i)) := by
  classical
  have hG := cubicOf_ok hi
  have hwf := wellFormed_portInstance ((polySystemL hm hG).portPerm (.fill 0 0))
  unfold independentSetCubicPlanarDec language red
  simp only [MetaMathlibExt.BitstringEncoding.bitDecode_bitEncode]
  rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq, red_bound hm hi, ← core_iff hm hG,
    ← indep_iff hi]
  constructor
  · rintro ⟨-, h⟩
    refine ⟨?_, h⟩
    rcases hl with rfl | rfl
    · exact hwf
    · exact ⟨hwf.1, hwf.2.1, hwf.2.2.1, hwf.2.2.2.1, hwf.2.2.2.2.1, trivial, trivial⟩
  · rintro ⟨-, h⟩
    exact ⟨hi, h⟩

/-- **The reduction is correct with linear genomes.** For `m ≥ 3` and a well-formed source instance
`i`, INDEPENDENT SET answers yes on `i` exactly when the threshold problem for linear genomes at
cutoff `.finite m` answers yes on `redLin m i`. -/
theorem redLin_correct {m : ℕ} (hm : 3 ≤ m) {i : IndependentSetCubicPlanarInstance}
    (hi : ISWF i) :
    independentSetCubicPlanarDec (bitEncode i) =
      language .linear (.finite m) (bitEncode (redLin m i)) := by
  classical
  have hG := cubicOf_ok hi
  have hP := (polySystemL hm hG).portPerm (.fill 0 0)
  have hwf := wellFormed_linInstance hP
  unfold independentSetCubicPlanarDec language redLin
  simp only [MetaMathlibExt.BitstringEncoding.bitDecode_bitEncode]
  rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq, red_bound hm hi, lin_cost_iff hP,
    ← core_iff hm hG, ← indep_iff hi]
  exact ⟨fun h => ⟨hwf, h.2⟩, fun h => ⟨hi, h.2⟩⟩

end Cslib.Bioinformatics.SigmaKDoubleDistance.Internal.Gadget
