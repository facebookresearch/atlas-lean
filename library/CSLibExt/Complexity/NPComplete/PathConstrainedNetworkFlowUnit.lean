/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.PathConstrainedNetworkFlowUnitDefs
import CSLibExt.Computability.Complexity.Karp.CliqueComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import Mathlib.Data.Nat.Pairing

/-!
# NP-completeness of path-constrained network flow with unit capacities

`pathConstrainedNetworkFlowUnit_npComplete` proves NP membership using a list of path indices.
The verifier checks that the selected paths use distinct arcs, conserve flow at internal
vertices and meet the sink requirement. For NP-hardness, each graph vertex receives a
source-to-sink path. Two such paths share an arc exactly when their vertices are adjacent.

## References

M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [ND34] (p. 215).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PathConstrainedNetworkFlowUnit

open MetaMathlibExt BitstringEncoding ComplexityTheory
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyEncode)
open Cslib.CookLevin Cslib.Complexity.Karp Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.DensestKSubgraph.Internal CliqueCorrect
open MetaMathlibExt.Complexity.NPComplete.PathConstrainedNetworkFlow
  (PathConstrainedNetworkFlowInstance arcs capacity pathFlow PathConstrainedNetworkFlowFeasible)

private abbrev Arc := ℕ × ℕ
private abbrev Instance := PathConstrainedNetworkFlowInstance

private def links {α : Type*} (p : List α) : List (α × α) := p.zip p.tail

private theorem links_cons {α : Type*} (a b : α) (p : List α) :
    links (a :: b :: p) = (a, b) :: links (b :: p) := rfl

private theorem chain_iff_links {r : ℕ → ℕ → Prop} (p : List ℕ) :
    p.IsChain r ↔ ∀ e ∈ links p, r e.1 e.2 := by
  induction p with
  | nil => simp [links]
  | cons a p ih =>
    cases p with
    | nil => simp [links]
    | cons b p => simp [links_cons, List.isChain_cons_cons, ih]

private theorem links_endpoints {α : Type*} {p : List α} {e : α × α}
    (he : e ∈ links p) : e.1 ∈ p ∧ e.2 ∈ p := by
  induction p with
  | nil => simp [links] at he
  | cons a p ih =>
    cases p with
    | nil => simp [links] at he
    | cons b p =>
      rw [links_cons, List.mem_cons] at he
      rcases he with rfl | he
      · simp
      · exact ⟨List.mem_cons_of_mem _ (ih he).1, List.mem_cons_of_mem _ (ih he).2⟩

private theorem links_map {α β : Type*} (f : α → β) (p : List α) :
    links (p.map f) = (links p).map (Prod.map f f) := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    cases p with
    | nil => rfl
    | cons b p => simpa only [List.map_cons, links_cons, Prod.map_def, List.cons.injEq,
        true_and] using ih

private theorem links_nodup {p : List ℕ} (hp : p.Nodup) : (links p).Nodup := by
  induction p with
  | nil => simp [links]
  | cons a p ih =>
    cases p with
    | nil => simp [links]
    | cons b p =>
      rw [links_cons, List.nodup_cons]
      exact ⟨fun h => (List.nodup_cons.mp hp).1 (links_endpoints h).1,
        ih (List.nodup_cons.mp hp).2⟩

private theorem path_condition {i : Instance} {p : List ℕ}
    (h : PathConstrainedNetworkFlow.WellFormed i) (hp : p ∈ i.2.2.2.2.1) :
    (∀ v ∈ p, v < i.1) ∧ p.Nodup ∧ ∀ e ∈ links p, e ∈ arcs i := by
  obtain ⟨hv, _, _, _, _, hn, hc⟩ := h.2.2.2.2.2.1 _ hp
  exact ⟨hv, hn, (chain_iff_links p).mp hc⟩

private def selected (i : Instance) (w : List ℕ) : List (List ℕ) :=
  w.map fun j => i.2.2.2.2.1.getD j []

private def used (i : Instance) (w : List ℕ) : List Arc :=
  (selected i w).flatMap links

private def incoming (es : List Arc) (v : ℕ) : ℕ := (es.map Prod.snd).count v

private def outgoing (es : List Arc) (v : ℕ) : ℕ := (es.map Prod.fst).count v

private def Selection (i : Instance) (w : List ℕ) : Prop :=
  w.Nodup ∧ (∀ j ∈ w, j < i.2.2.2.2.1.length) ∧ (used i w).Nodup ∧
    (∀ v ∈ (used i w).map Prod.fst ++ (used i w).map Prod.snd,
      v ≠ i.2.2.1 → v ≠ i.2.2.2.1 → incoming (used i w) v = outgoing (used i w) v) ∧
    i.2.2.2.2.2 + outgoing (used i w) i.2.2.2.1 ≤ incoming (used i w) i.2.2.2.1

private theorem selected_mem {i : Instance} {w : List ℕ}
    (hw : ∀ j ∈ w, j < i.2.2.2.2.1.length) {p : List ℕ} (hp : p ∈ selected i w) :
    p ∈ i.2.2.2.2.1 := by
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
  simpa only [List.getD_eq_getElem _ _ (hw j hj)] using List.getElem_mem (hw j hj)

private theorem used_mem_arcs {i : Instance} {w : List ℕ}
    (hi : PathConstrainedNetworkFlow.WellFormed i)
    (hw : ∀ j ∈ w, j < i.2.2.2.2.1.length) {e : Arc} (he : e ∈ used i w) :
    e ∈ arcs i := by
  obtain ⟨p, hp, he⟩ := List.mem_flatMap.mp he
  exact (path_condition hi (selected_mem hw hp)).2.2 _ he

private theorem capacity_eq {i : Instance} (hi : WellFormed i) (u v : ℕ) :
    capacity i u v = if (u, v) ∈ arcs i then 1 else 0 := by
  unfold capacity
  cases h : i.2.1.find? (fun a => decide (a.1 = u ∧ a.2.1 = v)) with
  | none =>
    have hn : (u, v) ∉ arcs i := by
      intro hm
      obtain ⟨a, ha, he⟩ := List.mem_map.mp hm
      have hh := List.find?_eq_none.mp h a ha
      exact (by simpa using hh : ¬(a.1 = u ∧ a.2.1 = v)) (Prod.mk.inj he)
    simp [hn]
  | some a =>
    have ha := List.mem_of_find?_eq_some h
    have he : a.1 = u ∧ a.2.1 = v := by simpa using List.find?_some h
    have hm : (u, v) ∈ arcs i := List.mem_map.mpr ⟨a, ha, Prod.ext he.1 he.2⟩
    simp [hm, hi.2 a ha]

private theorem used_count {i : Instance} {w : List ℕ}
    (hi : PathConstrainedNetworkFlow.WellFormed i)
    (hw : ∀ j ∈ w, j < i.2.2.2.2.1.length) (e : Arc) :
    (used i w).count e =
      (w.map fun j => if e ∈ links (i.2.2.2.2.1.getD j []) then 1 else 0).sum := by
  induction w with
  | nil => simp [used, selected]
  | cons j w ih =>
    have hj := hw j (by simp)
    have hp : i.2.2.2.2.1.getD j [] ∈ i.2.2.2.2.1 := by
      rw [List.getD_eq_getElem _ _ hj]
      exact List.getElem_mem hj
    have hn := links_nodup (path_condition hi hp).2.1
    have hc : (links (i.2.2.2.2.1.getD j [])).count e =
        if e ∈ links (i.2.2.2.2.1.getD j []) then 1 else 0 := by
      split
      · rename_i hm
        have hs := List.nodup_iff_count_le_one.mp hn e
        have ht := List.count_pos_iff.mpr hm
        omega
      · exact List.count_eq_zero_of_not_mem ‹_›
    have hh := ih (fun j hj => hw j (List.mem_cons_of_mem _ hj))
    simpa only [used, selected, List.map_cons, List.flatMap_cons, List.count_append,
      List.sum_cons, hc] using congrArg
        (fun n => (if e ∈ links (i.2.2.2.2.1.getD j []) then 1 else 0) + n) hh

private theorem flow_selected {i : Instance} {w : List ℕ}
    (hi : PathConstrainedNetworkFlow.WellFormed i) (hn : w.Nodup)
    (hw : ∀ j ∈ w, j < i.2.2.2.2.1.length) (u v : ℕ) :
    pathFlow i (fun j => if j ∈ w then 1 else 0) u v = (used i w).count (u, v) := by
  rw [used_count hi hw, ← List.sum_toFinset _ hn, pathFlow, Finset.sum_filter]
  have hsub : w.toFinset ⊆ Finset.range i.2.2.2.2.1.length := fun j hj =>
    Finset.mem_range.mpr (hw j (List.mem_toFinset.mp hj))
  rw [← Finset.sum_subset hsub (fun j _ hj => by
    have hn : j ∉ w := fun h => hj (List.mem_toFinset.mpr h)
    simp [hn])]
  apply Finset.sum_congr rfl
  intro j hj
  simp [List.mem_toFinset.mp hj, links]

private theorem sum_incoming (es : List Arc) {n : ℕ}
    (h : ∀ e ∈ es, e.1 < n) (v : ℕ) :
    (∑ u : Fin n, es.count (u.val, v)) = incoming es v := by
  induction es with
  | nil => simp [incoming]
  | cons e es ih =>
    have he := h e (by simp)
    have hs : (∑ u : Fin n, if e = (u.val, v) then 1 else 0) =
        if e.2 = v then 1 else 0 := by
      rw [Finset.sum_eq_single (⟨e.1, he⟩ : Fin n)]
      · simp [Prod.ext_iff]
      · intro u _ hu
        simp only [ite_eq_right_iff, one_ne_zero, imp_false]
        intro eq
        exact hu (Fin.ext (congrArg Prod.fst eq).symm)
      · simp
    simp only [List.count_cons, beq_iff_eq, Finset.sum_add_distrib, incoming, List.map_cons]
    rw [← incoming, ih (fun e he => h e (List.mem_cons_of_mem _ he)), hs]

private theorem sum_outgoing (es : List Arc) {n : ℕ}
    (h : ∀ e ∈ es, e.2 < n) (v : ℕ) :
    (∑ u : Fin n, es.count (v, u.val)) = outgoing es v := by
  have hs (u : Fin n) :
      (es.map Prod.swap).count (u.val, v) = es.count (v, u.val) := by
    simpa using List.count_map_of_injective es Prod.swap Prod.swap_injective (v, u.val)
  rw [← Finset.sum_congr rfl (fun u (_ : u ∈ Finset.univ) => hs u),
    sum_incoming _ (fun e he => by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp he
      exact h a ha)]
  simp [incoming, outgoing, List.map_map, Function.comp_def]

-- A path with positive weight that uses an arc has weight one. Singleton paths contribute
-- no flow, so recording only the support also handles arbitrary weights on them.
private theorem feasible_iff_selection {i : Instance} (hi : WellFormed i) :
    PathConstrainedNetworkFlowFeasible i ↔ ∃ w, Selection i w := by
  classical
  have hs := hi.1.2.2.1
  have ht := hi.1.2.2.2.1
  have hBounds (w : List ℕ) (hw : ∀ j ∈ w, j < i.2.2.2.2.1.length) (e : Arc)
      (he : e ∈ used i w) := hi.1.1.2 e (used_mem_arcs hi.1 hw he)
  have transfer (w : List ℕ) (hn : w.Nodup)
      (hw : ∀ j ∈ w, j < i.2.2.2.2.1.length) :
      let f := fun u v : Fin i.1 => ((pathFlow i (fun j => if j ∈ w then 1 else 0) u v : ℕ) : ℝ)
      (∀ u v, f u v ≤ (capacity i u v : ℝ)) ∧
        (∀ v : Fin i.1, v ≠ ⟨i.2.2.1, hs⟩ → v ≠ ⟨i.2.2.2.1, ht⟩ →
          (∑ u, f u v) = ∑ u, f v u) ∧
        (i.2.2.2.2.2 : ℝ) ≤ (∑ u, f u ⟨i.2.2.2.1, ht⟩) -
          ∑ u, f ⟨i.2.2.2.1, ht⟩ u ↔ Selection i w := by
    dsimp only
    simp only [flow_selected hi.1 hn hw, ← Nat.cast_sum,
      sum_incoming _ (fun e he => (hBounds w hw e he).1),
      sum_outgoing _ (fun e he => (hBounds w hw e he).2.1)]
    rw [le_sub_iff_add_le, ← Nat.cast_add, Nat.cast_le]
    simp only [Nat.cast_le, Nat.cast_inj, Selection, hn, true_and]
    constructor
    · rintro ⟨hc, hb, hr⟩
      refine ⟨hw, List.nodup_iff_count_le_one.mpr ?_, ?_, hr⟩
      · intro e
        by_cases he : e ∈ used i w
        · have hh := hc ⟨e.1, (hBounds w hw e he).1⟩ ⟨e.2, (hBounds w hw e he).2.1⟩
          simpa [capacity_eq hi, used_mem_arcs hi.1 hw he, Prod.eta] using hh
        · simp [List.count_eq_zero_of_not_mem he]
      · intro v hv hvs hvt
        have hvn : v < i.1 := by
          rcases List.mem_append.mp hv with hv | hv
          · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hv
            exact (hBounds w hw e he).1
          · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hv
            exact (hBounds w hw e he).2.1
        exact hb ⟨v, hvn⟩ (fun h => hvs (congrArg Fin.val h))
          (fun h => hvt (congrArg Fin.val h))
    · rintro ⟨_, hc, hb, hr⟩
      refine ⟨?_, ?_, hr⟩
      · intro u v
        rw [capacity_eq hi]
        split
        · exact List.nodup_iff_count_le_one.mp hc _
        · rename_i ha
          exact (List.count_eq_zero_of_not_mem (fun he => ha (used_mem_arcs hi.1 hw he))).le
      · intro v hvs hvt
        by_cases hv : v.val ∈ (used i w).map Prod.fst ++ (used i w).map Prod.snd
        · exact hb _ hv (fun he => hvs (Fin.ext he)) (fun he => hvt (Fin.ext he))
        · simp [incoming, outgoing,
            List.count_eq_zero_of_not_mem (fun h => hv (List.mem_append_right _ h)),
            List.count_eq_zero_of_not_mem (fun h => hv (List.mem_append_left _ h))]
  constructor
  · rintro ⟨hs', ht', g, ⟨_, hcap, hbal⟩, hreq⟩
    let w := (List.range i.2.2.2.2.1.length).filter fun j => 0 < g j
    have hn : w.Nodup := List.nodup_range.filter _
    have hw : ∀ j ∈ w, j < i.2.2.2.2.1.length := by
      intro j hj
      exact List.mem_range.mp (List.mem_filter.mp hj).1
    have hg (u v : Fin i.1) : pathFlow i (fun j => if j ∈ w then 1 else 0) u v =
        pathFlow i g u v := by
      unfold pathFlow
      apply Finset.sum_congr rfl
      intro j hj
      have hle : g j ≤ pathFlow i g u v :=
        Finset.single_le_sum (fun j _ => Nat.zero_le (g j)) hj
      obtain ⟨hj, he⟩ := Finset.mem_filter.mp hj
      have hc := hcap u v
      change ((pathFlow i g u v : ℕ) : ℝ) ≤ (capacity i u v : ℝ) at hc
      have hbound : g j ≤ 1 := hle.trans ((Nat.cast_le.mp hc).trans (by
        rw [capacity_eq hi]
        split <;> omega))
      simp only [w, List.mem_filter, List.mem_range, decide_eq_true_eq,
        Finset.mem_range.mp hj, true_and]
      split <;> omega
    exact ⟨w, (transfer w hn hw).mp ⟨fun u v => by simpa only [hg] using hcap u v,
      fun v hvs hvt => by simpa only [hg] using hbal v hvs hvt,
      by simpa only [hg, fun u => hg u ⟨_, ht⟩, fun v => hg ⟨_, ht⟩ v] using hreq⟩⟩
  · rintro ⟨w, hw⟩
    obtain ⟨hc, hb, hr⟩ := (transfer w hw.1 hw.2.1).mpr hw
    exact ⟨hs, ht, fun j => if j ∈ w then 1 else 0, ⟨fun _ _ => Nat.cast_nonneg _, hc, hb⟩, hr⟩

section PolynomialChecks

variable {α β : Type} [BitstringEncoding α] [BitstringEncoding β]

private theorem rawEq {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun a => decide (f a = g a)) :=
  (hf.pair hg).comp PolyRaw.natEq

private theorem rawLt {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun a => decide (f a < g a)) :=
  (hf.pair hg).comp PolyRaw.natLt

private theorem rawLe {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun a => decide (f a ≤ g a)) :=
  (hf.pair hg).comp (by
    obtain ⟨F, hF, he⟩ := BinaryNatArith.natLe_raw
    exact ⟨F, hF, he⟩)

private theorem rawNot {f : α → Bool} (hf : PolyRaw f) : PolyRaw (fun a => !(f a)) :=
  PolyRaw.boolOp (fun b _ => !b) hf (PolyRaw.const false)

private theorem rawFilter {l : α → List β} {f : α → β → Bool} (hl : PolyRaw l)
    (hf : PolyRaw (fun p : α × β => f p.1 p.2)) :
    PolyRaw (fun a => (l a).filter (f a)) := by
  apply (PolyRaw.listFlatMap (f := fun a b => if f a b then [b] else []) hl
    (PolyRaw.ite hf (PolyRaw.singleton PolyRaw.snd) PolyRaw.nil)).congr
  intro a
  induction l a with
  | nil => rfl
  | cons b bs ih => cases hb : f a b <;> simp [hb, ih]

private theorem rawAll {l : α → List β} {f : α → β → Bool} (hl : PolyRaw l)
    (hf : PolyRaw (fun p : α × β => f p.1 p.2)) :
    PolyRaw (fun a => (l a).all (f a)) := by
  refine (rawEq ((rawFilter (f := fun a b => !(f a b)) hl (rawNot hf)).comp PolyRaw.length)
    (PolyRaw.const 0)).congr fun a => ?_
  rw [Bool.eq_iff_iff]
  simp

private def countBy (eqb : β → β → Bool) (l : List β) (b : β) : ℕ :=
  (l.filter (eqb b)).length

private theorem rawCountBy {eqb : β → β → Bool}
    (heq : PolyRaw (fun p : β × β => eqb p.1 p.2)) :
    PolyRaw (fun p : List β × β => countBy eqb p.1 p.2) :=
  (rawFilter (f := fun p b => eqb p.2 b) PolyRaw.fst
    (( (PolyRaw.fst.comp PolyRaw.snd).pair PolyRaw.snd).comp heq)).comp PolyRaw.length

omit [BitstringEncoding β] in
private theorem countBy_eq [BEq β] [LawfulBEq β] (l : List β) (b : β) :
    countBy (· == ·) l b = l.count b := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases h : a = b
    · subst a
      simpa [countBy, List.count_cons] using congrArg Nat.succ ih
    · simpa [countBy, List.count_cons, h, Ne.symm h] using ih

private theorem rawNodup [BEq β] [LawfulBEq β]
    (heq : PolyRaw (fun p : β × β => p.1 == p.2)) :
    PolyRaw (fun l : List β => l.all (fun b => decide (l.count b ≤ 1))) := by
  refine (rawAll (f := fun l b => decide (countBy (· == ·) l b ≤ 1)) PolyRaw.id
    (rawLe (rawCountBy heq) (PolyRaw.const 1))).congr fun l => by simp [countBy_eq]

omit [BitstringEncoding β] in
private theorem all_count_iff [BEq β] [LawfulBEq β] (l : List β) :
    l.all (fun b => decide (l.count b ≤ 1)) = true ↔ l.Nodup := by
  rw [List.all_eq_true, List.nodup_iff_count_le_one]
  simp only [decide_eq_true_eq]
  exact ⟨fun h b => if hb : b ∈ l then h b hb else
    (List.count_eq_zero_of_not_mem hb).trans_le (by decide), fun h b _ => h b⟩

private theorem rawNatBEq : PolyRaw (fun p : ℕ × ℕ => p.1 == p.2) :=
  PolyRaw.natEq.congr fun p => by apply Bool.eq_iff_iff.mpr; simp

private theorem rawArcBEq : PolyRaw (fun p : Arc × Arc => p.1 == p.2) :=
  (PolyRaw.boolOp Bool.and
    ((PolyRaw.fst.comp PolyRaw.fst).pair (PolyRaw.snd.comp PolyRaw.fst) |>.comp rawNatBEq)
    ((PolyRaw.fst.comp PolyRaw.snd).pair (PolyRaw.snd.comp PolyRaw.snd) |>.comp rawNatBEq)).congr
    fun p => by rcases p with ⟨⟨a, b⟩, ⟨c, d⟩⟩; rfl

private theorem rawTail : PolyRaw (List.tail : List β → List β) :=
  ⟨afterFrame, polyAfterFrame, fun l => by
    cases l <;> simp [PolyRaw.encode_nil, PolyRaw.encode_cons]⟩

private theorem rawLinks : PolyRaw (links (α := ℕ)) := (PolyRaw.id.pair rawTail).comp PolyRaw.zip

private def graphCheck (i : Instance) : Bool :=
  let n := i.1
  let es := arcs i
  let s := i.2.2.1
  let t := i.2.2.2.1
  (es.all fun e => decide (e.1 < n) && decide (e.2 < n) && !(e.1 == e.2)) &&
    (es.all fun e => decide (es.count e ≤ 1)) &&
    (i.2.1.all fun a => a.2.2 == 1) &&
    decide (s < n) && decide (t < n) && !(s == t) &&
    (i.2.2.2.2.1.all fun p =>
      decide (0 < p.length) && (p.all fun v => decide (v < n)) &&
      (p.all fun v => decide (p.count v ≤ 1)) &&
      (links p).all (fun e => decide (0 < es.count e))) &&
    decide (0 < i.2.2.2.2.2)

private theorem graphCheck_iff (i : Instance) : graphCheck i = true ↔ WellFormed i := by
  simp only [graphCheck, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, all_count_iff]
  simp only [List.all_eq_true, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne,
    beq_iff_eq, decide_eq_true_eq, List.count_pos_iff]
  unfold WellFormed PathConstrainedNetworkFlow.WellFormed
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨hE, hN⟩, hC⟩, hs⟩, ht⟩, hst⟩, hp⟩, hr⟩
    refine ⟨⟨⟨hN, fun a ha => and_assoc.mp (hE a ha)⟩,
      fun a ha => (hC a ha).symm ▸ Nat.zero_lt_one,
      hs, ht, hst, ?_, hr⟩, hC⟩
    intro p hm
    obtain ⟨⟨⟨h0, hv⟩, hn⟩, hl⟩ := hp p hm
    cases p with
    | nil => simp at h0
    | cons a p =>
      exact ⟨hv, a, (a :: p).getLast (by simp), rfl, List.getLast?_eq_some_getLast _,
        (all_count_iff _).mp (List.all_eq_true.mpr (fun v hv => decide_eq_true (hn v hv))),
        (chain_iff_links _).mpr hl⟩
  · rintro ⟨⟨⟨hN, hE⟩, _, hs, ht, hst, hp, hr⟩, hC⟩
    refine ⟨⟨⟨⟨⟨⟨⟨fun a ha => and_assoc.mpr (hE a ha), hN⟩, hC⟩, hs⟩, ht⟩, hst⟩, ?_⟩, hr⟩
    intro p hm
    obtain ⟨hv, a, _, ha, _, hn, hl⟩ := hp p hm
    refine ⟨⟨⟨?_, hv⟩, fun v _ => List.nodup_iff_count_le_one.mp hn v⟩,
      (chain_iff_links _).mp hl⟩
    cases p with
    | nil => simp at ha
    | cons a p => simp

private theorem rawGraphCheck : PolyRaw graphCheck := by
  let n := PolyRaw.fst (α := ℕ) (β := List (ℕ × ℕ × ℕ) × ℕ × ℕ × List (List ℕ) × ℕ)
  let r := PolyRaw.snd (α := ℕ) (β := List (ℕ × ℕ × ℕ) × ℕ × ℕ × List (List ℕ) × ℕ)
  let a := r.comp PolyRaw.fst
  let s := (r.comp PolyRaw.snd).comp PolyRaw.fst
  let t := ((r.comp PolyRaw.snd).comp PolyRaw.snd).comp PolyRaw.fst
  let p := (((r.comp PolyRaw.snd).comp PolyRaw.snd).comp PolyRaw.snd).comp PolyRaw.fst
  let k := (((r.comp PolyRaw.snd).comp PolyRaw.snd).comp PolyRaw.snd).comp PolyRaw.snd
  have es : PolyRaw arcs :=
    PolyRaw.listMap a
      ((PolyRaw.snd.comp PolyRaw.fst).pair ((PolyRaw.snd.comp PolyRaw.snd).comp PolyRaw.fst))
  have he := rawAll (f := fun (i : Instance) (e : Arc) =>
      decide (e.1 < i.1) && decide (e.2 < i.1) && !(e.1 == e.2)) es
    (PolyRaw.boolOp Bool.and
      (PolyRaw.boolOp Bool.and
        (rawLt (PolyRaw.snd.comp PolyRaw.fst) (PolyRaw.fst.comp n))
        (rawLt (PolyRaw.snd.comp PolyRaw.snd) (PolyRaw.fst.comp n)))
      (rawNot ((PolyRaw.snd : PolyRaw (fun p : Instance × Arc => p.2)).comp rawNatBEq)))
  have hd := es.comp (rawNodup rawArcBEq)
  have hc := rawAll (f := fun (_ : Instance) (e : ℕ × ℕ × ℕ) => e.2.2 == 1) a
    ((rawEq ((PolyRaw.snd.comp PolyRaw.snd).comp PolyRaw.snd) (PolyRaw.const 1)).congr
      fun _ => by apply Bool.eq_iff_iff.mpr; simp)
  have hp := rawAll (f := fun (i : Instance) (p : List ℕ) =>
      decide (0 < p.length) && (p.all fun v => decide (v < i.1)) &&
      (p.all fun v => decide (p.count v ≤ 1)) &&
      (links p).all (fun e => decide (0 < (arcs i).count e))) p
    (PolyRaw.boolOp Bool.and
      (PolyRaw.boolOp Bool.and
        (PolyRaw.boolOp Bool.and (rawLt (PolyRaw.const 0) (PolyRaw.snd.comp PolyRaw.length))
          (rawAll (f := fun (ip : Instance × List ℕ) v => decide (v < ip.1.1))
            PolyRaw.snd (rawLt PolyRaw.snd ((PolyRaw.fst.comp PolyRaw.fst).comp n))))
        (PolyRaw.snd.comp (rawNodup rawNatBEq)))
      (rawAll (f := fun (ip : Instance × List ℕ) e => decide (0 < (arcs ip.1).count e))
        (PolyRaw.snd.comp rawLinks)
        ((rawLt (PolyRaw.const 0)
          (((PolyRaw.fst.comp PolyRaw.fst).comp es).pair PolyRaw.snd |>.comp
            (rawCountBy rawArcBEq))).congr fun _ => by simp [countBy_eq])))
  exact PolyRaw.boolOp Bool.and (PolyRaw.boolOp Bool.and (PolyRaw.boolOp Bool.and
    (PolyRaw.boolOp Bool.and (PolyRaw.boolOp Bool.and (PolyRaw.boolOp Bool.and
      (PolyRaw.boolOp Bool.and he hd) hc) (rawLt s n)) (rawLt t n))
        (rawNot ((s.pair t).comp rawNatBEq))) hp) (rawLt (PolyRaw.const 0) k)

private theorem rawUsed : PolyRaw (fun p : Instance × List ℕ => used p.1 p.2) := by
  have hpaths : PolyRaw (fun i : Instance => i.2.2.2.2.1) :=
    ((((PolyRaw.snd.comp PolyRaw.snd).comp PolyRaw.snd).comp PolyRaw.snd).comp PolyRaw.fst)
  have hget : PolyRaw (fun p : List (List ℕ) × ℕ => p.1.getD p.2 []) := by
    refine (PolyRaw.dropTakeOne.comp PolyRaw.flatten).congr fun p => ?_
    obtain ⟨l, j⟩ := p
    rw [List.getD_eq_getElem?_getD, ← List.head?_drop]
    cases l.drop j <;> simp
  exact PolyRaw.listFlatMap (f := fun (p : Instance × List ℕ) j =>
    links (p.1.2.2.2.2.1.getD j [])) PolyRaw.snd
    ((((PolyRaw.fst.comp PolyRaw.fst).comp hpaths).pair PolyRaw.snd).comp (hget.comp rawLinks))
    |>.congr fun p => by simp [used, selected, List.flatMap_map]

private theorem rawIncoming : PolyRaw (fun p : List Arc × ℕ => incoming p.1 p.2) :=
  (((PolyRaw.listMap (f := fun _ => Prod.snd) PolyRaw.fst
    (PolyRaw.snd.comp PolyRaw.snd)).pair PolyRaw.snd).comp
    (rawCountBy rawNatBEq)).congr fun _ => by simp [incoming, countBy_eq]

private theorem rawOutgoing : PolyRaw (fun p : List Arc × ℕ => outgoing p.1 p.2) :=
  (((PolyRaw.listMap (f := fun _ => Prod.fst) PolyRaw.fst
    (PolyRaw.snd.comp PolyRaw.fst)).pair PolyRaw.snd).comp
    (rawCountBy rawNatBEq)).congr fun _ => by simp [outgoing, countBy_eq]

private def selectionCheck (i : Instance) (w : List ℕ) : Bool :=
  let us := used i w
  let s := i.2.2.1
  let t := i.2.2.2.1
  (w.all fun j => decide (w.count j ≤ 1)) &&
    (w.all fun j => decide (j < i.2.2.2.2.1.length)) &&
    (us.all fun e => decide (us.count e ≤ 1)) &&
    ((us.map Prod.fst ++ us.map Prod.snd).all fun v =>
      (v == s) || (v == t) || decide (incoming us v = outgoing us v)) &&
    decide (i.2.2.2.2.2 + outgoing us t ≤ incoming us t)

private theorem selectionCheck_iff (i : Instance) (w : List ℕ) :
    selectionCheck i w = true ↔ Selection i w := by
  simp only [selectionCheck, Bool.and_eq_true, all_count_iff]
  simp only [List.all_eq_true, Bool.or_eq_true,
    beq_iff_eq, decide_eq_true_eq, Selection]
  grind

private theorem rawSelectionCheck :
    PolyRaw (fun p : Instance × List ℕ => selectionCheck p.1 p.2) := by
  let r : PolyRaw (fun p : Instance × List ℕ => p.1.2) := PolyRaw.fst.comp PolyRaw.snd
  let s := (r.comp PolyRaw.snd).comp PolyRaw.fst
  let t := ((r.comp PolyRaw.snd).comp PolyRaw.snd).comp PolyRaw.fst
  let ps := (((r.comp PolyRaw.snd).comp PolyRaw.snd).comp PolyRaw.snd).comp PolyRaw.fst
  let k := (((r.comp PolyRaw.snd).comp PolyRaw.snd).comp PolyRaw.snd).comp PolyRaw.snd
  have hrange := rawAll (f := fun (z : Instance × List ℕ) j =>
    decide (j < z.1.2.2.2.2.1.length)) PolyRaw.snd
    (rawLt PolyRaw.snd (PolyRaw.fst.comp (ps.comp PolyRaw.length)))
  have hends := PolyRaw.append
    (PolyRaw.listMap (f := fun _ => Prod.fst) rawUsed (PolyRaw.snd.comp PolyRaw.fst))
    (PolyRaw.listMap (f := fun _ => Prod.snd) rawUsed (PolyRaw.snd.comp PolyRaw.snd))
  have hbal := rawAll (f := fun (z : Instance × List ℕ) v =>
      (v == z.1.2.2.1) || (v == z.1.2.2.2.1) ||
        decide (incoming (used z.1 z.2) v = outgoing (used z.1 z.2) v)) hends
    (PolyRaw.boolOp Bool.or
      (PolyRaw.boolOp Bool.or ((PolyRaw.snd.pair (PolyRaw.fst.comp s)).comp rawNatBEq)
        ((PolyRaw.snd.pair (PolyRaw.fst.comp t)).comp rawNatBEq))
      (rawEq (((PolyRaw.fst.comp rawUsed).pair PolyRaw.snd).comp rawIncoming)
        (((PolyRaw.fst.comp rawUsed).pair PolyRaw.snd).comp rawOutgoing)))
  exact PolyRaw.boolOp Bool.and (PolyRaw.boolOp Bool.and (PolyRaw.boolOp Bool.and
    (PolyRaw.boolOp Bool.and (PolyRaw.snd.comp (rawNodup rawNatBEq)) hrange)
      (rawUsed.comp (rawNodup rawArcBEq))) hbal)
    (rawLe (PolyRaw.natAdd k ((rawUsed.pair t).comp rawOutgoing))
      ((rawUsed.pair t).comp rawIncoming))

private def check (p : Instance × List ℕ) : Bool :=
  graphCheck p.1 && selectionCheck p.1 p.2

private theorem rawCheck : PolyRaw check :=
  PolyRaw.boolOp Bool.and (PolyRaw.fst.comp rawGraphCheck) rawSelectionCheck

end PolynomialChecks

private theorem decoded_paths_length {x : List Bool} {i : Instance}
    (hx : bitDecode x = some i) : i.2.2.2.2.1.length ≤ x.length := by
  obtain ⟨n, a, s, t, p, k⟩ := i
  obtain ⟨xn, x₁, rfl, _, h₁⟩ := decoded_pair_parts hx
  obtain ⟨xa, x₂, rfl, _, h₂⟩ := decoded_pair_parts h₁
  obtain ⟨xs, x₃, rfl, _, h₃⟩ := decoded_pair_parts h₂
  obtain ⟨xt, x₄, rfl, _, h₄⟩ := decoded_pair_parts h₃
  have hp := decoded_fst_list_length_le h₄
  simp only [List.length_append, length_delimit]
  exact hp.trans (by omega)

private theorem verifierPoly :
    IsPolyTime (fun p : List Bool × List Bool =>
      (bitDecode (α := Instance × List ℕ) (delimit p.1 ++ p.2)).elim false check) := by
  have hn := polyCanonical_nat
  have hd := polyDecodable_nat
  have hC : PolyCanonical (Instance × List ℕ) :=
    polyCanonical_prod (polyCanonical_prod hn (polyCanonical_prod
      (polyCanonical_list (polyCanonical_prod hn (polyCanonical_prod hn hn)))
      (polyCanonical_prod hn (polyCanonical_prod hn (polyCanonical_prod
        (polyCanonical_list (polyCanonical_list hn)) hn))))) (polyCanonical_list hn)
  have hD : PolyDecodable (Instance × List ℕ) :=
    polyDecodable_prod (polyDecodable_prod hd (polyDecodable_prod
      (polyDecodable_list (polyDecodable_prod hd (polyDecodable_prod hd hd)))
      (polyDecodable_prod hd (polyDecodable_prod hd (polyDecodable_prod
        (polyDecodable_list (polyDecodable_list hd)) hd))))) (polyDecodable_list hd)
  have pack := PolyRaw.append (PolyRaw.fst.comp (PolyRaw.of_bits polyDelimit)) PolyRaw.snd
  exact pack.isPolyTime.comp (PolyRaw.decodeElim hC hD rawCheck false)

private theorem unit_mem_NP : pathConstrainedNetworkFlowUnitDec ∈ NP := by
  classical
  refine ⟨Polynomial.C 3 * (Polynomial.X + 1) ^ 2, _, verifierPoly, fun x => ?_⟩
  have hPair (w : List Bool) :
      bitDecode (α := Instance × List ℕ) (delimit x ++ w) =
        (bitDecode (α := Instance) x).bind (fun i =>
          (bitDecode (α := List ℕ) w).map (i, ·)) := by
    change (match undelimit (delimit x ++ w) with
      | none => none
      | some (p, q) => _) = _
    rw [undelimit_delimit]
    dsimp only
    cases bitDecode (α := Instance) x <;> cases bitDecode (α := List ℕ) w <;> rfl
  simp only [hPair, pathConstrainedNetworkFlowUnitDec]
  cases hx : bitDecode (α := Instance) x with
  | none => simp
  | some i =>
    simp only [decide_eq_true_eq, Option.bind_some]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨w, hs⟩ := (feasible_iff_selection hw).mp hf
      refine ⟨bitEncode w, ?_, ?_⟩
      · have hn := decoded_paths_length hx
        have hl : w.length ≤ x.length := by
          rw [← List.toFinset_card_of_nodup hs.1]
          exact (Finset.card_le_card (t := Finset.range _) (fun j hj =>
            Finset.mem_range.mpr (hs.2.1 j (List.mem_toFinset.mp hj)))).trans
            (by simpa using hn)
        have hsize := list_nat_encode_length_le w x.length (fun j hj =>
          Nat.size_le.mpr (((hs.2.1 j hj).trans_le hn).trans Nat.lt_two_pow_self))
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
          Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
        exact hsize.trans (by
          have hb := Nat.mul_le_mul_right (2 * x.length + 1) hl
          nlinarith)
      · simp [check, graphCheck_iff, selectionCheck_iff, hw, hs, bitDecode_bitEncode]
    · rintro ⟨w, _, hv⟩
      cases hw : bitDecode (α := List ℕ) w with
      | none => simp [hw] at hv
      | some a =>
        have h := (Bool.and_eq_true_iff.mp (by simpa [hw, check] using hv :
          graphCheck i && selectionCheck i a = true))
        have hi := (graphCheck_iff i).mp h.1
        exact ⟨hi, (feasible_iff_selection hi).mpr ⟨a, (selectionCheck_iff i a).mp h.2⟩⟩

section IndependentSet

private inductive Vertex
  | source
  | sink
  | start (i : ℕ)
  | entry (e : Arc)
  | exit (e : Arc)
  | next (i : ℕ) (e : Arc)
  deriving DecidableEq

private def pairCode (e : Arc) : ℕ := Nat.pair e.1 e.2

private def vertexCode : Vertex → ℕ
  | .source => 0
  | .sink => 1
  | .start i => 4 * i + 2
  | .entry e => 4 * pairCode e + 3
  | .exit e => 4 * pairCode e + 4
  | .next i e => 4 * Nat.pair i (pairCode e) + 5

private theorem pairCode_injective : Function.Injective pairCode := by
  intro a b h
  simpa [pairCode] using congrArg Nat.unpair h

private theorem vertexCode_injective : Function.Injective vertexCode := by
  intro a b h
  cases a <;> cases b <;> simp only [vertexCode] at h
  all_goals first
    | rfl
    | congr 1
      omega
    | apply congrArg Vertex.entry
      exact pairCode_injective (by omega)
    | apply congrArg Vertex.exit
      exact pairCode_injective (by omega)
    | rename_i i e j f
      have he : Nat.pair i (pairCode e) = Nat.pair j (pairCode f) := by omega
      have hh : (i, pairCode e) = (j, pairCode f) := by
        simpa using congrArg Nat.unpair he
      rw [(Prod.mk.inj hh).1, pairCode_injective (Prod.mk.inj hh).2]

private def touches (i : ℕ) (e : Arc) : Prop := i = e.1 ∨ i = e.2

private instance instDecidableTouches (i : ℕ) (e : Arc) : Decidable (touches i e) :=
  inferInstanceAs (Decidable (i = e.1 ∨ i = e.2))

-- Only the entry-to-exit arc is shared. The next vertex belongs to this route alone.
private def visit (i : ℕ) (e : Arc) : List Vertex :=
  if touches i e then [.entry e, .exit e, .next i e] else []

private def trace (E : List Arc) (i : ℕ) : List Vertex :=
  .source :: .start i :: (E.flatMap (visit i) ++ [.sink])

private def route (E : List Arc) (i : ℕ) : List ℕ :=
  (trace E i).map vertexCode

private theorem visit_mem {i : ℕ} {e : Arc} {a : Vertex} :
    a ∈ visit i e ↔ touches i e ∧
      (a = .entry e ∨ a = .exit e ∨ a = .next i e) := by
  by_cases h : touches i e <;> simp [visit, h]

private theorem trace_start_mem {E : List Arc} {i j : ℕ}
    (h : Vertex.start i ∈ trace E j) : i = j := by
  simpa [trace, List.mem_flatMap, visit_mem] using h

private theorem trace_next_mem {E : List Arc} {i j : ℕ} {e : Arc}
    (h : Vertex.next i e ∈ trace E j) : i = j := by
  simp only [trace, List.mem_cons, List.mem_append, List.mem_flatMap,
    visit_mem, Vertex.next.injEq, reduceCtorEq, false_or, or_false, List.not_mem_nil] at h
  obtain ⟨f, hf, _, h, _⟩ := h
  exact h

private theorem trace_entry_mem {E : List Arc} {i : ℕ} {e : Arc}
    (h : Vertex.entry e ∈ trace E i) : e ∈ E ∧ touches i e := by
  simpa [trace, List.mem_flatMap, visit_mem, and_assoc] using h

private theorem trace_nodup {E : List Arc} (hE : E.Nodup) (i : ℕ) : (trace E i).Nodup := by
  have hd : (E.flatMap (visit i)).Nodup := by
    induction E with
    | nil => simp
    | cons e E ih =>
      obtain ⟨he, hE⟩ := List.nodup_cons.mp hE
      rw [List.flatMap_cons, List.nodup_append]
      refine ⟨?_, ih hE, ?_⟩
      · by_cases h : touches i e <;> simp [visit, h]
      · intro a ha b hb hab
        subst b
        obtain ⟨f, hf, hb⟩ := List.mem_flatMap.mp hb
        obtain ⟨_, ha⟩ := visit_mem.mp ha
        obtain ⟨_, hb⟩ := visit_mem.mp hb
        have hef : e ≠ f := fun h => he (h ▸ hf)
        rcases ha with rfl | rfl | rfl <;> simp [hef] at hb
  simp [trace, List.nodup_append, List.mem_flatMap, visit_mem, hd]
  grind

private def Owns (i : ℕ) : Vertex → Prop
  | .start j => i = j
  | .next j _ => i = j
  | _ => False

private theorem owned_trace {E : List Arc} {i j : ℕ} {a : Vertex}
    (hi : Owns i a) (hj : a ∈ trace E j) : i = j := by
  cases a with
  | start k => exact hi.trans (trace_start_mem hj)
  | next k e => exact hi.trans (trace_next_mem hj)
  | source | sink | entry | exit => exact False.elim hi

private theorem trace_links {E : List Arc} {i : ℕ} {a b : Vertex}
    (h : (a, b) ∈ links (trace E i)) :
    Owns i a ∨ Owns i b ∨ ∃ e ∈ E, touches i e ∧ a = .entry e ∧ b = .exit e := by
  have aux (R : List Arc) (v : Vertex) (hv : Owns i v) :
      ∀ a b, (a, b) ∈ links (v :: (R.flatMap (visit i) ++ [.sink])) →
        Owns i a ∨ Owns i b ∨ ∃ e ∈ R, touches i e ∧ a = .entry e ∧ b = .exit e := by
    induction R generalizing v with
    | nil =>
      intro a b hab
      have he : a = v ∧ b = .sink := by simpa [links] using hab
      exact Or.inl (he.1.symm ▸ hv)
    | cons e R ih =>
      intro a b hab
      by_cases he : touches i e
      · simp only [List.flatMap_cons, visit, he, ↓reduceIte, List.cons_append, links_cons,
          List.mem_cons, Prod.mk.injEq] at hab
        rcases hab with h | h | h | h
        · exact Or.inl (h.1.symm ▸ hv)
        · exact Or.inr (Or.inr ⟨e, by simp, he, h.1, h.2⟩)
        · exact Or.inr (Or.inl (by simp [h.2, Owns]))
        · rcases ih (.next i e) rfl a b h with h | h | ⟨f, hf, h⟩
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr ⟨f, List.mem_cons_of_mem _ hf, h⟩)
      · simp only [List.flatMap_cons, visit, he, ↓reduceIte, List.nil_append] at hab
        rcases ih v hv a b hab with h | h | ⟨f, hf, h⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr ⟨f, List.mem_cons_of_mem _ hf, h⟩)
  simp only [trace, links_cons, List.mem_cons, Prod.mk.injEq] at h
  rcases h with h | h
  · exact Or.inr (Or.inl (by simp [h.2, Owns]))
  · exact aux E (.start i) rfl a b h

private theorem trace_has_conflict_arc (E : List Arc) (i : ℕ) {e : Arc}
    (hE : e ∈ E) (he : touches i e) :
    (Vertex.entry e, Vertex.exit e) ∈ links (trace E i) := by
  have aux (R : List Arc) (hR : e ∈ R) (v : Vertex) :
      (Vertex.entry e, Vertex.exit e) ∈ links (v :: (R.flatMap (visit i) ++ [.sink])) := by
    induction R generalizing v with
    | nil => simp at hR
    | cons f R ih =>
      rcases List.mem_cons.mp hR with rfl | hR
      · simp [List.flatMap_cons, visit, he, links_cons]
      · by_cases hf : touches i f
        · have hh := ih hR (.next i f)
          simp [List.flatMap_cons, visit, hf, links_cons, hh]
        · simpa [List.flatMap_cons, visit, hf] using ih hR v
  exact List.mem_cons_of_mem _ (aux E hE (.start i))

private theorem trace_disjoint {E : List Arc} {i j : ℕ} (hij : i ≠ j) :
    (links (trace E i)).Disjoint (links (trace E j)) ↔
      ¬ ∃ e ∈ E, touches i e ∧ touches j e := by
  constructor
  · rintro h ⟨e, he, hi, hj⟩
    exact h (trace_has_conflict_arc E i he hi) (trace_has_conflict_arc E j he hj)
  · intro h x hx hy
    have hh := links_endpoints hy
    rcases trace_links hx with hi | hi | ⟨e, he, hi, ha, _⟩
    · exact hij (owned_trace hi hh.1)
    · exact hij (owned_trace hi hh.2)
    · exact h ⟨e, he, hi, (trace_entry_mem (ha ▸ hh.1)).2⟩

private theorem route_disjoint {E : List Arc} {i j : ℕ} (hij : i ≠ j) :
    (links (route E i)).Disjoint (links (route E j)) ↔
      ¬ ∃ e ∈ E, touches i e ∧ touches j e := by
  simp only [route, links_map, ← trace_disjoint hij]
  have hinj : Function.Injective (Prod.map vertexCode vertexCode) := fun a b h =>
    Prod.ext (vertexCode_injective (congrArg Prod.fst h))
      (vertexCode_injective (congrArg Prod.snd h))
  constructor
  · intro h a ha hb
    exact h (List.mem_map_of_mem ha) (List.mem_map_of_mem hb)
  · intro h a ha hb
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
    obtain ⟨y, hy, hxy⟩ := List.mem_map.mp hb
    exact h hx (hinj hxy ▸ hy)

private theorem route_head (E : List Arc) (i : ℕ) : (route E i).head? = some 0 := rfl

private theorem route_last (E : List Arc) (i : ℕ) : (route E i).getLast? = some 1 := by
  simp [route, trace, List.getLast?_cons, List.getLast?_append, vertexCode]

private theorem link_counts {p : List ℕ} {s t : ℕ} (hs : p.head? = some s)
    (ht : p.getLast? = some t) (v : ℕ) :
    incoming (links p) v + (if s = v then 1 else 0) =
      outgoing (links p) v + (if t = v then 1 else 0) := by
  induction p generalizing s with
  | nil => simp at hs
  | cons a p ih =>
    simp only [List.head?_cons, Option.some.injEq] at hs
    subst s
    cases p with
    | nil =>
      have h : a = t := by simpa using ht
      subst t
      rfl
    | cons b p =>
      have h := ih (s := b) rfl (by simpa using ht)
      simp only [links_cons, incoming, outgoing, List.map_cons, List.count_cons,
        beq_iff_eq] at h ⊢
      omega

private theorem route_counts (E : List Arc) (w : List ℕ) (v : ℕ) :
    let es := w.flatMap (fun i => links (route E i))
    incoming es v + (if 0 = v then w.length else 0) =
      outgoing es v + (if 1 = v then w.length else 0) := by
  induction w with
  | nil => simp [incoming, outgoing]
  | cons i w ih =>
    have h := link_counts (route_head E i) (route_last E i) v
    simp only [List.flatMap_cons, List.length_cons, incoming, outgoing,
      List.map_append, List.count_append] at ih h ⊢
    by_cases h0 : 0 = v <;> by_cases h1 : 1 = v <;>
      simp only [h0, h1, ite_true, ite_false] at ih h ⊢ <;> omega

-- Keep the first occurrence of each arc by comparing positions in the concatenated routes.
private def firstArcs (l : List Arc) : List Arc :=
  ((l.zipIdx).filter fun a =>
    l.zipIdx.all fun b => !(b.1 == a.1 && decide (b.2 < a.2))).map Prod.fst

private theorem firstArcs_mem {l : List Arc} {e : Arc} : e ∈ firstArcs l ↔ e ∈ l := by
  classical
  constructor
  · intro h
    obtain ⟨⟨a, j⟩, hj, rfl⟩ := List.mem_map.mp h
    exact List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp (List.mem_filter.mp hj).1)
  · intro h
    have hfind : ∃ j, l[j]? = some e := List.mem_iff_getElem?.mp h
    apply List.mem_map.mpr
    refine ⟨(e, Nat.find hfind), List.mem_filter.mpr ⟨?_, ?_⟩, rfl⟩
    · exact List.mem_zipIdx_iff_getElem?.mpr (Nat.find_spec hfind)
    · apply List.all_eq_true.mpr
      rintro ⟨b, j⟩ hj
      simp only [Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne,
        decide_eq_false_iff_not, not_lt]
      by_cases hb : b = e
      · subst b
        exact Or.inr (Nat.find_min' hfind (List.mem_zipIdx_iff_getElem?.mp hj))
      · exact Or.inl hb

private theorem firstArcs_nodup (l : List Arc) : (firstArcs l).Nodup := by
  apply List.Nodup.map_on
  · rintro ⟨a, i⟩ hi ⟨b, j⟩ hj h
    change a = b at h
    subst b
    obtain ⟨hi, hia⟩ := List.mem_filter.mp hi
    obtain ⟨hj, hja⟩ := List.mem_filter.mp hj
    have hij := List.all_eq_true.mp hia _ hj
    have hji := List.all_eq_true.mp hja _ hi
    simp only [beq_self_eq_true, Bool.true_and, Bool.not_eq_true', decide_eq_false_iff_not,
      not_lt] at hij hji
    exact Prod.ext rfl (Nat.le_antisymm hij hji)
  · apply List.Nodup.filter
    apply List.Nodup.of_map Prod.snd
    rw [List.zipIdx_map_snd]
    exact List.nodup_range'

private def vertices (n : ℕ) : ℕ := 4 * (((2 * n + 1)^2 + n + 1)^2) + 6

private theorem pairCode_bound (a b : ℕ) : Nat.pair a b ≤ (a + b + 1)^2 := by
  unfold Nat.pair
  split <;> nlinarith

private theorem route_bound {n i : ℕ} {E : List Arc} (hi : i < n)
    (hE : ∀ e ∈ E, e.1 < n ∧ e.2 < n) {v : ℕ} (hv : v ∈ route E i) : v < vertices n := by
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hv
  have hb (e : Arc) (he : e ∈ E) : pairCode e ≤ (2 * n + 1)^2 :=
    (pairCode_bound e.1 e.2).trans (Nat.pow_le_pow_left (by have := hE e he; omega) _)
  have hc (e : Arc) (he : e ∈ E) : Nat.pair i (pairCode e) ≤ ((2 * n + 1)^2 + n + 1)^2 :=
    (pairCode_bound i (pairCode e)).trans (Nat.pow_le_pow_left (by have := hb e he; omega) _)
  have hn : n ≤ ((2 * n + 1)^2 + n + 1)^2 := by nlinarith
  have hm : (2 * n + 1)^2 ≤ ((2 * n + 1)^2 + n + 1)^2 := by nlinarith
  simp only [trace, List.mem_cons, List.mem_append, List.mem_flatMap,
    List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | ⟨e, he, hq⟩ | rfl
  · simp [vertexCode, vertices]
  · simp only [vertexCode, vertices]
    omega
  · obtain ⟨_, hq⟩ := visit_mem.mp hq
    have he₁ := hb e he
    have he₂ := hc e he
    rcases hq with rfl | rfl | rfl <;> simp only [vertexCode, vertices] <;> omega
  · simp only [vertexCode, vertices]
    omega

private def routeList (n : ℕ) (E : List Arc) : List (List ℕ) :=
  (List.range n).map (route E)

private def network (n : ℕ) (E : List Arc) (k : ℕ) : Instance :=
  (vertices n, (firstArcs ((routeList n E).flatMap links)).map fun e => (e.1, e.2, 1),
    0, 1, routeList n E, k)

private theorem network_arcs (n : ℕ) (E : List Arc) (k : ℕ) :
    arcs (network n E k) = firstArcs ((routeList n E).flatMap links) := by
  simp [arcs, network, List.map_map, Function.comp_def]

private theorem network_wellFormed {n k : ℕ} {E : List Arc} (hk : 0 < k)
    (hd : E.Nodup) (hE : ∀ e ∈ E, e.1 < n ∧ e.2 < n) : WellFormed (network n E k) := by
  have hp (i : ℕ) : (route E i).Nodup :=
    (trace_nodup hd i).map vertexCode_injective
  have hdiag {p : List ℕ} (hn : p.Nodup) {e : Arc} (he : e ∈ links p) : e.1 ≠ e.2 := by
    induction p with
    | nil => simp [links] at he
    | cons a p ih =>
      cases p with
      | nil => simp [links] at he
      | cons b p =>
        rw [links_cons, List.mem_cons] at he
        rcases he with rfl | he
        · exact fun h => (List.nodup_cons.mp hn).1 (List.mem_cons.mpr (.inl h))
        · exact ih (List.nodup_cons.mp hn).2 he
  unfold WellFormed PathConstrainedNetworkFlow.WellFormed
  rw [network_arcs]
  refine ⟨⟨⟨firstArcs_nodup _, ?_⟩, ?_, ?_, ?_, Nat.zero_ne_one, ?_, hk⟩, ?_⟩
  · intro e he
    obtain ⟨p, hp', he⟩ := List.mem_flatMap.mp (firstArcs_mem.mp he)
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp'
    have h := links_endpoints he
    exact ⟨route_bound (List.mem_range.mp hi) hE h.1,
      route_bound (List.mem_range.mp hi) hE h.2, hdiag (hp i) he⟩
  · intro a ha
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
    exact Nat.zero_lt_one
  · change 0 < vertices n
    simp [vertices]
  · change 1 < vertices n
    simp only [vertices]
    omega
  · intro p hp'
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp'
    refine ⟨fun v hv => route_bound (List.mem_range.mp hi) hE hv, 0, 1, route_head E i,
      route_last E i, hp i, (chain_iff_links _).mpr ?_⟩
    exact fun e he => firstArcs_mem.mpr (List.mem_flatMap.mpr ⟨route E i, hp', he⟩)
  · intro a ha
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
    rfl

private theorem used_network {n k : ℕ} {E : List Arc} {w : List ℕ} (hw : ∀ j ∈ w, j < n) :
    used (network n E k) w = w.flatMap (fun j => links (route E j)) := by
  have he (j : ℕ) (hj : j ∈ w) :
      (routeList n E).getD j [] = route E j := by
    have h := hw j hj
    rw [List.getD_eq_getElem _ _ (by simpa [routeList] using h)]
    simp [routeList]
  unfold used selected network
  rw [List.flatMap_map]
  apply List.flatMap_congr
  intro j hj
  exact congrArg links (he j hj)

private theorem flatMap_nodup_iff {w : List ℕ} {q : ℕ → List Arc}
    (hn : w.Nodup) (hq : ∀ i ∈ w, (q i).Nodup) :
    (w.flatMap q).Nodup ↔ ∀ i ∈ w, ∀ j ∈ w, i ≠ j → (q i).Disjoint (q j) := by
  induction w with
  | nil => simp
  | cons i w ih =>
    obtain ⟨hi, hn⟩ := List.nodup_cons.mp hn
    have hh := ih hn (fun j hj => hq j (List.mem_cons_of_mem _ hj))
    rw [List.flatMap_cons, List.nodup_append, hh]
    constructor
    · rintro ⟨_, h, hdis⟩ a ha b hb hab
      by_cases hai : a = i
      · subst a
        have hbw := (List.mem_cons.mp hb).resolve_left (Ne.symm hab)
        exact fun e he hf => hdis e he e (List.mem_flatMap.mpr ⟨b, hbw, hf⟩) rfl
      · have haw := (List.mem_cons.mp ha).resolve_left hai
        rcases List.mem_cons.mp hb with rfl | hbw
        · exact fun e he hf => hdis e hf e (List.mem_flatMap.mpr ⟨a, haw, he⟩) rfl
        · exact h _ haw _ hbw hab
    · intro h
      refine ⟨hq i (by simp), fun a ha b hb => h a (List.mem_cons_of_mem _ ha) b
        (List.mem_cons_of_mem _ hb), ?_⟩
      intro e he f hf hef
      subst f
      obtain ⟨j, hj, hf⟩ := List.mem_flatMap.mp hf
      exact h i (by simp) j (List.mem_cons_of_mem _ hj) (fun he => hi (he ▸ hj)) he hf

private theorem network_selection {n k : ℕ} {E : List Arc} (hd : E.Nodup)
    (w : List ℕ) : Selection (network n E k) w ↔
      w.Nodup ∧ (∀ j ∈ w, j < n) ∧ k ≤ w.length ∧
        ∀ i ∈ w, ∀ j ∈ w, i ≠ j → ¬ ∃ e ∈ E, touches i e ∧ touches j e := by
  unfold Selection
  change w.Nodup ∧ (∀ j ∈ w, j < (routeList n E).length) ∧ _ ↔ _
  simp only [routeList, List.length_map, List.length_range]
  refine and_congr_right fun hn => and_congr_right fun hw => ?_
  rw [used_network hw, flatMap_nodup_iff (q := fun j => links (route E j)) hn (fun i _ =>
    links_nodup ((trace_nodup hd i).map vertexCode_injective))]
  dsimp only [network]
  have hb v := route_counts E w v
  constructor
  · rintro ⟨h, _, hk⟩
    have hb' := hb 1
    simp at hb'
    exact ⟨by omega, fun i hi j hj hij =>
      (route_disjoint hij).mp (h i hi j hj hij)⟩
  · rintro ⟨hk, h⟩
    refine ⟨fun i hi j hj hij => (route_disjoint hij).mpr (h i hi j hj hij), ?_, ?_⟩
    · intro v _ hs ht
      have hh := hb v
      simpa [Ne.symm hs, Ne.symm ht] using hh
    · have hb' := hb 1
      simp at hb'
      omega

private theorem selection_iff_independent {n k : ℕ} {bits : List Bool}
    (hlen : bits.length = (pairs n).length) :
    (∃ w, Selection (network n (edgesOfBits n bits) k) w) ↔
      ∃ S, (toGraph n bits).IsNIndepSet k S := by
  classical
  let E := edgesOfBits n bits
  have hd : E.Nodup := (pairs_nodup n).sublist (edges_sublist n bits)
  have hcomp : (∃ S, (toGraph n bits).IsNIndepSet k S) ↔
      ∃ S, (toGraph n (bits.map not)).IsNClique k S := by
    simp [toGraph_map_not hlen]
  rw [hcomp, exists_natClique_iff]
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨hn, hr, hk, hi⟩ := (network_selection hd w).mp hw
    obtain ⟨S, hS, hcard⟩ := Finset.exists_subset_card_eq
      (s := w.toFinset) ((List.toFinset_card_of_nodup hn).symm ▸ hk)
    have hm {i : ℕ} (h : i ∈ S) : i ∈ w := List.mem_toFinset.mp (hS h)
    refine ⟨S, fun i h => hr i (hm h), hcard, ?_⟩
    intro u hu v hv huv
    rw [adjBits_map_not hlen huv.ne (hr _ (hm hu)) (hr _ (hm hv)), Bool.not_eq_true']
    apply Bool.eq_false_iff.mpr
    intro hb
    exact hi u (hm hu) v (hm hv) huv.ne
      ⟨(u, v), (mem_edges hlen huv (hr _ (hm hv))).mpr hb, Or.inl rfl, Or.inr rfl⟩
  · rintro ⟨S, hV, hcard, hcl⟩
    refine ⟨S.toList, (network_selection hd _).mpr ⟨S.nodup_toList, ?_, ?_, ?_⟩⟩
    · simpa using hV
    · simp [hcard]
    · intro i hi j hj hij
      rintro ⟨⟨u, v⟩, he, hi', hj'⟩
      have huv := (edge_increasing he).1
      have bad (hu : u ∈ S) (hv : v ∈ S) : False := by
        have hc := hcl u hu v hv huv
        rw [adjBits_map_not hlen huv.ne (hV _ hu) (hV _ hv),
          (mem_edges hlen huv (hV _ hv)).mp he] at hc
        contradiction
      change i = u ∨ i = v at hi'
      change j = u ∨ j = v at hj'
      simp only [Finset.mem_toList] at hi hj
      rcases hi' with rfl | rfl <;> rcases hj' with rfl | rfl <;> first
        | exact hij rfl
        | exact bad hi hj
        | exact bad hj hi

private theorem yesNetwork :
    pathConstrainedNetworkFlowUnitDec (bitEncode (network 1 [] 1)) = true := by
  have hw := network_wellFormed (n := 1) (k := 1) (E := []) (by decide)
    (by simp) (by simp)
  have hs : Selection (network 1 [] 1) [0] := (network_selection (by simp) _).mpr (by simp)
  simpa [pathConstrainedNetworkFlowUnitDec, bitDecode_bitEncode, hw] using
    (feasible_iff_selection hw).mpr ⟨_, hs⟩

private abbrev GraphInput := List Bool × ℕ × List Arc × ℕ × ℕ

-- The graph format writes its order in unary. The original input length therefore bounds
-- the range to enumerate, even though the decoded tuple stores its order in binary.
private def boundedOrder (p : GraphInput) := min p.2.1 p.1.length

private def emit (p : GraphInput) : Instance :=
  if p.2.2.2.1 = 0 then network 1 [] 1 else network (boundedOrder p) p.2.2.1 p.2.2.2.1

private theorem rawPairCode : PolyRaw pairCode := by
  unfold pairCode Nat.pair
  exact (PolyRaw.ite (rawLt PolyRaw.fst PolyRaw.snd)
    (PolyRaw.natAdd (PolyRaw.natMul PolyRaw.snd PolyRaw.snd) PolyRaw.fst)
    (PolyRaw.natAdd (PolyRaw.natAdd (PolyRaw.natMul PolyRaw.fst PolyRaw.fst) PolyRaw.fst)
      PolyRaw.snd)).congr fun p => by simp

private theorem rawRoute : PolyRaw (fun p : List Arc × ℕ => route p.1 p.2) := by
  let tag {α : Type} [BitstringEncoding α] {f : α → ℕ} (hf : PolyRaw f) (c : ℕ) :=
    PolyRaw.natAdd (PolyRaw.natMul (PolyRaw.const 4) hf) (PolyRaw.const c)
  have visits : PolyRaw (fun p : (List Arc × ℕ) × Arc =>
      (visit p.1.2 p.2).map vertexCode) := by
    let i : PolyRaw (fun p : (List Arc × ℕ) × Arc => p.1.2) := PolyRaw.fst.comp PolyRaw.snd
    let e : PolyRaw (fun p : (List Arc × ℕ) × Arc => p.2) := PolyRaw.snd
    let enc := e.comp rawPairCode
    have test := PolyRaw.boolOp Bool.or (rawEq i (e.comp PolyRaw.fst))
      (rawEq i (e.comp PolyRaw.snd))
    exact (PolyRaw.ite test (PolyRaw.cons (tag enc 3) (PolyRaw.cons (tag enc 4)
      (PolyRaw.singleton (tag ((i.pair enc).comp rawPairCode) 5)))) PolyRaw.nil).congr
      fun p => by
        by_cases h : p.1.2 = p.2.1 ∨ p.1.2 = p.2.2 <;>
          simp [visit, touches, h, vertexCode, pairCode]
  exact (PolyRaw.cons (PolyRaw.const 0) (PolyRaw.cons (tag PolyRaw.snd 2)
    (PolyRaw.append (PolyRaw.listFlatMap (f := fun p e => (visit p.2 e).map vertexCode)
      PolyRaw.fst visits) (PolyRaw.const [1])))).congr
    fun p => by simp [route, trace, List.map_flatMap, vertexCode]

private theorem rawFirstArcs : PolyRaw firstArcs := by
  let z : PolyRaw (fun l : List Arc => l.zipIdx) := PolyRaw.zipIdx
  have test : PolyRaw (fun p : (List Arc × (Arc × ℕ)) × (Arc × ℕ) =>
      !(p.2.1 == p.1.2.1 && decide (p.2.2 < p.1.2.2))) :=
    rawNot (PolyRaw.boolOp Bool.and
      (((PolyRaw.snd.comp PolyRaw.fst).pair
        ((PolyRaw.fst.comp PolyRaw.snd).comp PolyRaw.fst)).comp rawArcBEq)
      (rawLt (PolyRaw.snd.comp PolyRaw.snd) ((PolyRaw.fst.comp PolyRaw.snd).comp PolyRaw.snd)))
  apply PolyRaw.listMap (f := fun _ (a : Arc × ℕ) => a.1) _ (PolyRaw.snd.comp PolyRaw.fst)
  exact rawFilter z (rawAll (PolyRaw.fst.comp z) test)

private theorem rawEmit : PolyRaw emit := by
  let n : PolyRaw (fun p : GraphInput => p.2.1) := PolyRaw.snd.comp PolyRaw.fst
  let l : PolyRaw (fun p : GraphInput => p.1.length) := PolyRaw.fst.comp PolyRaw.length
  let E : PolyRaw (fun p : GraphInput => p.2.2.1) := (PolyRaw.snd.comp PolyRaw.snd).comp PolyRaw.fst
  let k : PolyRaw (fun p : GraphInput => p.2.2.2.1) :=
    ((PolyRaw.snd.comp PolyRaw.snd).comp PolyRaw.snd).comp PolyRaw.fst
  have m : PolyRaw boundedOrder :=
    (PolyRaw.ite (rawLe n l) n l).congr fun p => by simp [boundedOrder, min_def]
  have r := PolyRaw.range m Polynomial.X (fun p => by
    have h := PolyRaw.length_le_encode_list p.1
    simp [boundedOrder, PolyRaw.encode_prod p, length_delimit]
    omega)
  have paths : PolyRaw (fun p : GraphInput => routeList (boundedOrder p) p.2.2.1) :=
    PolyRaw.listMap (f := fun (p : GraphInput) j => route p.2.2.1 j) r
      (((PolyRaw.fst.comp E).pair PolyRaw.snd).comp rawRoute)
  have es := (PolyRaw.listFlatMap (f := fun _ (q : List ℕ) => links q) paths
    (PolyRaw.snd.comp rawLinks)).comp rawFirstArcs
  have records := PolyRaw.listMap (f := fun (_ : GraphInput) (e : Arc) => (e.1, e.2, 1))
    es ((PolyRaw.snd.comp PolyRaw.fst).pair ((PolyRaw.snd.comp PolyRaw.snd).pair (PolyRaw.const 1)))
  let a := PolyRaw.natAdd (PolyRaw.natMul (PolyRaw.const 2) m) (PolyRaw.const 1)
  let b := PolyRaw.natAdd (PolyRaw.natAdd (PolyRaw.natMul a a) m) (PolyRaw.const 1)
  have size : PolyRaw (fun p : GraphInput => vertices (boundedOrder p)) :=
    (PolyRaw.natAdd (PolyRaw.natMul (PolyRaw.const 4) (PolyRaw.natMul b b))
      (PolyRaw.const 6)).congr fun _ => by simp [vertices, pow_two]
  exact (PolyRaw.ite (rawEq k (PolyRaw.const 0)) (PolyRaw.const (network 1 [] 1))
    (size.pair (records.pair ((PolyRaw.const 0).pair ((PolyRaw.const 1).pair
      (paths.pair k)))))).congr fun p => by simp [emit, network]

private theorem emit_correct {n k : ℕ} {bits : List Bool} (hb : bits.length = (pairs n).length) :
    indSetDec (encodeKG k n bits) = pathConstrainedNetworkFlowUnitDec
      (bitEncode (emit (encodeKG k n bits, n, edgesOfBits n bits, k, k.choose 2))) := by
  have hn : n ≤ (encodeKG k n bits).length := by simp [encodeKG]; omega
  rw [Bool.eq_iff_iff, indSetDec, kgDec_encodeKG_eq_true, and_iff_right hb]
  by_cases hk : k = 0
  · subst k
    simp [emit, yesNetwork, SimpleGraph.isNIndepSet_iff]
  · have hw := network_wellFormed (Nat.pos_of_ne_zero hk)
      ((pairs_nodup n).sublist (edges_sublist n bits)) (fun e he =>
        ⟨(edge_increasing he).1.trans (edge_increasing he).2, (edge_increasing he).2⟩)
    simp only [emit, hk, ite_false, boundedOrder, min_eq_left hn, pathConstrainedNetworkFlowUnitDec,
      bitDecode_bitEncode, decide_eq_true_eq, hw, true_and, feasible_iff_selection hw]
    exact (selection_iff_independent hb).symm

private theorem independentSet_reduces :
    PolyManyOneRed indSetDec pathConstrainedNetworkFlowUnitDec := by
  obtain ⟨F, hF, henc⟩ := rawEmit
  let G := cliqueToDensest
  have hG := CliqueReduction.isPolyTime_cliqueToDensest
  refine ⟨fun x => if (G x).isEmpty then [] else F (delimit (bitEncode x) ++ G x),
    polyIte (hG.comp polyIsEmpty) (polyConst []) ((polyPack polyEncode hG).comp hF), ?_⟩
  intro x
  dsimp only
  have hnil : pathConstrainedNetworkFlowUnitDec [] = false := rfl
  cases hx : decodeKG x with
  | none =>
    have h := kgDec_of_decodeKG_eq_none (P := fun _ k g => ∃ S, g.IsNIndepSet k S) hx
    simpa [G, cliqueToDensest, hx, indSetDec, hnil] using h
  | some data =>
    obtain ⟨k, n, bits⟩ := data
    obtain rfl := decodeKG_eq_some_iff.mp hx
    by_cases hb : bits.length = (pairs n).length
    · let t := (n, edgesOfBits n bits, k, k.choose 2)
      have he : G (encodeKG k n bits) = bitEncode t := by simp [G, cliqueToDensest, hb, t]
      have hne : (bitEncode t).isEmpty = false := by
        change (delimit (bitEncode n) ++ _).isEmpty = false
        cases bitEncode n <;> rfl
      rw [he, hne]
      change indSetDec _ = pathConstrainedNetworkFlowUnitDec (F (bitEncode (encodeKG k n bits, t)))
      rw [henc]
      exact emit_correct hb
    · have h : indSetDec (encodeKG k n bits) = false := by
        apply Bool.eq_false_iff.mpr
        intro ha
        exact hb ((kgDec_encodeKG_eq_true.mp ha).1)
      simp [G, cliqueToDensest, hb, h, hnil]

end IndependentSet

/-- **PATH CONSTRAINED NETWORK FLOW is NP-complete with unit capacities.** Source: Garey and
Johnson (1979), [ND34], comment (Prömel, 1978). -/
public theorem pathConstrainedNetworkFlowUnit_npComplete :
    pathConstrainedNetworkFlowUnitDec ∈ MetaMathlibExt.ComplexityTheory.NP ∧
      ∀ L : MetaMathlibExt.ComplexityTheory.DecisionProblem,
        L ∈ MetaMathlibExt.ComplexityTheory.NP →
          Cslib.CookLevin.PolyManyOneRed L pathConstrainedNetworkFlowUnitDec
    := ⟨unit_mem_NP, fun L hL => (indSetDec_npHard L hL).trans independentSet_reduces⟩

end MetaMathlibExt.Complexity.NPComplete.PathConstrainedNetworkFlowUnit
