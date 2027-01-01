/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MinimumExactCoverDefs

import CSLibExt.Computability.Complexity.Karp.ColorComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Stacks.ClosestBinarySucc
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.SatVerifierSpec
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import MathlibExt.Computability.TuringMachine.Iteration
import MathlibExt.Computability.TuringMachine.Recursive.OfTM2

/-!
# SAT reduces to MINIMUM EXACT COVER

The theorem `satDec_polyManyOneRed_minimumExactCover` uses one group of four elements
per vertex or edge of the graph emitted by the SAT-to-3-COLOR reduction. Each vertex has
one filler row, then three color rows sharing a marker. Two endpoints using the same color would
cover the same edge element twice. Singleton rows cover unused edge elements, and the
budget equals the size of the universe.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MinimumExactCover

section Helpers

open BitstringEncoding ComplexityTheory
open Cslib.Complexity.Karp

private theorem feasible_iff_exact (n : ℕ) (rows : List (List ℕ))
    (hw : ExactCover.WellFormed (n, rows)) :
    MinimumExactCoverFeasible (n, rows, n) ↔
      ∃ S : Finset (Fin rows.length), ∀ x < n, ∃! j, j ∈ S ∧ x ∈ rows.get j := by
  classical
  have count (S : Finset (Fin rows.length)) :
      (S.sigma fun j => (rows.get j).toFinset).card = ∑ j ∈ S, (rows.get j).length := by
    rw [Finset.card_sigma]
    exact Finset.sum_congr rfl fun j _ =>
      List.toFinset_card_of_nodup (hw _ (List.get_mem _ _)).1
  have image (S : Finset (Fin rows.length))
      (h : ∀ x < n, ∃ j ∈ S, x ∈ rows.get j) :
      ((S.sigma fun j => (rows.get j).toFinset).image Sigma.snd) = Finset.range n := by
    ext x
    simp only [Finset.mem_image, Finset.mem_sigma, List.mem_toFinset, Finset.mem_range]
    constructor
    · rintro ⟨⟨j, y⟩, ⟨_, hy⟩, rfl⟩
      exact (hw _ (List.get_mem _ _)).2 _ hy
    · intro hx
      obtain ⟨j, hj, hm⟩ := h x hx
      exact ⟨⟨j, x⟩, ⟨hj, hm⟩, rfl⟩
  constructor
  · rintro ⟨S, hc, hsum⟩
    refine ⟨S, fun x hx => ?_⟩
    obtain ⟨j, hj, hm⟩ := hc x hx
    refine ⟨j, ⟨hj, hm⟩, fun k hk => ?_⟩
    let A := S.sigma fun i => (rows.get i).toFinset
    have hcard : (A.image Sigma.snd).card = A.card := by
      apply le_antisymm Finset.card_image_le
      change (S.sigma fun i => (rows.get i).toFinset).card ≤
        ((S.sigma fun i => (rows.get i).toFinset).image Sigma.snd).card
      rw [count S, image S hc, Finset.card_range]
      exact hsum
    have hinj := Finset.card_image_iff.mp hcard
    exact congrArg Sigma.fst (hinj (x₁ := ⟨k, x⟩) (x₂ := ⟨j, x⟩)
      (Finset.mem_sigma.2 ⟨hk.1, List.mem_toFinset.2 hk.2⟩)
      (Finset.mem_sigma.2 ⟨hj, List.mem_toFinset.2 hm⟩) rfl)
  · rintro ⟨S, h⟩
    have hc (x) (hx : x < n) : ∃ j ∈ S, x ∈ rows.get j := (h x hx).exists
    refine ⟨S, hc, ?_⟩
    change ∑ j ∈ S, (rows.get j).length ≤ n
    rw [← count S, ← Finset.card_range n, ← image S hc]
    apply le_of_eq
    symm
    apply Finset.card_image_iff.mpr
    rintro ⟨j, x⟩ hj ⟨k, y⟩ hk (rfl : x = y)
    simp only [Finset.mem_coe, Finset.mem_sigma, List.mem_toFinset] at hj hk
    obtain ⟨l, _, hl⟩ := h x ((hw _ (List.get_mem _ _)).2 _ hj.2)
    rw [hl j hj, hl k hk]

private def incident (v : ℕ) (e : ℕ × ℕ) : Prop :=
  e.1 = v ∨ e.2 = v

private instance (v : ℕ) (e : ℕ × ℕ) : Decidable (incident v e) :=
  inferInstanceAs (Decidable (_ ∨ _))

/-- The first vertex row (slot `t = 0`) fills the three unused elements of its group.
The four edge rows are singletons. -/
private def graphRow (n : ℕ) (es : List (ℕ × ℕ)) (p t : ℕ) : List ℕ :=
  if p < n then
    if t = 0 then [4 * p + 1, 4 * p + 2, 4 * p + 3]
    else 4 * p :: ((List.range es.length).filter
        fun k => decide (incident p (es.getD k (0, 0)))).map fun k => 4 * (n + k) + t
  else [4 * p + t]

private def graphSize (n : ℕ) (es : List (ℕ × ℕ)) := 4 * (n + es.length)

private def graphRows (n : ℕ) (es : List (ℕ × ℕ)) :=
  List.ofFn fun j : Fin (graphSize n es) => graphRow n es (j / 4) (j % 4)

private def graphInstance (n : ℕ) (es : List (ℕ × ℕ)) : MinimumExactCoverInstance :=
  (graphSize n es, graphRows n es, graphSize n es)

private theorem graphRows_length (n : ℕ) (es : List (ℕ × ℕ)) :
    (graphRows n es).length = graphSize n es := List.length_ofFn

private theorem graphRows_get {n : ℕ} {es : List (ℕ × ℕ)}
    (j : Fin (graphRows n es).length) :
    (graphRows n es).get j = graphRow n es (j / 4) (j % 4) := by
  exact List.getElem_ofFn
    (f := fun i : Fin (graphSize n es) => graphRow n es (i / 4) (i % 4)) j.isLt

private theorem mem_graphRow (n : ℕ) (es : List (ℕ × ℕ)) {j x : ℕ} (hx : x < graphSize n es) :
    x ∈ graphRow n es (j / 4) (j % 4) ↔
      (x / 4 < n ∧ x % 4 = 0 ∧ j / 4 = x / 4 ∧ j % 4 ≠ 0) ∨
      (x / 4 < n ∧ x % 4 ≠ 0 ∧ j = 4 * (x / 4)) ∨
      (n ≤ x / 4 ∧ j = x) ∨
      (n ≤ x / 4 ∧ j / 4 < n ∧ x % 4 ≠ 0 ∧ j % 4 = x % 4 ∧
        incident (j / 4) (es.getD (x / 4 - n) (0, 0))) := by
  unfold graphSize at hx
  by_cases hj : j / 4 < n
  · by_cases ht : j % 4 = 0
    · rw [graphRow, ite_eq_left hj, ite_eq_left ht]
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      omega
    · rw [graphRow, ite_eq_left hj, ite_eq_right ht]
      simp only [List.mem_cons, List.mem_map,
        List.mem_filter, List.mem_range, decide_eq_true_eq]
      constructor
      · rintro (he | ⟨k, ⟨hk, hi⟩, he⟩)
        · left; omega
        · right; right; right
          have hh : x / 4 - n = k := by omega
          refine ⟨by omega, hj, by omega, by omega, ?_⟩
          simpa only [hh] using hi
      · rintro (h | h | h | h)
        · left; omega
        · exfalso; omega
        · exfalso; omega
        · right
          exact ⟨x / 4 - n, ⟨by omega, h.2.2.2.2⟩, by omega⟩
  · rw [graphRow, ite_eq_right hj]
    simp only [List.mem_singleton]
    constructor
    · intro h
      right; right; left
      omega
    · rintro (h | h | h | h) <;> omega

private theorem graph_wellFormed (n : ℕ) (es : List (ℕ × ℕ)) :
    WellFormed (graphInstance n es) := by
  change ExactCover.WellFormed (graphSize n es, graphRows n es)
  change ∀ row ∈ graphRows n es, row.Nodup ∧ ∀ x ∈ row, x < graphSize n es
  intro row hrow
  obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hrow
  rw [graphRows_get]
  have hj : (j : ℕ) < graphSize n es := by simpa [graphRows_length] using j.isLt
  unfold graphSize at hj
  by_cases hp : (j : ℕ) / 4 < n
  · by_cases ht : (j : ℕ) % 4 = 0
    · simp only [graphRow, hp, ht, ite_true]
      refine ⟨by simp, ?_⟩
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      change x < 4 * (n + es.length)
      omega
    · simp only [graphRow, hp, ht, ite_true, ite_false]
      refine ⟨List.nodup_cons.mpr ⟨?_, ?_⟩, ?_⟩
      · intro hm
        obtain ⟨k, _, he⟩ := List.mem_map.1 hm
        change 4 * (n + k) + (j : ℕ) % 4 = 4 * ((j : ℕ) / 4) at he
        omega
      · apply List.Nodup.map (f := fun k => 4 * (n + k) + (j : ℕ) % 4)
        · intro a b h
          change 4 * (n + a) + (j : ℕ) % 4 = 4 * (n + b) + (j : ℕ) % 4 at h
          omega
        · exact List.nodup_range.filter _
      · intro x hx
        change x < 4 * (n + es.length)
        simp only [List.mem_cons, List.mem_map, List.mem_filter, List.mem_range,
          decide_eq_true_eq] at hx
        rcases hx with rfl | ⟨k, ⟨hk, _⟩, rfl⟩ <;> omega
  · simp only [graphRow, hp, ite_false, List.nodup_singleton, List.mem_singleton, true_and]
    rintro x rfl
    change 4 * ((j : ℕ) / 4) + (j : ℕ) % 4 < 4 * (n + es.length)
    omega

private theorem graph_feasible (n : ℕ) (es : List (ℕ × ℕ))
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    MinimumExactCoverFeasible (graphInstance n es) ↔ ∃ c, ColProper c es := by
  classical
  unfold graphInstance
  rw [feasible_iff_exact (graphSize n es) (graphRows n es) (graph_wellFormed n es)]
  let J := Fin (graphRows n es).length
  have mk (x : ℕ) (hx : x < 4 * (n + es.length)) : ∃ j : J, (j : ℕ) = x :=
    ⟨⟨x, by simpa only [graphRows_length, graphSize] using hx⟩, rfl⟩
  have mem (j : J) (x : ℕ) (hx : x < 4 * (n + es.length)) :
      x ∈ (graphRows n es).get j ↔
        (x / 4 < n ∧ x % 4 = 0 ∧ (j : ℕ) / 4 = x / 4 ∧ (j : ℕ) % 4 ≠ 0) ∨
        (x / 4 < n ∧ x % 4 ≠ 0 ∧ (j : ℕ) = 4 * (x / 4)) ∨
        (n ≤ x / 4 ∧ (j : ℕ) = x) ∨
        (n ≤ x / 4 ∧ (j : ℕ) / 4 < n ∧ x % 4 ≠ 0 ∧ (j : ℕ) % 4 = x % 4 ∧
          incident ((j : ℕ) / 4) (es.getD (x / 4 - n) (0, 0))) := by
    rw [graphRows_get, mem_graphRow n es hx]
  have marker (v : ℕ) (hv : v < n) (j : J) :
      4 * v ∈ (graphRows n es).get j ↔ (j : ℕ) / 4 = v ∧ (j : ℕ) % 4 ≠ 0 := by
    rw [mem j _ (by omega)]
    simp [hv]
  constructor
  · rintro ⟨S, h⟩
    have existsRow (v : ℕ) (hv : v < n) :
        ∃ j : J, j ∈ S ∧ (j : ℕ) / 4 = v ∧ (j : ℕ) % 4 ≠ 0 := by
      obtain ⟨j, hj, hm⟩ := (h (4 * v) (by unfold graphSize; omega)).exists
      exact ⟨j, hj, (marker v hv j).1 hm⟩
    let pick (v : ℕ) (hv : v < n) := (existsRow v hv).choose
    have hpick (v : ℕ) (hv : v < n) :
        pick v hv ∈ S ∧ (pick v hv : ℕ) / 4 = v ∧ (pick v hv : ℕ) % 4 ≠ 0 :=
      (existsRow v hv).choose_spec
    let color (v : ℕ) : Fin 3 := if hv : v < n then
      ⟨(pick v hv : ℕ) % 4 - 1, by omega⟩ else 0
    refine ⟨color, fun e he hcolor => ?_⟩
    obtain ⟨hu, hv, hne⟩ := hb e he
    obtain ⟨k, hk⟩ := List.mem_iff_get.mp he
    have hget : es.getD (k : ℕ) (0, 0) = e := by
      simpa [List.getD_eq_getElem?_getD, k.isLt] using hk
    let a := pick e.1 hu
    let b := pick e.2 hv
    obtain ⟨haS, haV, haT⟩ := hpick e.1 hu
    obtain ⟨hbS, hbV, hbT⟩ := hpick e.2 hv
    change a ∈ S at haS
    change b ∈ S at hbS
    change (a : ℕ) / 4 = e.1 at haV
    change (b : ℕ) / 4 = e.2 at hbV
    change (a : ℕ) % 4 ≠ 0 at haT
    change (b : ℕ) % 4 ≠ 0 at hbT
    have ht := congrArg Fin.val hcolor
    simp only [color, hu, hv, dite_true] at ht
    change (a : ℕ) % 4 - 1 = (b : ℕ) % 4 - 1 at ht
    let x := 4 * (n + (k : ℕ)) + (a : ℕ) % 4
    have hklt := k.isLt
    have hx : x < 4 * (n + es.length) := by dsimp [x]; omega
    have both (j : J) (hj : (j : ℕ) / 4 < n)
        (hc : (j : ℕ) % 4 = (a : ℕ) % 4)
        (he : incident ((j : ℕ) / 4) e) : x ∈ (graphRows n es).get j := by
      apply (mem j x hx).2
      right; right; right
      have hidx : x / 4 - n = (k : ℕ) := by dsimp [x]; omega
      exact ⟨by dsimp [x]; omega, hj, by dsimp [x]; omega,
        by dsimp [x]; omega, by rwa [hidx, hget]⟩
    obtain ⟨l, _, hl⟩ := h x hx
    have hab : a = b := (hl a ⟨haS, both a (haV ▸ hu) rfl (.inl haV.symm)⟩).trans
      (hl b ⟨hbS, both b (hbV ▸ hv) (by omega) (.inr hbV.symm)⟩).symm
    exact hne (haV.symm.trans ((congrArg (fun j : J => (j : ℕ) / 4) hab).trans hbV))
  · rintro ⟨c, hc⟩
    let hit (x : ℕ) (v : ℕ) : Prop :=
      v < n ∧ (c v : ℕ) + 1 = x % 4 ∧ incident v (es.getD (x / 4 - n) (0, 0))
    let S := Finset.univ.filter fun j : J =>
      if (j : ℕ) / 4 < n then (j : ℕ) % 4 = 0 ∨ (j : ℕ) % 4 = (c (j / 4) : ℕ) + 1
      else ¬ ∃ v, hit j v
    have chosen (j : J) :
        j ∈ S ↔ if (j : ℕ) / 4 < n then (j : ℕ) % 4 = 0 ∨
          (j : ℕ) % 4 = (c (j / 4) : ℕ) + 1 else ¬ ∃ v, hit j v := by simp [S]
    have pick (v : ℕ) (hv : v < n) (t : ℕ) (ht : t < 4) :
        ∃ j : J, (j : ℕ) / 4 = v ∧ (j : ℕ) % 4 = t := by
      obtain ⟨j, hj⟩ := mk (4 * v + t) (by omega)
      exact ⟨j, by omega, by omega⟩
    refine ⟨S, fun x hx => ?_⟩
    change x < 4 * (n + es.length) at hx
    by_cases hv : x / 4 < n
    · by_cases ht : x % 4 = 0
      · let t := (c (x / 4) : ℕ) + 1
        have htlt : t < 4 := by have := (c (x / 4)).isLt; dsimp [t]; omega
        obtain ⟨j, hjv, hjt⟩ := pick (x / 4) hv t htlt
        refine ⟨j, ⟨(chosen j).2 ?_, (mem j x hx).2 (.inl ⟨hv, ht, hjv, by omega⟩)⟩,
          fun l hl => ?_⟩
        · simp [hjv, hv, hjt, t]
        · have hm := (mem l x hx).1 hl.2
          have hm' : (l : ℕ) / 4 = x / 4 ∧ (l : ℕ) % 4 ≠ 0 := by
            simpa only [hv, ht, ne_eq, not_true_eq_false, false_and, true_and,
              not_le_of_gt hv, or_false] using hm
          have hs := (chosen l).1 hl.1
          rw [hm'.1, ite_eq_left hv] at hs
          apply Fin.ext
          rcases hs with hs | hs <;> omega
      · obtain ⟨j, hj⟩ := mk (4 * (x / 4)) (by omega)
        have hjv : (j : ℕ) / 4 = x / 4 := by omega
        have hjt : (j : ℕ) % 4 = 0 := by omega
        refine ⟨j, ⟨(chosen j).2 (by simp [hjv, hv, hjt]),
          (mem j x hx).2 (.inr (.inl ⟨hv, ht, hj⟩))⟩, fun l hl => ?_⟩
        have hm := (mem l x hx).1 hl.2
        simp [hv, ht, not_le_of_gt hv] at hm
        exact Fin.ext (hm.trans hj.symm)
    · have hge : n ≤ x / 4 := by omega
      have hcases (j : J) (hj : j ∈ S ∧ x ∈ (graphRows n es).get j) :
          ((j : ℕ) = x ∧ ¬ ∃ v, hit x v) ∨
            (hit x (j / 4) ∧ (j : ℕ) % 4 = x % 4) := by
        rcases (mem j x hx).1 hj.2 with h | h | h | h
        · exact (hv h.1).elim
        · exact (hv h.1).elim
        · exact .inl ⟨h.2, by simpa [h.2, hv] using (chosen j).1 hj.1⟩
        · have hs := (chosen j).1 hj.1
          rw [ite_eq_left h.2.1] at hs
          exact .inr ⟨⟨h.2.1, by omega, h.2.2.2.2⟩, h.2.2.2.1⟩
      by_cases he : ∃ v, hit x v
      · obtain ⟨v, hv', hvcolor, hvi⟩ := he
        obtain ⟨j, hjv, hjt⟩ := pick v hv' (x % 4) (by omega)
        refine ⟨j, ⟨(chosen j).2 (by simp [hjv, hv', hjt, hvcolor]),
          (mem j x hx).2 (.inr (.inr (.inr ⟨hge, hjv ▸ hv',
            by omega, hjt, by simpa [hjv] using hvi⟩)))⟩, fun l hl => ?_⟩
        rcases hcases l hl with h | ⟨⟨_, hlcolor, hli⟩, hlt⟩
        · exact False.elim (h.2 ⟨v, hv', hvcolor, hvi⟩)
        · have hidx : x / 4 - n < es.length := by omega
          have hmem : es.getD (x / 4 - n) (0, 0) ∈ es := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]
            exact List.getElem_mem _
          have hproper := hc _ hmem
          have hsame : c ((l : ℕ) / 4) = c v := Fin.ext (by omega)
          have hvl : (l : ℕ) / 4 = v := by
            rcases hvi with hvi | hvi <;> rcases hli with hli | hli
            · exact hli.symm.trans hvi
            · exact (hproper (by rw [hvi, hli, hsame])).elim
            · exact (hproper (by rw [hli, hvi, hsame])).elim
            · exact hli.symm.trans hvi
          exact Fin.ext (by omega)
      · obtain ⟨j, hj⟩ := mk x hx
        refine ⟨j, ⟨(chosen j).2 (by simpa [hj, hv] using he),
          (mem j x hx).2 (.inr (.inr (.inl ⟨hge, hj⟩)))⟩, fun l hl => ?_⟩
        rcases hcases l hl with h | h
        · exact Fin.ext (h.1.trans hj.symm)
        · exact (he ⟨_, h.1⟩).elim

open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.ClosestBinarySucc (incBits incBits_encodeNat)
open Cslib.Complexity.DenseSAT.Converter (bitEncode_cons bitEncode_eq_flatMap)
open Computability (encodeNat decodeNat)
open Function

private abbrev Bits := List Bool

private theorem polyId : IsPolyTime (id : Bits → Bits) := by
  let step : Unit → Bool → Unit × Bits := fun _ b => ((), [b])
  have h (s : Bits) : scan step (fun _ => []) () s = s := by
    induction s with
    | nil => rfl
    | cons b s ih => exact congrArg (b :: ·) ih
  simpa only [show scan step (fun _ => []) () = id from funext h] using
    (polyScan step (fun _ => []) ())

private theorem polyConst (o : Bits) : IsPolyTime (fun _ : Bits => o) := by
  let step : Unit → Bool → Unit × Bits := fun _ _ => ((), [])
  have h (s : Bits) : scan step (fun _ => o) () s = o := by
    induction s with
    | nil => rfl
    | cons _ _ ih => exact ih
  simpa only [show scan step (fun _ => o) () = (fun _ => o) from funext h] using
    (polyScan step (fun _ => o) ())

/-- The iterated machine can use any polynomial bound on all intermediate lengths. -/
private theorem polyIterate {f : Bits → Bits} (hf : IsPolyTime f) (p : Polynomial ℕ)
    (hp : ∀ s : Bits, ∀ i ≤ 3 * s.length + 1, (f^[i] s).length ≤ p.eval s.length) :
    IsPolyTime (fun s => f^[3 * s.length + 1] s) := by
  obtain ⟨h⟩ := hf
  let q := Polynomial.C 3 * p
  refine ⟨{
    tm := TM2Iteration.iterTM h.tm (TM2Composition.glue h h)
    inputAlphabet := h.inputAlphabet
    outputAlphabet := h.outputAlphabet
    time := Polynomial.C 4 * Polynomial.X + Polynomial.C 2 + (Polynomial.X + 1) *
      (h.time.comp q + Polynomial.C 4 * q + Polynomial.C 3)
    outputsFun := fun b => Classical.choice ?_ }⟩
  let N := (bitEncode b).length
  let φ := TM2Composition.glue h h
  have hN : (TM2Iteration.inp h b).length = N := List.length_map _
  have hN' : N = 3 * b.length := length_bitEncode_bits _
  have P₁ := TM2Iteration.cnt_loop φ (TM2Iteration.inp h b) h.tm.initialState none
    (Turing.initList h.tm (TM2Iteration.inp h b)).stk [] []
    (TM2Iteration.initList_stk_self _)
  rw [TM2Iteration.update_initList_stk] at P₁
  have P₂ := TM2Iteration.rst_loop φ ((TM2Iteration.inp h b).reverse ++ [])
    h.tm.initialState none (fun _ => []) ((TM2Iteration.inp h b).reverse ++ [])
  have ht : ((TM2Iteration.inp h b).reverse ++ []).reverse ++
      (fun _ => ([] : List (TM2Composition.X h.tm))) h.tm.k₀ = TM2Iteration.inp h b := by simp
  rw [ht, TM2Composition.update_nil_eq_initList] at P₂
  obtain ⟨k, hk, P₃⟩ := TM2Iteration.run_loop h (q.eval N) N b
    ((TM2Iteration.inp h b).reverse ++ []) (by simp [hN]) (fun i hi => by
      change (bitEncode (f^[i] b)).length ≤ _
      rw [length_bitEncode_bits]
      have hb := hp b i (by omega)
      have hm := TM2Composition.eval_mono p (show b.length ≤ N by omega)
      simp [q]
      omega)
  refine ⟨⟨⟨k + (2 * ((TM2Iteration.inp h b).reverse ++ []).length + 1) +
    (2 * (TM2Iteration.inp h b).length + 1), ?_⟩, ?_⟩⟩
  · change (flip bind (TM2Iteration.iterTM h.tm φ).step)^[_]
        (some (Turing.initList (TM2Iteration.iterTM h.tm φ) (TM2Iteration.inp h b))) =
      some (Turing.haltList (TM2Iteration.iterTM h.tm φ)
        (TM2Iteration.out h (f^[3 * b.length + 1] b)))
    rw [TM2Iteration.initList_iterTM φ, TM2Iteration.haltList_iterTM φ]
    change (flip bind (Turing.TM2.step (TM2Iteration.prog h.tm φ)))^[_] _ = _
    erw [iterate_add_apply (flip bind (Turing.TM2.step (TM2Iteration.prog h.tm φ))),
      iterate_add_apply (flip bind (Turing.TM2.step (TM2Iteration.prog h.tm φ)))]
    rw [hN'] at P₃
    erw [P₁, P₂]
    exact P₃
  · change _ ≤ (Polynomial.C 4 * Polynomial.X + Polynomial.C 2 + (Polynomial.X + 1) *
        (h.time.comp q + Polynomial.C 4 * q + Polynomial.C 3)).eval N
    simp only [List.length_append, List.length_reverse, List.length_nil, Nat.add_zero, hN,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_one, Polynomial.eval_comp]
    omega

private theorem polyOutputLength {f : Bits → Bits} (hf : IsPolyTime f) :
    ∃ p : Polynomial ℕ, ∀ s : Bits, (f s).length ≤ p.eval s.length := by
  obtain ⟨h⟩ := hf
  refine ⟨(TM2Composition.midPoly h).comp (Polynomial.C 3 * Polynomial.X), fun s => ?_⟩
  obtain ⟨⟨k, hk⟩, htime⟩ := h.outputsFun s
  change k ≤ h.time.eval (bitEncode s).length at htime
  have hl := TM2Composition.length_iter h.tm h.tm.k₁ _ _ _ hk
  rw [TM2Composition.haltList_stk_self] at hl
  have hi := TM2Composition.initList_stk_length_le h.tm
    ((bitEncode s).map h.inputAlphabet.invFun) h.tm.k₁
  change ((bitEncode (f s)).map h.outputAlphabet.invFun).length ≤
    ((Turing.initList h.tm ((bitEncode s).map h.inputAlphabet.invFun)).stk h.tm.k₁).length +
      TM2Composition.pushBound h.tm * k at hl
  simp only [List.length_map, length_bitEncode_bits] at hi hl htime
  have hmul := Nat.mul_le_mul_left (TM2Composition.pushBound h.tm) htime
  simp [Polynomial.eval_comp, TM2Composition.midPoly]
  omega

private def skipFrames : ℕ → Bits → Bits
  | 0 => id
  | k + 1 => afterFrame ∘ skipFrames k

private theorem polySkipFrames (k : ℕ) : IsPolyTime (skipFrames k) := by
  induction k with
  | zero => exact polyId
  | succ k ih => exact ih.comp polyAfterFrame

private theorem length_skipFrames (k : ℕ) (s : Bits) :
    (skipFrames k s).length ≤ s.length := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => exact (length_afterFrame_le _).trans ih

private theorem length_firstFrame_le (s : Bits) : (firstFrame s).length ≤ s.length := by
  have := length_frames s
  omega

private theorem length_frameAtMost (k : ℕ) (s : Bits) :
    (firstFrame (skipFrames k s)).length ≤ s.length :=
  (length_firstFrame_le _).trans (length_skipFrames _ _)

private def incStep (carry bit : Bool) : Bool × Bits :=
  (carry && bit, [Bool.xor carry bit])

private theorem inc_eq_scan (s : Bits) (carry : Bool) :
    scan incStep (fun b => if b then [true] else []) carry s =
      if carry then incBits s else s := by
  induction s generalizing carry with
  | nil => cases carry <;> rfl
  | cons b s ih => cases carry <;> cases b <;> simp [scan, incStep, incBits, ih]

private theorem polyInc : IsPolyTime incBits := by
  convert polyScan incStep (fun b => if b then [true] else []) true using 1
  funext s
  exact ((inc_eq_scan s true).trans (ite_eq_left rfl)).symm

private theorem length_inc (s : Bits) : (incBits s).length ≤ s.length + 1 := by
  induction s with
  | nil => decide
  | cons b s ih =>
    cases b
    · simp [incBits]
    · simp only [incBits, List.length_cons]
      omega

/-- A batch keeps a read-only context, a unary and binary index, an unread list of frames,
and the concatenation of the emitted words. -/
private def batchState (c u b xs o : Bits) : Bits :=
  delimit c ++ (delimit u ++ (delimit b ++ (delimit xs ++ o)))

private def batchStep (emit : Bits → Bits) (s : Bits) : Bits :=
  let c := firstFrame s
  let u := firstFrame (skipFrames 1 s)
  let b := firstFrame (skipFrames 2 s)
  let xs := firstFrame (skipFrames 3 s)
  let o := skipFrames 4 s
  if xs.isEmpty then s
  else batchState c (true :: u) (incBits b) (afterFrame xs)
    (o ++ emit (delimit c ++ (delimit u ++ (delimit b ++ firstFrame xs))))

private theorem batchStep_state (emit : Bits → Bits) (c u b x xs o : Bits) :
    batchStep emit (batchState c u b (delimit x ++ xs) o) =
      batchState c (true :: u) (incBits b) xs
        (o ++ emit (delimit c ++ (delimit u ++ (delimit b ++ x)))) := by
  have h : (delimit x ++ xs).isEmpty = false := by cases x <;> rfl
  simp only [batchStep, batchState, skipFrames, comp_apply, id_eq,
    firstFrame_delimit, afterFrame_delimit, h, Bool.false_eq_true, ite_false]

private theorem batchStep_done (emit : Bits → Bits) (c u b o : Bits) :
    batchStep emit (batchState c u b [] o) = batchState c u b [] o := by
  simp [batchStep, batchState, skipFrames]

private theorem polyBatchStep {emit : Bits → Bits} (he : IsPolyTime emit) :
    IsPolyTime (batchStep emit) := by
  have hc := polyFirstFrame
  have hu := (polySkipFrames 1).comp polyFirstFrame
  have hb := (polySkipFrames 2).comp polyFirstFrame
  have hx := (polySkipFrames 3).comp polyFirstFrame
  have ho := polySkipFrames 4
  have he' := (polyPack hc (polyPack hu (polyPack hb (hx.comp polyFirstFrame)))).comp he
  exact polyIte (hx.comp polyIsEmpty) polyId
    (polyPack hc (polyPack (polyAppend (polyConst [true]) hu)
      (polyPack (hb.comp polyInc) (polyPack (hx.comp polyAfterFrame) (polyAppend ho he')))))

private theorem polyBatchIter {emit : Bits → Bits} (he : IsPolyTime emit) :
    IsPolyTime (fun s : Bits => (batchStep emit)^[3 * s.length + 1] s) := by
  obtain ⟨p, hp⟩ := polyOutputLength he
  let q := p.comp (Polynomial.C 19 * Polynomial.X + Polynomial.C 3)
  apply polyIterate (polyBatchStep he)
    (Polynomial.C 21 * Polynomial.X + Polynomial.C 8 + (Polynomial.C 3 * Polynomial.X + 1) * q)
  intro s i hi
  let N := s.length
  let z (i : ℕ) := (batchStep emit)^[i] s
  have bound : ∀ i ≤ 3 * N + 1,
      (firstFrame (z i)).length ≤ N ∧
      (firstFrame (skipFrames 3 (z i))).length ≤ N ∧
      (firstFrame (skipFrames 1 (z i))).length ≤ N + i ∧
      (firstFrame (skipFrames 2 (z i))).length ≤ N + i ∧
      (skipFrames 4 (z i)).length ≤ N + i * q.eval N ∧
      (z i).length ≤ 9 * N + 4 * i + 4 + i * q.eval N := by
    intro i
    induction i with
    | zero =>
      intro _
      simp only [z, iterate_zero_apply, Nat.add_zero, Nat.zero_mul, mul_zero]
      exact ⟨length_firstFrame_le _, length_frameAtMost _ _, length_frameAtMost _ _,
        length_frameAtMost _ _, length_skipFrames _ _, by omega⟩
    | succ i ih =>
      intro hi
      obtain ⟨hc, hx, hu, hb, ho, hz⟩ := ih (by omega)
      have hstep : z (i + 1) = batchStep emit (z i) := iterate_succ_apply' _ _ _
      rw [hstep]
      simp only [batchStep]
      split
      · rw [Nat.succ_mul]
        exact ⟨hc, hx, by omega, by omega, by omega, by omega⟩
      · let c := firstFrame (z i)
        let u := firstFrame (skipFrames 1 (z i))
        let b := firstFrame (skipFrames 2 (z i))
        let xs := firstFrame (skipFrames 3 (z i))
        let o := skipFrames 4 (z i)
        change c.length ≤ N at hc
        change xs.length ≤ N at hx
        change u.length ≤ N + i at hu
        change b.length ≤ N + i at hb
        change o.length ≤ N + i * q.eval N at ho
        let a := delimit c ++ (delimit u ++ (delimit b ++ firstFrame xs))
        have harg : a.length ≤ 19 * N + 3 := by
          have h := length_firstFrame_le xs
          simp only [a, List.length_append, length_delimit]
          omega
        have helen : (emit a).length ≤ q.eval N := by
          simpa [q, Polynomial.eval_comp] using (hp a).trans (TM2Composition.eval_mono p harg)
        have hxr := length_afterFrame_le xs
        have hbi := length_inc b
        let w := batchState c (true :: u) (incBits b) (afterFrame xs) (o ++ emit a)
        change (firstFrame w).length ≤ N ∧
          (firstFrame (skipFrames 3 w)).length ≤ N ∧
          (firstFrame (skipFrames 1 w)).length ≤ N + (i + 1) ∧
          (firstFrame (skipFrames 2 w)).length ≤ N + (i + 1) ∧
          (skipFrames 4 w).length ≤ N + (i + 1) * q.eval N ∧
          w.length ≤ 9 * N + 4 * (i + 1) + 4 + (i + 1) * q.eval N
        simp only [w, batchState, skipFrames, comp_apply, id_eq, firstFrame_delimit,
          afterFrame_delimit, List.length_append, List.length_cons, length_delimit]
        rw [Nat.succ_mul]
        exact ⟨hc, by omega, by omega, by omega, by omega, by omega⟩
  have h := (bound i hi).2.2.2.2.2
  change i ≤ 3 * N + 1 at hi
  have hm := Nat.mul_le_mul_right (q.eval N) hi
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_one]
  change (z i).length ≤ 21 * N + 8 + (3 * N + 1) * q.eval N
  omega

private def frames (ps : List Bits) : Bits := ps.flatMap delimit

private def emitFrames (emit : Bits → Bits) (c : Bits) (k : ℕ) : List Bits → Bits
  | [] => []
  | x :: xs => emit (delimit c ++
      (delimit (List.replicate k true) ++ (delimit (encodeNat k) ++ x))) ++
        emitFrames emit c (k + 1) xs

private theorem batch_iter (emit : Bits → Bits) (ps : List Bits)
    (c : Bits) (k : ℕ) (o : Bits) (i : ℕ) (hi : ps.length ≤ i) :
    (batchStep emit)^[i] (batchState c (List.replicate k true) (encodeNat k) (frames ps) o) =
      batchState c (List.replicate (k + ps.length) true) (encodeNat (k + ps.length)) []
        (o ++ emitFrames emit c k ps) := by
  induction ps generalizing i k o with
  | nil =>
    simp only [List.length_nil, Nat.add_zero, emitFrames, List.append_nil]
    apply Function.iterate_fixed
    exact batchStep_done _ _ _ _ _
  | cons x ps ih =>
    cases i with
    | zero => simp at hi
    | succ i =>
      rw [iterate_succ_apply]
      change (batchStep emit)^[i]
        (batchStep emit (batchState c (List.replicate k true) (encodeNat k)
          (delimit x ++ frames ps) o)) = _
      rw [batchStep_state, ← List.replicate_succ, incBits_encodeNat, ih _ _ _ (by simpa using hi)]
      simp [emitFrames, List.append_assoc, Nat.add_assoc, Nat.add_comm 1]

/-- Run one emission per frame, returning the framed final index followed by the output. -/
private def batch (emit : Bits → Bits) (s : Bits) : Bits :=
  let start := batchState (firstFrame s) [] [] (afterFrame s) []
  let done := (batchStep emit)^[3 * start.length + 1] start
  delimit (firstFrame (skipFrames 2 done)) ++ skipFrames 4 done

private theorem polyBatch {emit : Bits → Bits} (he : IsPolyTime emit) :
    IsPolyTime (batch emit) :=
  ((polyPack polyFirstFrame (polyPack (polyConst []) (polyPack (polyConst [])
    (polyPack polyAfterFrame (polyConst []))))).comp (polyBatchIter he)).comp
      (polyPack ((polySkipFrames 2).comp polyFirstFrame) (polySkipFrames 4))

private theorem batch_frames (emit : Bits → Bits) (c : Bits) (ps : List Bits) :
    batch emit (delimit c ++ frames ps) =
      delimit (encodeNat ps.length) ++ emitFrames emit c 0 ps := by
  have hl : ps.length ≤ (frames ps).length := by
    induction ps with
    | nil => simp [frames]
    | cons x ps ih => simp [frames, length_delimit] at ih ⊢; omega
  let start := batchState c (List.replicate 0 true) (encodeNat 0) (frames ps) []
  have hi : ps.length ≤ 3 * start.length + 1 := by
    simp only [start, batchState, List.length_append, length_delimit]
    omega
  simp only [batch, firstFrame_delimit, afterFrame_delimit]
  change delimit (firstFrame (skipFrames 2 ((batchStep emit)^[3 * start.length + 1] start))) ++
    skipFrames 4 ((batchStep emit)^[3 * start.length + 1] start) = _
  rw [show (batchStep emit)^[3 * start.length + 1] start = _ from
    batch_iter emit ps c 0 [] _ hi]
  simp only [Nat.zero_add, List.nil_append, batchState, skipFrames, comp_apply, id_eq,
    firstFrame_delimit, afterFrame_delimit]

/-- Each vertex contributes an empty record. Each edge contributes a pair of unary endpoints. -/
private def edgeRecord (e : ℕ × ℕ) : Bits :=
  delimit (List.replicate e.1 true) ++ List.replicate e.2 true

private theorem edgeRecord_nonempty (e : ℕ × ℕ) : (edgeRecord e).isEmpty = false := by
  obtain ⟨u, v⟩ := e
  cases u <;> rfl

private def graphRecords (n : ℕ) (es : List (ℕ × ℕ)) : List Bits :=
  List.replicate n [] ++ es.map edgeRecord

private def graphScanStep : (Bool × Bool) → Bool → (Bool × Bool) × Bits
  | (false, _), true => ((false, false), [false])
  | (false, _), false => ((true, false), [])
  | (true, false), true => ((true, false), [true, true, true, true])
  | (true, false), false => ((true, true), [true, false])
  | (true, true), true => ((true, true), [true, true])
  | (true, true), false => ((true, false), [false])

private def graphScan := scan graphScanStep (fun _ => []) (false, false)

private theorem graphScan_encode (n : ℕ) (es : List (ℕ × ℕ)) :
    graphScan (encodeE n es) = frames (graphRecords n es) := by
  have second (v : ℕ) (r : Bits) :
      scan graphScanStep (fun _ => []) (true, true) (List.replicate v true ++ false :: r) =
        delimit (List.replicate v true) ++
          scan graphScanStep (fun _ => []) (true, false) r := by
    induction v with
    | zero => rfl
    | succ v ih => simp [List.replicate_succ, scan, graphScanStep, delimit, ih]
  have first (u v : ℕ) (r : Bits) :
      scan graphScanStep (fun _ => []) (true, false)
          (List.replicate u true ++ false :: (List.replicate v true ++ false :: r)) =
        delimit (edgeRecord (u, v)) ++ scan graphScanStep (fun _ => []) (true, false) r := by
    induction u with
    | zero => simp [edgeRecord, scan, graphScanStep, delimit, second]
    | succ u ih =>
      change [true, true, true, true] ++ scan graphScanStep (fun _ => []) (true, false)
          (List.replicate u true ++ false :: (List.replicate v true ++ false :: r)) =
        [true, true, true, true] ++ (delimit (edgeRecord (u, v)) ++
          scan graphScanStep (fun _ => []) (true, false) r)
      rw [ih]
  have edges :
      scan graphScanStep (fun _ => []) (true, false) (edgeBits es) =
        frames (es.map edgeRecord) := by
    induction es with
    | nil => rfl
    | cons e es ih =>
      obtain ⟨u, v⟩ := e
      have h : edgeBits ((u, v) :: es) =
          List.replicate u true ++ false :: (List.replicate v true ++ false :: edgeBits es) := by
        simp [edgeBits, List.append_assoc]
      rw [h, first, ih]
      rfl
  rw [encodeE_eq]
  induction n with
  | zero => exact edges
  | succ n ih =>
    change false :: graphScan (List.replicate n true ++ false :: edgeBits es) = _
    rw [ih]
    rfl

private def slot (t : Fin 4) (b : Bits) : Bits :=
  if b.isEmpty then encodeNat t else [decide (t.val % 2 = 1), decide (t.val / 2 = 1)] ++ b

private theorem polySlot (t : Fin 4) : IsPolyTime (slot t) :=
  polyIte polyIsEmpty (polyConst _) (polyAppend (polyConst _) polyId)

private theorem slot_encode (t : Fin 4) (p : ℕ) :
    slot t (encodeNat p) = encodeNat (4 * p + t) := by
  by_cases h : p = 0
  · subst p; simp [slot, TM2Recursive.encodeNat_zero]
  have hp : (encodeNat p).isEmpty = false := by
    rw [TM2Recursive.encodeNat_eq_cons h]
    rfl
  have ht := t.isLt
  have h₁ : 4 * p + (t : ℕ) ≠ 0 := by omega
  have h₂ : (4 * p + (t : ℕ)) / 2 ≠ 0 := by omega
  have h₃ : (4 * p + (t : ℕ)) / 2 / 2 = p := by omega
  have h₄ : (4 * p + (t : ℕ)) % 2 = (t : ℕ) % 2 := by omega
  have h₅ : (4 * p + (t : ℕ)) / 2 % 2 = (t : ℕ) / 2 := by omega
  rw [slot, ite_eq_right (by simp [hp]), TM2Recursive.encodeNat_eq_cons h₁,
    TM2Recursive.encodeNat_eq_cons h₂, h₃, h₄, h₅]
  rfl

private theorem unary_decode_eq (a b : ℕ) :
    decodeNat (List.replicate a true) = decodeNat (List.replicate b true) ↔ a = b := by
  have h (k : ℕ) : encodeNat (decodeNat (List.replicate k true)) = List.replicate k true := by
    apply (Cslib.Complexity.SatVerifier.encodeNat_decodeNat_eq_iff _).mpr
    cases k <;> simp [List.getLast?_replicate]
  constructor
  · intro he
    have hs := congrArg encodeNat he
    rw [h, h] at hs
    simpa using congrArg List.length hs
  · rintro rfl
    rfl

private def emitArg (c : Bits) (p : ℕ) (r : Bits) : Bits :=
  delimit c ++ (delimit (List.replicate p true) ++ (delimit (encodeNat p) ++ r))

private theorem emitFrames_append (emit : Bits → Bits) (c : Bits) (k : ℕ) (ps qs : List Bits) :
    emitFrames emit c k (ps ++ qs) =
      emitFrames emit c k ps ++ emitFrames emit c (k + ps.length) qs := by
  induction ps generalizing k with
  | nil => simp [emitFrames]
  | cons x ps ih => simp [emitFrames, ih, List.append_assoc, Nat.add_comm 1, Nat.add_assoc]

private theorem emitFrames_range (emit : Bits → Bits) (c : Bits) (k : ℕ) (ps : List Bits) :
    emitFrames emit c k ps = (List.range ps.length).flatMap
      (fun i => emit (emitArg c (k + i) (ps.getD i []))) := by
  induction ps generalizing k with
  | nil => rfl
  | cons x ps ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
    simp only [emitFrames, ih, emitArg, Nat.add_zero, List.getD_cons_zero,
      List.getD_cons_succ, Nat.succ_eq_add_one, Nat.add_right_comm, Nat.add_assoc]

private def emitIncident (t : Fin 4) (s : Bits) : Bits :=
  let v := firstFrame s
  let b := firstFrame (skipFrames 2 s)
  let r := skipFrames 3 s
  if !r.isEmpty && (decide (decodeNat (firstFrame r) = decodeNat v) ||
      decide (decodeNat (afterFrame r) = decodeNat v)) then delimit (slot t b) else []

private theorem polyEmitIncident (t : Fin 4) : IsPolyTime (emitIncident t) := by
  have hr := polySkipFrames 3
  have hp := polyNatEq (hr.comp polyFirstFrame) polyFirstFrame
  have hq := polyNatEq (hr.comp polyAfterFrame) polyFirstFrame
  exact polyIte ((polyNotB (hr.comp polyIsEmpty)).combine Bool.and (hp.combine Bool.or hq))
    ((((polySkipFrames 2).comp polyFirstFrame).comp (polySlot t)).comp polyDelimit) (polyConst [])

private theorem emitIncident_vertex (t : Fin 4) (v j : ℕ) :
    emitIncident t (emitArg (List.replicate v true) j []) = [] := by
  have h : afterFrame (delimit (encodeNat j)) = [] := by
    simpa only [List.append_nil] using afterFrame_delimit (encodeNat j) []
  simp [emitIncident, emitArg, skipFrames, h]

private theorem emitIncident_edge (t : Fin 4) (v p : ℕ) (e : ℕ × ℕ) :
    emitIncident t (emitArg (List.replicate v true) p (edgeRecord e)) =
      if incident v e then delimit (bitEncode (4 * p + (t : ℕ))) else [] := by
  simp only [emitIncident, emitArg, skipFrames, comp_apply, id_eq, firstFrame_delimit,
    afterFrame_delimit, edgeRecord_nonempty, Bool.not_false, Bool.true_and, slot_encode,
    BinaryNatEncoding.bitEncode_nat]
  simp only [edgeRecord, firstFrame_delimit, afterFrame_delimit, unary_decode_eq,
    Bool.or_eq_true, decide_eq_true_eq, incident]
  by_cases h : e.1 = v ∨ e.2 = v <;> simp [h]

private theorem incident_words (n : ℕ) (es : List (ℕ × ℕ)) (v : ℕ) (t : Fin 4) :
    afterFrame (batch (emitIncident t)
      (delimit (List.replicate v true) ++ frames (graphRecords n es))) =
      bitEncode (((List.range es.length).filter
        fun k => decide (incident v (es.getD k (0, 0)))).map fun k => 4 * (n + k) + (t : ℕ)) := by
  rw [batch_frames, afterFrame_delimit, graphRecords, emitFrames_append]
  have hnil (k : ℕ) :
      emitFrames (emitIncident t) (List.replicate v true) k (List.replicate n []) = [] := by
    induction n generalizing k with
    | zero => rfl
    | succ n ih =>
      rw [List.replicate_succ, emitFrames, ← emitArg, emitIncident_vertex, ih]
      rfl
  rw [hnil, List.nil_append, List.length_replicate, Nat.zero_add, emitFrames_range,
    List.length_map, bitEncode_eq_flatMap, List.flatMap_map]
  generalize hks : List.range es.length = ks
  have hbound : ∀ k ∈ ks, k < es.length := by simp [← hks]
  clear hks
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    have hk := hbound k (by simp)
    have hh : (es.map edgeRecord).getD k [] = edgeRecord (es.getD k (0, 0)) := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
    rw [List.flatMap_cons, hh, emitIncident_edge, ih (fun j hj => hbound j (by simp [hj]))]
    by_cases he : incident v (es.getD k (0, 0))
    · simp only [List.filter_cons, ite_eq_left he, decide_eq_true_eq, List.flatMap_cons]
    · simp only [List.filter_cons, ite_eq_right he, decide_eq_true_eq, List.nil_append]

private def emitRow (t : Fin 4) (s : Bits) : Bits :=
  let c := firstFrame s
  let u := firstFrame (skipFrames 1 s)
  let b := firstFrame (skipFrames 2 s)
  let r := skipFrames 3 s
  delimit (if r.isEmpty then
    if t = 0 then delimit (slot 1 b) ++ delimit (slot 2 b) ++ delimit (slot 3 b)
    else delimit (slot 0 b) ++ afterFrame (batch (emitIncident t) (delimit u ++ c))
    else delimit (slot t b))

private theorem polyEmitRow (t : Fin 4) : IsPolyTime (emitRow t) := by
  have hs (i : Fin 4) := (((polySkipFrames 2).comp polyFirstFrame).comp (polySlot i)).comp
    polyDelimit
  have hrest := ((polyPack ((polySkipFrames 1).comp polyFirstFrame) polyFirstFrame).comp
    (polyBatch (polyEmitIncident t))).comp polyAfterFrame
  apply (polyIte ((polySkipFrames 3).comp polyIsEmpty) ?_ (hs t)).comp polyDelimit
  split
  · exact polyAppend (polyAppend (hs 1) (hs 2)) (hs 3)
  · exact polyAppend (hs 0) hrest

private def emitRows (s : Bits) : Bits :=
  emitRow 0 s ++ emitRow 1 s ++ emitRow 2 s ++ emitRow 3 s

private theorem polyEmitRows : IsPolyTime emitRows :=
  polyAppend (polyAppend (polyAppend (polyEmitRow 0) (polyEmitRow 1)) (polyEmitRow 2))
    (polyEmitRow 3)

private theorem graphRecords_length (n : ℕ) (es : List (ℕ × ℕ)) :
    (graphRecords n es).length = n + es.length := by simp [graphRecords]

private theorem graphRecords_empty (n : ℕ) (es : List (ℕ × ℕ)) {p : ℕ}
    (hp : p < n + es.length) :
    ((graphRecords n es).getD p []).isEmpty = decide (p < n) := by
  by_cases h : p < n
  · have hl : p < (List.replicate n ([] : Bits)).length := by simpa using h
    simp [graphRecords, List.getD_eq_getElem?_getD, List.getElem?_append_left hl, h]
  · have hr : (List.replicate n ([] : Bits)).length ≤ p := by simpa using Nat.le_of_not_lt h
    have hk : p - n < es.length := by omega
    simp [graphRecords, List.getD_eq_getElem?_getD, List.getElem?_append_right hr,
      List.getElem?_eq_getElem hk, h, edgeRecord_nonempty]

private theorem emitRow_correct (n : ℕ) (es : List (ℕ × ℕ)) {p : ℕ}
    (hp : p < n + es.length) (t : Fin 4) :
    emitRow t (emitArg (frames (graphRecords n es)) p ((graphRecords n es).getD p [])) =
      delimit (bitEncode (graphRow n es p t)) := by
  simp only [emitRow, emitArg, skipFrames, comp_apply, id_eq, afterFrame_delimit,
    firstFrame_delimit, graphRecords_empty n es hp, decide_eq_true_eq, slot_encode]
  by_cases h : p < n
  · by_cases ht : t = 0
    · subst t
      simp [h, graphRow, bitEncode_cons, BinaryNatEncoding.bitEncode_nat, List.append_assoc,
        show bitEncode ([] : List ℕ) = [] from rfl]
    · have ht' : (t : ℕ) ≠ 0 := fun hh => ht (Fin.ext hh)
      simp [h, ht, graphRow, ht', bitEncode_cons, incident_words,
        BinaryNatEncoding.bitEncode_nat]
  · simp [h, graphRow, bitEncode_cons, BinaryNatEncoding.bitEncode_nat,
      show bitEncode ([] : List ℕ) = [] from rfl]

private theorem range_quads (m : ℕ) :
    List.range (4 * m) = (List.range m).flatMap
      (fun j => (List.range 4).map fun t => 4 * j + t) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Nat.mul_succ, List.range_add, ih, List.range_succ (n := m),
      List.flatMap_append, List.flatMap_singleton]

private theorem graphRows_blocks (n : ℕ) (es : List (ℕ × ℕ)) :
    graphRows n es = (List.range (n + es.length)).flatMap
      (fun p => [graphRow n es p 0, graphRow n es p 1,
        graphRow n es p 2, graphRow n es p 3]) := by
  have h : graphRows n es = (List.range (graphSize n es)).map
      (fun j => graphRow n es (j / 4) (j % 4)) := by
    apply List.ext_getElem
    · simp [graphRows_length]
    · simp [graphRows, List.getElem_range]
  rw [h, graphSize, range_quads, List.map_flatMap]
  apply List.flatMap_congr
  intro j _
  have hdiv (i : ℕ) (hi : i < 4) : (4 * j + i) / 4 = j := by omega
  have hmod (i : ℕ) (hi : i < 4) : (4 * j + i) % 4 = i := by omega
  change [_, _, _, _] = _
  simp only [hdiv _ (by decide : 0 < 4), hdiv _ (by decide : 1 < 4),
    hdiv _ (by decide : 2 < 4), hdiv _ (by decide : 3 < 4),
    hmod _ (by decide : 0 < 4), hmod _ (by decide : 1 < 4),
    hmod _ (by decide : 2 < 4), hmod _ (by decide : 3 < 4)]

private def finishGraph (z : Bits) : Bits :=
  let b := slot 0 (firstFrame z)
  delimit b ++ (delimit (afterFrame z) ++ b)

private def graphReduce (s : Bits) : Bits :=
  let p := graphScan s
  finishGraph (batch emitRows (delimit p ++ p))

private theorem polyGraphReduce : IsPolyTime graphReduce := by
  have hp : IsPolyTime graphScan := polyScan _ _ _
  have hz : IsPolyTime (fun s => batch emitRows (delimit (graphScan s) ++ graphScan s)) :=
    (polyPack hp hp).comp (polyBatch polyEmitRows)
  have hb := polyFirstFrame.comp (polySlot 0)
  have hf : IsPolyTime finishGraph := polyPack hb (polyPack polyAfterFrame hb)
  change IsPolyTime (finishGraph ∘ fun s => batch emitRows (delimit (graphScan s) ++ graphScan s))
  exact hz.comp hf

private theorem graphReduce_encode (n : ℕ) (es : List (ℕ × ℕ)) :
    graphReduce (encodeE n es) = bitEncode (graphInstance n es) := by
  simp only [graphReduce, finishGraph, graphScan_encode, batch_frames, firstFrame_delimit,
    afterFrame_delimit, graphRecords_length, slot_encode]
  have hrows : emitFrames emitRows (frames (graphRecords n es)) 0 (graphRecords n es) =
      bitEncode (graphRows n es) := by
    rw [emitFrames_range, graphRecords_length, graphRows_blocks, bitEncode_eq_flatMap,
      List.flatMap_assoc]
    apply List.flatMap_congr
    intro p hp
    have h (t : Fin 4) := emitRow_correct n es (List.mem_range.1 hp) t
    simp only [Nat.zero_add, emitRows, h, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.append_assoc]
    rfl
  rw [hrows]
  rfl

private theorem graphReduce_correct (n : ℕ) (es : List (ℕ × ℕ))
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    col3Dec (encodeE n es) = minimumExactCoverDec (graphReduce (encodeE n es)) := by
  have hr : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e he => ⟨(hb e he).1, (hb e he).2.1⟩
  rw [Bool.eq_iff_iff, col3Dec_encodeE_eq_true, graphReduce_encode,
    colorable_iff_exists_colProper hb]
  rw [and_iff_right hr]
  simp only [minimumExactCoverDec, bitDecode_bitEncode, decide_eq_true_eq,
    graph_wellFormed, true_and, graph_feasible n es hb]

end Helpers

/-- **SAT reduces to MINIMUM EXACT COVER.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Crescenzi and Kann, MINIMUM EXACT COVER; Karp (1972). -/
public theorem satDec_polyManyOneRed_minimumExactCover :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec minimumExactCoverDec
    := by
  refine ⟨graphReduce ∘ Cslib.Complexity.Karp.reduceCol,
    Cslib.Complexity.Karp.isPolyTime_reduceCol.comp polyGraphReduce, ?_⟩
  intro x
  apply (Cslib.Complexity.Karp.satDec_eq_col3Dec_reduceCol x).trans
  cases hd : Cslib.CookLevin.decodeCNF x with
  | some φ =>
    simp only [Function.comp_apply, Cslib.Complexity.Karp.reduceCol, hd,
      Cslib.Complexity.Karp.toCol]
    apply graphReduce_correct
    intro e he
    exact (Cslib.Complexity.Karp.colGood_colSt φ).em_lt e (List.mem_reverse.1 he)
  | none =>
    simp only [Function.comp_apply, Cslib.Complexity.Karp.reduceCol, hd,
      Cslib.Complexity.Karp.noCol]
    apply graphReduce_correct
    decide

end MetaMathlibExt.Complexity.NPComplete.MinimumExactCover
