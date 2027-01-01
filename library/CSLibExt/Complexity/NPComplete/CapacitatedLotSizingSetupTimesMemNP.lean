/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CapacitatedLotSizingSetupTimesDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import MathlibExt.Combinatorics.Hall.Multiplicity
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Positivity

/-!
# Capacitated lot sizing with setup times belongs to NP

For binary input data and nonnegative real production quantities, the polynomial-time verifier
checks a table of integral workloads. Each well-formed feasible instance has an accepted table
whose encoded length is bounded by a cubic in the length of the canonical instance encoding.
The verifier rejects undecodable inputs and instances with inconsistent list lengths.
-/

namespace MetaMathlibExt.Complexity.NPComplete.CapacitatedLotSizingSetupTimes

open MetaMathlibExt BitstringEncoding Finset
open Cslib.Complexity.PolynomialEncoding FrameLoop

/-! ### Assigning integral units to periods -/

-- Assign each unit of work due at (j,t) to one slot in a period u ≤ t with z j u > 0.
-- The matching can be large; only its counts by item and period go in the certificate.
private theorem lotRoundWork {J T : Type} [Fintype J] [Fintype T] [LinearOrder T]
    (d : J → T → ℕ) (c : T → ℕ) (z : J → T → ℝ) (hz : ∀ j t, 0 ≤ z j t)
    (hd : ∀ j t, ((∑ u ∈ univ.filter (· ≤ t), d j u : ℕ) : ℝ) ≤
      ∑ u ∈ univ.filter (· ≤ t), z j u)
    (hc : ∀ t, ∑ j, z j t ≤ (c t : ℝ)) :
    ∃ w : J → T → ℕ, (∀ j t, 0 < w j t → 0 < z j t) ∧
      (∀ j t, ∑ u ∈ univ.filter (· ≤ t), d j u ≤ ∑ u ∈ univ.filter (· ≤ t), w j u) ∧
      ∀ t, ∑ j, w j t ≤ c t := by
  classical
  let slots (u : T) := ({u} : Finset T) ×ˢ range (c u)
  let S (p : J × T) := (univ.filter fun u => u ≤ p.2 ∧ 0 < z p.1 u).biUnion slots
  let a (p : J × T) := d p.1 p.2
  have hall (D : Finset (J × T)) : ∑ p ∈ D, a p ≤ (D.biUnion S).card := by
    let U := univ.filter fun u => ∃ p ∈ D, u ≤ p.2 ∧ 0 < z p.1 u
    -- For each item only its last selected deadline is needed in the cut bound.
    have row (j : J) : ((∑ t ∈ univ.filter (fun t => (j, t) ∈ D), d j t : ℕ) : ℝ) ≤
        ∑ u ∈ U, z j u := by
      let A := univ.filter fun t => (j, t) ∈ D
      by_cases hA : A.Nonempty
      · let t := A.max' hA
        have ht : (j, t) ∈ D := (mem_filter.mp (A.max'_mem hA)).2
        have hsub : A ⊆ univ.filter (· ≤ t) := fun u hu =>
          mem_filter.mpr ⟨mem_univ _, le_max' _ _ hu⟩
        refine le_trans (Nat.cast_le.mpr (sum_le_sum_of_subset hsub)) ((hd j t).trans ?_)
        rw [← sum_filter_of_ne (p := fun u => 0 < z j u)
          (fun u _ hu => lt_of_le_of_ne (hz j u) (Ne.symm hu))]
        refine sum_le_sum_of_subset_of_nonneg (fun u hu => ?_) (fun u _ _ => hz j u)
        obtain ⟨hu, hpos⟩ := mem_filter.mp hu
        exact mem_filter.mpr ⟨mem_univ _, (j, t), ht, (mem_filter.mp hu).2, hpos⟩
      · change ((∑ t ∈ A, d j t : ℕ) : ℝ) ≤ _
        rw [not_nonempty_iff_eq_empty.mp hA, sum_empty, Nat.cast_zero]
        exact sum_nonneg fun u _ => hz j u
    have htotal : ∑ p ∈ D, a p ≤ ∑ u ∈ U, c u := by
      apply Nat.cast_le (α := ℝ) |>.mp
      have hsum : ∑ p ∈ D, a p = ∑ j, ∑ t ∈ univ.filter (fun t => (j, t) ∈ D), d j t := by
        have h := Fintype.sum_prod_type (fun p : J × T => if p ∈ D then a p else 0)
        simpa only [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr (subset_univ D)] using h
      rw [hsum, Nat.cast_sum, Nat.cast_sum]
      refine (sum_le_sum fun j _ => row j).trans ?_
      rw [sum_comm]
      exact sum_le_sum fun u _ => hc u
    have hdis : (U : Set T).PairwiseDisjoint slots := by
      intro u _ v _ huv
      exact disjoint_left.mpr fun x hx hy => huv (by
        have h₁ := mem_singleton.mp (mem_product.mp hx).1
        have h₂ := mem_singleton.mp (mem_product.mp hy).1
        exact h₁.symm.trans h₂)
    have hcard : (U.biUnion slots).card = ∑ u ∈ U, c u := by
      rw [card_biUnion hdis]
      simp [slots]
    refine htotal.trans (hcard ▸ ?_)
    apply card_le_card
    intro x hx
    obtain ⟨u, hu, hs⟩ := mem_biUnion.mp hx
    obtain ⟨p, hp, h⟩ := (mem_filter.mp hu).2
    exact mem_biUnion.mpr ⟨p, hp, mem_biUnion.mpr ⟨u, mem_filter.mpr ⟨mem_univ _, h⟩, hs⟩⟩
  obtain ⟨f, hf, hinj⟩ := exists_injective_sigma_of_sum_le_card_biUnion S a hall
  let Q := Σ p : J × T, Fin (a p)
  let r (q : Q) := f q.1 q.2
  have hr (q : Q) : (r q).1 ≤ q.1.2 ∧ 0 < z q.1.1 (r q).1 ∧ (r q).2 < c (r q).1 := by
    obtain ⟨u, hu, h⟩ := mem_biUnion.mp (hf q.1 q.2)
    obtain ⟨ht, hp⟩ := (mem_filter.mp hu).2
    have he : (r q).1 = u := mem_singleton.mp (mem_product.mp h).1
    rw [he]
    exact ⟨ht, hp, mem_range.mp (mem_product.mp h).2⟩
  let B (j : J) := univ.filter fun q : Q => q.1.1 = j
  let W (j : J) (t : T) := (B j).filter fun q => (r q).1 = t
  refine ⟨fun j t => (W j t).card, ?_, ?_, ?_⟩
  · intro j t h
    obtain ⟨q, hq⟩ := card_pos.mp h
    obtain ⟨hb, ht⟩ := mem_filter.mp hq
    rw [← ht, ← (mem_filter.mp hb).2]
    exact (hr q).2.1
  · intro j t
    let A := univ.filter (· ≤ t)
    have hcard : ((B j).filter fun q => q.1.2 ≤ t).card = ∑ u ∈ A, d j u := by
      rw [card_eq_sum_ones, sum_filter, sum_filter, Fintype.sum_sigma, Fintype.sum_prod_type]
      simp [A, sum_filter, a, apply_ite Finset.card]
    rw [← hcard, sum_card_fiberwise_eq_card_filter (B j) A (fun q => (r q).1)]
    exact card_le_card fun q hq => mem_filter.mpr ⟨(mem_filter.mp hq).1,
      mem_filter.mpr ⟨mem_univ _, (hr q).1.trans (mem_filter.mp hq).2⟩⟩
  · intro t
    let E := univ.filter fun q : Q => (r q).1 = t
    have he : ∑ j, (W j t).card = E.card := by
      rw [card_eq_sum_card_fiberwise (f := fun q : Q => q.1.1) (t := univ)
        (s := E) (fun _ _ => mem_univ _)]
      exact sum_congr rfl fun j _ => by simp [W, B, E, filter_filter, and_comm]
    rw [he, ← card_image_of_injective E (show Function.Injective r from hinj)]
    have hs : E.image r ⊆ slots t := by
      rintro _ h
      obtain ⟨q, hq, rfl⟩ := mem_image.mp h
      rw [← (mem_filter.mp hq).2]
      exact mem_product.mpr ⟨mem_singleton_self _, mem_range.mpr (hr q).2.2⟩
    simpa [slots] using card_le_card hs

/-! ### The workload certificate -/

private abbrev Lot := CapacitatedLotSizingSetupTimesInstance
private abbrev LotPlan (i : Lot) := Fin i.2.1.length → Fin i.1 → ℕ

private def lotDemand (i : Lot) (j : Fin i.2.1.length) (t : Fin i.1) :=
  (i.2.1.get j).2.2.getD t.val 0

private def lotCap (i : Lot) (t : Fin i.1) := i.2.2.getD t.val 0

-- A positive entry pays a setup. When processing is free it need only mark that setup:
-- the whole demand can be produced there. Otherwise the entry is the processing time.
private def lotCharge (a s w : ℕ) := (if a = 0 then 0 else w) + (if w = 0 then 0 else s)

private def lotValid (i : Lot) (w : LotPlan i) : Prop :=
  (∀ j t, let D := ∑ u ∈ univ.filter (· ≤ t), lotDemand i j u
          let W := ∑ u ∈ univ.filter (· ≤ t), w j u
          (i.2.1.get j).1 * D ≤ W ∧ (D = 0 ∨ 0 < W)) ∧
  ∀ t, ∑ j, lotCharge (i.2.1.get j).1 (i.2.1.get j).2.1 (w j t) ≤ lotCap i t

private theorem lotValid.sound {i : Lot} {w : LotPlan i} (h : lotValid i w) :
    CapacitatedLotSizingSetupTimesFeasible i := by
  let a (j : Fin i.2.1.length) := (i.2.1.get j).1
  let total j := ∑ u, lotDemand i j u
  let x j t : ℝ := if a j = 0 then ↑(w j t * total j) else (w j t : ℝ) / a j
  refine ⟨x, fun j t => decide (w j t ≠ 0), ?_, ?_, ?_, ?_⟩
  · intro j t
    unfold x
    split <;> positivity
  · intro j t hx
    apply decide_eq_true
    intro he
    simp [x, he] at hx
  · intro j t
    let A := univ.filter (· ≤ t)
    let D := ∑ u ∈ A, lotDemand i j u
    let W := ∑ u ∈ A, w j u
    obtain ⟨h₁, h₂⟩ := h.1 j t
    change ∑ u ∈ A, (lotDemand i j u : ℝ) ≤ ∑ u ∈ A, x j u
    by_cases ha : a j = 0
    · have hD : D ≤ W * total j := by
        rcases h₂ with hD | hw
        · exact hD.le.trans (Nat.zero_le _)
        · exact (sum_le_sum_of_subset (subset_univ A)).trans (Nat.le_mul_of_pos_left _ hw)
      simp only [x, ha, ite_true, ← Nat.cast_sum, ← sum_mul]
      exact Nat.cast_le.mpr hD
    · simp only [x, ha, ite_false, ← sum_div, ← Nat.cast_sum]
      apply (le_div_iff₀ (by positivity : (0 : ℝ) < a j)).mpr
      rw [mul_comm, ← Nat.cast_mul]
      exact Nat.cast_le.mpr h₁
  · intro t
    refine le_trans ?_ (Nat.cast_le (α := ℝ) |>.mpr (h.2 t))
    rw [Nat.cast_sum]
    apply sum_le_sum
    intro j _
    change (a j : ℝ) * x j t + _ ≤ ↑(lotCharge (a j) _ _)
    by_cases ha : a j = 0
    · simp [x, lotCharge, ha, apply_ite Nat.cast, ite_not]
    · have hp : (a j : ℝ) ≠ 0 := by exact_mod_cast ha
      simp [x, lotCharge, ha, mul_div_cancel₀ _ hp, apply_ite Nat.cast, ite_not]

private theorem lotValid.complete {i : Lot} (h : CapacitatedLotSizingSetupTimesFeasible i) :
    ∃ w : LotPlan i, lotValid i w ∧ ∀ j t, w j t ≤ lotCap i t + 1 := by
  obtain ⟨x, y, hx, hy, hd, hc⟩ := h
  let a (j : Fin i.2.1.length) := (i.2.1.get j).1
  let s j t := if y j t then (i.2.1.get j).2.1 else 0
  let c t := lotCap i t - ∑ j, s j t
  let z j t : ℝ := a j * x j t
  have hz (j t) : 0 ≤ z j t := mul_nonneg (Nat.cast_nonneg _) (hx j t)
  have htime (t) : ∑ j, z j t + (↑(∑ j, s j t : ℕ) : ℝ) ≤ lotCap i t := by
    simpa only [z, a, s, lotCap, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero, sum_add_distrib]
      using hc t
  have hs (t) : ∑ j, s j t ≤ lotCap i t := Nat.cast_le (α := ℝ) |>.mp
    ((le_add_of_nonneg_left (sum_nonneg fun j _ => hz j t)).trans (htime t))
  have hcap (t) : ∑ j, z j t ≤ (c t : ℝ) := by
    rw [show c t = _ from rfl, Nat.cast_sub (hs t), le_sub_iff_add_le]
    exact htime t
  have hwork (j t) : ((∑ u ∈ univ.filter (· ≤ t), a j * lotDemand i j u : ℕ) : ℝ) ≤
      ∑ u ∈ univ.filter (· ≤ t), z j u := by
    simp only [z, ← mul_sum, Nat.cast_mul, Nat.cast_sum]
    exact mul_le_mul_of_nonneg_left (hd j t) (Nat.cast_nonneg _)
  obtain ⟨b, hb, hD, hC⟩ := lotRoundWork (fun j t => a j * lotDemand i j t) c z hz hwork hcap
  let w j t := if a j = 0 then (if y j t then 1 else 0) else b j t
  have hsetup (j t) (hw : w j t ≠ 0) : y j t = true := by
    by_contra hn
    have hzero : x j t = 0 := le_antisymm (not_lt.mp (mt (hy j t) hn)) (hx j t)
    have hb0 : b j t = 0 := Nat.eq_zero_of_not_pos fun hp => by
      have := hb j t hp
      simp [z, hzero] at this
    simp [w, hn, hb0] at hw
  refine ⟨w, ⟨?_, ?_⟩, ?_⟩
  · intro j t
    dsimp only
    by_cases ha : a j = 0
    · refine ⟨by change a j * _ ≤ _; simp [ha], or_iff_not_imp_right.mpr ?_⟩
      intro hn
      have hx0 : ∑ u ∈ univ.filter (· ≤ t), x j u = 0 := by
        refine sum_eq_zero fun u hu => le_antisymm (not_lt.mp fun hp => hn ?_) (hx j u)
        exact lt_of_lt_of_le (by simp [w, ha, hy j u hp] : 0 < w j u)
          (single_le_sum (fun _ _ => Nat.zero_le _) hu)
      have hle : ((∑ u ∈ univ.filter (· ≤ t), lotDemand i j u : ℕ) : ℝ) ≤ 0 := by
        rw [Nat.cast_sum]
        exact (hd j t).trans_eq hx0
      exact Nat.eq_zero_of_le_zero (by exact_mod_cast hle)
    · have hle := hD j t
      rw [← mul_sum] at hle
      simp only [w, ha, ite_false]
      exact ⟨hle, or_iff_not_imp_left.mpr fun hd' =>
        lt_of_lt_of_le (Nat.mul_pos (Nat.pos_of_ne_zero ha) (Nat.pos_of_ne_zero hd')) hle⟩
  · intro t
    refine le_trans (b := ∑ j, (b j t + s j t)) (sum_le_sum fun j _ => ?_) ?_
    · apply Nat.add_le_add
      · change (if a j = 0 then 0 else w j t) ≤ b j t
        by_cases ha : a j = 0 <;> simp [w, ha]
      · by_cases hw : w j t = 0
        · simp [hw]
        · simp [s, hw, hsetup j t hw]
    · rw [sum_add_distrib]
      exact (Nat.add_le_add_right (hC t) _).trans (Nat.sub_add_cancel (hs t)).le
  · intro j t
    have hb' : b j t ≤ lotCap i t := (single_le_sum (f := fun k => b k t)
      (fun _ _ => Nat.zero_le _) (mem_univ j)).trans ((hC t).trans (Nat.sub_le _ _))
    unfold w
    split_ifs <;> omega

/-! ### Checking a decoded workload table -/

private def lotPrefix (periods row : List ℕ) (t : ℕ) : ℕ :=
  (periods.map fun u => if u ≤ t then row.getD u 0 else 0).sum

-- Use the actual list lengths for the loops, never the binary period count.
private def lotCheck (q : Lot × List (List ℕ)) : Bool :=
  let i := q.1
  let items := List.range i.2.1.length
  let periods := List.range i.2.2.length
  let item j := i.2.1.getD j (0, 0, [])
  let row j := q.2.getD j []
  (decide (i.2.2.length = i.1) && i.2.1.all fun it => decide (it.2.2.length = i.1)) &&
    (items.all fun j => periods.all fun t =>
      let D := lotPrefix periods (item j).2.2 t
      let W := lotPrefix periods (row j) t
      decide ((item j).1 * D ≤ W) && (decide (D = 0) || decide (0 < W))) &&
    periods.all fun t =>
      let used := (items.map fun j =>
        lotCharge (item j).1 (item j).2.1 ((row j).getD t 0)).sum
      decide (used ≤ i.2.2.getD t 0)

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum

private theorem lotCheckPoly : PolyRaw lotCheck := by
  unfold lotCheck
  dsimp only [lotPrefix, lotCharge]
  fun_prop

-- Missing entries count as zero, and only entries in the instance's rectangle matter.
private def lotPlan (i : Lot) (rows : List (List ℕ)) : LotPlan i := fun j t =>
  (rows.getD j.val []).getD t.val 0

private theorem lotCheck_eq (i : Lot) (rows : List (List ℕ)) :
    lotCheck (i, rows) = true ↔ WellFormed i ∧ lotValid i (lotPlan i rows) := by
  by_cases h : i.2.2.length = i.1
  · have item (j : Fin i.2.1.length) : i.2.1.getD j.val (0, 0, []) = i.2.1.get j :=
      List.getD_eq_getElem _ _ j.isLt
    simp only [lotCheck, lotPrefix, h, ← List.map_coe_finRange_eq_range, List.all_map,
      List.map_map, Function.comp_def, List.all_eq_true, List.mem_finRange, true_implies,
      Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, item, WellFormed, lotValid,
      lotDemand, lotCap, lotPlan, sum_filter, Fin.le_def, Fin.sum_univ_def, and_assoc]
  · simp [lotCheck, WellFormed, h]

/-! ### Size and membership -/

private def lotWitness {i : Lot} (w : LotPlan i) := List.ofFn fun j => List.ofFn (w j)

private theorem lotWitness_eq {i : Lot} (w : LotPlan i) : lotPlan i (lotWitness w) = w := by
  funext j t
  simp [lotPlan, lotWitness, List.getD]

private theorem lotWitness_bound {i : Lot} (hw : WellFormed i) {w : LotPlan i}
    (hb : ∀ j t, w j t ≤ lotCap i t + 1) :
    let n := (bitEncode i).length
    (bitEncode (lotWitness w)).length ≤ n * (2 * (n * (2 * (n + 2) + 1)) + 1) := by
  intro n
  have hi := PolyRaw.length_encode_snd_le i
  have hp := (PolyRaw.length_encode_snd_le i.2).trans hi
  have hj : i.2.1.length ≤ n :=
    (PolyRaw.length_le_encode_list _).trans ((PolyRaw.length_encode_fst_le i.2).trans hi)
  have ht : i.1 ≤ n := hw.1 ▸ (PolyRaw.length_le_encode_list _).trans hp
  refine (PolyRaw.length_encode_list_le (lotWitness w) (n * (2 * (n + 2) + 1)) ?_).trans
    (Nat.mul_le_mul_right _ (by simpa [lotWitness] using hj))
  intro row hr
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr
  refine (PolyRaw.length_encode_list_le _ (n + 2) ?_).trans
    (Nat.mul_le_mul_right _ (by simpa using ht))
  intro a ha
  obtain ⟨t, rfl⟩ := List.mem_ofFn.mp ha
  have hc : (bitEncode (lotCap i t)).length ≤ n :=
    (PolyRaw.length_encode_getD_le i.2.2 t.val 0).trans hp
  exact (PolyRaw.length_encode_nat_mono (hb j t)).trans
    ((PolyRaw.length_encode_add_le _ _).trans (Nat.add_le_add_right hc 2))

/-- **MULTI-ITEM CAPACITATED LOT SIZING WITH SETUP TIMES: FEASIBILITY belongs to NP.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem capacitatedLotSizingSetupTimes_mem_NP :
    capacitatedLotSizingSetupTimesDec ∈ Cslib.Complexity.NP := by
  classical
  have cn := polyCanonical_nat
  have cl := polyCanonical_list cn
  have dn := polyDecodable_nat
  have dl := polyDecodable_list dn
  have hc : PolyCanonical Lot := polyCanonical_prod cn (polyCanonical_prod
    (polyCanonical_list (polyCanonical_prod cn (polyCanonical_prod cn cl))) cl)
  have hd : PolyDecodable Lot := polyDecodable_prod dn (polyDecodable_prod
    (polyDecodable_list (polyDecodable_prod dn (polyDecodable_prod dn dl))) dl)
  let X := Polynomial.X (R := ℕ)
  refine mem_NP_of_polyRaw hc hd (polyCanonical_list cl) (polyDecodable_list dl)
    (P := fun i => WellFormed i ∧ CapacitatedLotSizingSetupTimesFeasible i) ?_ lotCheckPoly ?_
    (X * (2 * (X * (2 * (X + 2) + 1)) + 1)) ?_
  · intro x
    cases hx : bitDecode (α := Lot) x <;> simp [capacitatedLotSizingSetupTimesDec, hx]
  · intro i rows h
    obtain ⟨hw, hv⟩ := (lotCheck_eq i rows).mp h
    exact ⟨hw, hv.sound⟩
  · rintro i ⟨hw, hf⟩
    obtain ⟨w, hv, hb⟩ := lotValid.complete hf
    refine ⟨lotWitness w, (lotCheck_eq _ _).mpr ⟨hw, by rwa [lotWitness_eq]⟩, ?_⟩
    simpa [X] using lotWitness_bound hw hb

end MetaMathlibExt.Complexity.NPComplete.CapacitatedLotSizingSetupTimes
