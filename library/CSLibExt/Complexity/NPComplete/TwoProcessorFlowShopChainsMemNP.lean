/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TwoProcessorFlowShopChainsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.FlowShopScheduling.Membership
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Data.List.OfFn

/-!
# Two-processor flow shops with chain precedence constraints belong to NP

The first frame of the witness is a schedule for the ordinary flow shop, checked by
`FlowShopScheduling.Verification.check`. The remaining bits supply a rank for each job. Ranks
strictly increase along arcs even when all durations are zero: start times alone cannot certify
acyclicity. Even missing rank frames give a well-defined rank (zero), so soundness needs no
shape check on that part of the witness. For completeness we use the number of strict predecessors
as the rank. With `N` input bits the schedule and ranks together take at most `18N² + 11N + 1` bits.

For each arc we compare the predecessor's completion time with the successor's first start,
and compare the arc with every other arc to rule out branching. All lookups use binary indices
into the original frames; no loop runs up to the numerical value of the deadline.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorFlowShopChains

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open FlowShopScheduling.Verification
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

/-! ### The verifier on raw payloads -/

-- A one-task instance with deadline `c` tests `a + b ≤ c` when `c` is positive.
-- If both summands vanish the inequality holds even for a zero deadline.
private theorem polyFinish {a b c : List Bool → List Bool} (ha : IsPolyTime a)
    (hb : IsPolyTime b) (hc : IsPolyTime c) :
    IsPolyTime fun s => decide (decodeNat (a s) + decodeNat (b s) ≤ decodeNat (c s)) := by
  have nil := polyConst []
  have h := combine Bool.or (combine Bool.and (ha.comp polyIsEmpty) (hb.comp polyIsEmpty))
    ((polyPair (polyPack (polyConst [true]) (polyPack (polyPack (polyPack hb nil) nil) hc))
      (polyPack (polyPack ha nil) nil)).comp isPolyTime_check)
  convert h using 2 with s
  have single {α : Type} [BitstringEncoding α] {z : List Bool} {v : α}
      (hz : bitDecode z = some v) : bitDecode (delimit z ++ []) = some [v] := by
    change (undelimitBlocks ([z].map delimit).flatten).bind (List.mapM bitDecode) = _
    rw [undelimitBlocks_flatten_delimit]
    simp [hz]
  have rows (z : List Bool) : dec2 (delimit (delimit z ++ []) ++ []) = some [[decodeNat z]] :=
    single (single (show bitDecode z = some (decodeNat z) from rfl))
  have pair {α β : Type} [BitstringEncoding α] [BitstringEncoding β] {x y : List Bool}
      {u : α} {v : β} (hu : bitDecode x = some u) (hv : bitDecode y = some v) :
      bitDecode (delimit x ++ y) = some (u, v) := by
    change (match undelimit (delimit x ++ y) with
      | none => none
      | some (l, r) => match bitDecode (α := α) l, bitDecode (α := β) r with
        | some a, some b => some (a, b)
        | _, _ => none) = _
    simp only [undelimit_delimit, hu, hv]
  have input := pair (show bitDecode [true] = some (1 : ℕ) from rfl)
    (pair (rows (b s)) (show bitDecode (c s) = some (decodeNat (c s)) from rfl))
  apply Bool.eq_iff_iff.mpr
  simp only [Function.comp_apply, Bool.or_eq_true, Bool.and_eq_true, List.isEmpty_iff,
    ← decodeNat_eq_zero_iff, check_iff, input, rows, Option.some.injEq, Prod.mk.injEq,
    decide_eq_true_eq]
  simp [outerD, innerD, localD]
  omega

private def compatible (a b : List Bool) : Bool :=
  let sameTail := decide (decodeNat (firstFrame a) = decodeNat (firstFrame b))
  let sameHead := decide (decodeNat (afterFrame a) = decodeNat (afterFrame b))
  (!sameTail || sameHead) && (!sameHead || sameTail)

-- The context packs the rows of durations, then the witness (schedule and ranks).
private def arcTest (ctx a : List Bool) : Bool :=
  let jobs := firstFrame ctx
  let sched := firstFrame (afterFrame ctx)
  let ranks := afterFrame (afterFrame ctx)
  let j := firstFrame a
  let k := afterFrame a
  frameLt j jobs && frameLt k jobs &&
    decide (decodeNat (frameAt j ranks) < decodeNat (frameAt k ranks)) &&
    decide (decodeNat (frameAt [true] (frameAt j sched)) +
      decodeNat (frameAt [true] (frameAt j jobs)) ≤ decodeNat (frameAt [] (frameAt k sched)))

private def verify (q : List Bool × List Bool) : Bool :=
  let x := q.1
  let w := q.2
  let parent := firstFrame x
  let arcs := afterFrame x
  let jobs := firstFrame (afterFrame parent)
  (bitDecode (α := TwoProcessorFlowShopChainsInstance) x).isSome &&
    decide (decodeNat (firstFrame parent) = decodeNat (encodeNat 2)) &&
    check parent (firstFrame w) &&
    allF (fun es a => allF compatible a es) arcs arcs &&
    allF arcTest (delimit jobs ++ w) arcs

private theorem polyVerify : IsPolyTime verify := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hJ := hF.comp hF
  have hS := (hF.comp hA).comp hF
  have hR := (hF.comp hA).comp hA
  have hj := hA.comp hF
  have hk := hA.comp hA
  have harc : IsPolyTime fun s => arcTest (firstFrame s) (afterFrame s) :=
    combine Bool.and (combine Bool.and (combine Bool.and (polyFrameLt hj hJ) (polyFrameLt hk hJ))
      (polyNatLt (polyFrameAt hj hR) (polyFrameAt hk hR)))
      (polyFinish (polyFrameAt (polyConst [true]) (polyFrameAt hj hS))
        (polyFrameAt (polyConst [true]) (polyFrameAt hj hJ))
        (polyFrameAt (polyConst []) (polyFrameAt hk hS)))
  have ht := polyNatEq (hF.comp hF) hj
  have hh := polyNatEq (hF.comp hA) hk
  have hpair : IsPolyTime fun s => compatible (firstFrame s) (afterFrame s) :=
    combine Bool.and (combine Bool.or (polyNotB ht) hh) (combine Bool.or (polyNotB hh) ht)
  have hrow : IsPolyTime fun s => allF compatible (afterFrame s) (firstFrame s) :=
    polyAllF hpair hA hF
  have hn := polyDecodable_nat
  have hi : PolyDecodable TwoProcessorFlowShopChainsInstance :=
    polyDecodable_prod (polyDecodable_prod hn
      (polyDecodable_prod (polyDecodable_list (polyDecodable_list hn)) hn))
      (polyDecodable_list (polyDecodable_prod hn hn))
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx := hF.comp hu
  have hw := hA.comp hu
  have hp := hx.comp hF
  have he := hx.comp hA
  have h := combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (hi _ hx)
    (polyNatEq (hp.comp hF) (polyConst (encodeNat 2))))
    ((polyPair hp (hw.comp hF)).comp isPolyTime_check))
    (polyAllF (P := fun es a => allF compatible a es) hrow he he))
    (polyAllF harc (polyPack ((hp.comp hA).comp hF) hw) he)
  refine polyFromRaw h ?_
  rintro ⟨x, w⟩
  have henc : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [verify, henc, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode]

/-! ### Reading the arc checks -/

private theorem allFrames {α : Type} [BitstringEncoding α] {xs c : List Bool} {as : List α}
    (hx : bitDecode xs = some as) {P : List Bool → List Bool → Bool} (Q : α → Prop)
    (h : ∀ b a, bitDecode b = some a → (P c b = true ↔ Q a)) :
    allF P c xs = true ↔ ∀ a ∈ as, Q a := by
  classical
  rw [allF_decode (Q := fun a => decide (Q a)) hx (fun b a ha =>
    Bool.eq_iff_iff.mpr (by simp only [h b a ha, decide_eq_true_eq]))]
  simp only [List.all_eq_true, decide_eq_true_eq]

private theorem ends {x : List Bool} {a : ℕ × ℕ} (h : bitDecode x = some a) :
    decodeNat (firstFrame x) = a.1 ∧ decodeNat (afterFrame x) = a.2 := by
  obtain ⟨hf, hs⟩ := decode_pair_fields h
  exact ⟨Option.some.inj hf, Option.some.inj hs⟩

private theorem compatible_iff {x : List Bool} {es : List (ℕ × ℕ)} (h : bitDecode x = some es) :
    allF (fun ys a => allF compatible a ys) x x = true ↔
      ∀ a ∈ es, ∀ b ∈ es, (a.1 = b.1 → a = b) ∧ (a.2 = b.2 → a = b) := by
  apply allFrames h
  intro u a ha
  apply allFrames h
  intro v b hb
  obtain ⟨ha₁, ha₂⟩ := ends ha
  obtain ⟨hb₁, hb₂⟩ := ends hb
  simp only [compatible, ha₁, ha₂, hb₁, hb₂, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, Prod.ext_iff]
  tauto

private def rankAt (r : List Bool) (j : ℕ) := decodeNat (frameAt (encodeNat j) r)

private theorem readRank (r j : List Bool) :
    decodeNat (frameAt j r) = rankAt r (decodeNat j) := by
  simp only [rankAt, frameAt, decode_encodeNat]

private def cell (rows : List (List ℕ)) (j p : ℕ) := (rows.getD j []).getD p 0

private theorem readCell {rows : List (List ℕ)} {x j p : List Bool} (hx : bitDecode x = some rows)
    {i k : ℕ} (hj : decodeNat j = i) (hp : decodeNat p = k) (hi : i < rows.length)
    (hk : k < (rows.getD i []).length) : decodeNat (frameAt p (frameAt j x)) = cell rows i k := by
  subst i k
  rw [List.getD_eq_getElem _ _ hi] at hk
  unfold cell
  rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hk]
  exact Option.some.inj (frameAt_decode (frameAt_decode hx hi) hk)

private def Respected (jobs sched : List (List ℕ)) (r : List Bool) (a : ℕ × ℕ) : Prop :=
  a.1 < jobs.length ∧ a.2 < jobs.length ∧ rankAt r a.1 < rankAt r a.2 ∧
    cell sched a.1 1 + cell jobs a.1 1 ≤ cell sched a.2 0

private theorem arcs_iff {jobs sched : List (List ℕ)} {es : List (ℕ × ℕ)} {D : ℕ}
    {x w e : List Bool} (hx : bitDecode x = some jobs) (hw : dec2 (firstFrame w) = some sched)
    (he : bitDecode e = some es) (ho : outerD 2 D jobs sched = true) :
    allF arcTest (delimit x ++ w) e = true ↔ ∀ a ∈ es, Respected jobs sched (afterFrame w) a := by
  obtain ⟨hl, hlocal, -⟩ := (outerD_iff ..).mp ho
  have rows := fun j hj => (localD_iff ..).mp (hlocal j hj)
  apply allFrames he
  intro b a h
  obtain ⟨hj, hk⟩ := ends h
  simp only [arcTest, firstFrame_delimit, afterFrame_delimit, frameLt_decode hx,
    readRank (afterFrame w), hj, hk, Bool.and_eq_true, decide_eq_true_eq, Respected, and_assoc]
  by_cases hj' : a.1 < jobs.length
  · by_cases hk' : a.2 < jobs.length
    · rw [readCell hw hj (show decodeNat [true] = 1 from rfl) (hl.symm ▸ hj')
            (by rw [(rows _ hj').2.1]; decide),
          readCell hx hj (show decodeNat [true] = 1 from rfl) hj' (by rw [(rows _ hj').1]; decide),
          readCell hw hk (show decodeNat [] = 0 from rfl) (hl.symm ▸ hk')
            (by rw [(rows _ hk').2.1]; decide)]
    · simp [hk']
  · simp [hj']

private theorem verify_iff {x w : List Bool} {m D : ℕ} {jobs : List (List ℕ)} {es : List (ℕ × ℕ)}
    (hx : bitDecode x = some ((m, jobs, D), es)) :
    verify (x, w) = true ↔ m = 2 ∧ 0 < D ∧
      (∀ a ∈ es, ∀ b ∈ es, (a.1 = b.1 → a = b) ∧ (a.2 = b.2 → a = b)) ∧
      ∃ sched, dec2 (firstFrame w) = some sched ∧ outerD 2 D jobs sched = true ∧
        ∀ a ∈ es, Respected jobs sched (afterFrame w) a := by
  obtain ⟨hp, he⟩ := decode_pair_fields hx
  obtain ⟨hm, hrest⟩ := decode_pair_fields hp
  have hj := (decode_pair_fields hrest).1
  have hm' : decodeNat (firstFrame (firstFrame x)) = m := Option.some.inj hm
  simp only [verify, hx, Option.isSome_some, Bool.true_and, Bool.and_eq_true, hm', decode_encodeNat,
    decide_eq_true_eq, compatible_iff he, check_iff]
  constructor
  · rintro ⟨⟨⟨rfl, m', jobs', D', s, hp', hs, -, hd, ho⟩, hu⟩, ha⟩
    rw [hp] at hp'
    obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hp') |>.imp_right Prod.mk.inj
    exact ⟨rfl, hd, hu, s, hs, ho, (arcs_iff hj hs he ho).mp ha⟩
  · rintro ⟨rfl, hd, hu, s, hs, ho, ha⟩
    exact ⟨⟨⟨rfl, 2, jobs, D, s, hp, hs, Nat.two_pos, hd, ho⟩, hu⟩, (arcs_iff hj hs he ho).mpr ha⟩

/-! ### Acyclicity -/

private theorem ranks_exist (i : TwoProcessorFlowShopChainsInstance)
    (h : ∀ j, ¬ Relation.TransGen (Arc i) j j) :
    ∃ r : Fin i.1.2.1.length → ℕ, (∀ j, r j < i.1.2.1.length) ∧
      ∀ j k, Arc i j k → r j < r k := by
  classical
  let pred (j : Fin i.1.2.1.length) := Finset.univ.filter fun k => Relation.TransGen (Arc i) k j
  have notMem : ∀ j, j ∉ pred j := fun j => by simp [pred, h j]
  refine ⟨fun j => (pred j).card, fun j => ?_, fun j k hjk => ?_⟩
  · simpa using Finset.card_lt_univ_of_notMem (notMem j)
  · apply Finset.card_lt_card
    have sub : pred j ⊆ pred k := fun a ha =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2.tail hjk⟩
    exact (Finset.ssubset_iff_of_subset sub).mpr
      ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, .single hjk⟩, notMem j⟩

private theorem rank_ofFn {n : ℕ} (r : Fin n → ℕ) (j : Fin n) :
    rankAt (bitEncode (List.ofFn r)) j = r j := by
  have hj : decodeNat (encodeNat j) < (List.ofFn r).length := by simp [decode_encodeNat]
  have h := frameAt_decode (bitDecode_bitEncode (List.ofFn r)) hj
  unfold rankAt
  exact (Option.some.inj h).trans (by simp [decode_encodeNat])

/-! ### Recovering a schedule -/

private theorem sound {x w : List Bool} {i : TwoProcessorFlowShopChainsInstance}
    (hx : bitDecode x = some i) (hv : verify (x, w) = true) :
    WellFormed i ∧ TwoProcessorFlowShopChainsFeasible i := by
  obtain ⟨⟨m, jobs, D⟩, es⟩ := i
  obtain ⟨rfl, hd, hu, s, -, ho, ha⟩ := (verify_iff hx).mp hv
  obtain ⟨-, hl, hp⟩ := (outerD_iff ..).mp ho
  have row := fun j hj => (localD_iff ..).mp (hl j hj)
  let i : TwoProcessorFlowShopChainsInstance := ((2, jobs, D), es)
  have inc {j k : Fin jobs.length} (h : Relation.TransGen (Arc i) j k) :
      rankAt (afterFrame w) j < rankAt (afterFrame w) k := by
    induction h with
    | single h => exact (ha _ h).2.2.1
    | tail _ h ih => exact ih.trans (ha _ h).2.2.1
  refine ⟨⟨⟨Nat.two_pos, ?_, hd⟩, rfl, fun a h => ⟨(ha a h).1, (ha a h).2.1⟩,
    fun a h b g => (hu a h b g).1, fun a h b g => (hu a h b g).2,
    fun j h => (lt_irrefl _ (inc h))⟩, fun p j => cell s j p, ?_, ?_, ?_, ?_⟩
  · intro job hj
    obtain ⟨j, hj', rfl⟩ := List.getElem_of_mem hj
    simpa only [List.getD_eq_getElem _ _ hj'] using (row j hj').1
  · exact fun p j => (row _ j.isLt).2.2.1 p p.isLt
  · intro p j k hjk
    have sep (a b : Fin jobs.length) (hab : a < b) :=
      ((pairD_iff ..).mp (hp a b hab b.isLt)).2.2.2 p (by rw [(row a a.isLt).1]; exact p.isLt)
    rcases lt_or_gt_of_ne hjk with h | h
    · exact sep j k h
    · exact (sep k j h).symm
  · exact fun p h j => (row _ j.isLt).2.2.2.1 p h
  · intro j k h p q hlast hfirst
    change p.val + 1 = 2 at hlast
    change cell s j p + cell jobs j p ≤ cell s k q
    rw [show p.val = 1 by omega, hfirst]
    exact (ha _ h).2.2.2

/-! ### Constructing a short witness -/

private def times {n : ℕ} (σ : Fin 2 → Fin n → ℕ) : List (List ℕ) :=
  List.ofFn fun j => [σ 0 j, σ 1 j]

private theorem times_cell {n : ℕ} (σ : Fin 2 → Fin n → ℕ) (j : Fin n) (p : Fin 2) :
    cell (times σ) j p = σ p j := by
  fin_cases p <;> simp [cell, times, j.isLt]

private theorem schedule_ok {jobs : List (List ℕ)} {D : ℕ} (σ : Fin 2 → Fin jobs.length → ℕ)
    (hl : ∀ row ∈ jobs, row.length = 2)
    (hd : ∀ p j, σ p j + cell jobs j p ≤ D)
    (hs : ∀ p j k, j ≠ k → σ p j + cell jobs j p ≤ σ p k ∨ σ p k + cell jobs k p ≤ σ p j)
    (hp : ∀ j, σ 0 j + cell jobs j 0 ≤ σ 1 j) : outerD 2 D jobs (times σ) = true := by
  have hj (j : Fin jobs.length) : (jobs.getD j []).length = 2 := by
    rw [List.getD_eq_getElem _ _ j.isLt]
    exact hl _ (List.getElem_mem _)
  have ht (j : Fin jobs.length) : ((times σ).getD j []).length = 2 := by simp [times, j.isLt]
  rw [outerD_iff]
  refine ⟨List.length_ofFn, ?_, ?_⟩
  · intro j h
    let a : Fin jobs.length := ⟨j, h⟩
    rw [localD_iff]
    refine ⟨hj a, ht a, fun p h' => ?_, fun p h' => ?_, by simp⟩
    · have := hd ⟨p, h'⟩ a
      rw [← times_cell σ a ⟨p, h'⟩] at this
      exact this
    · have := hp a
      rw [← times_cell σ a 0, ← times_cell σ a 1] at this
      rw [show p = 0 by omega]
      exact this
  · intro j k hjk hk
    let a : Fin jobs.length := ⟨j, hjk.trans hk⟩
    let b : Fin jobs.length := ⟨k, hk⟩
    rw [pairD_iff, hj a]
    refine ⟨ht a, hj b, ht b, fun p h => ?_⟩
    have := hs ⟨p, h⟩ a b (ne_of_lt (show a < b from hjk))
    rw [← times_cell σ a ⟨p, h⟩, ← times_cell σ b ⟨p, h⟩] at this
    exact this

private theorem times_length {n N : ℕ} (σ : Fin 2 → Fin n → ℕ) (hn : n ≤ N)
    (h : ∀ p j, (σ p j).size ≤ N) : (bitEncode (times σ)).length ≤ N * (8 * N + 5) := by
  let sizes := (((times σ).map bitEncode).map delimit).map List.length
  have hsize : ∀ s ∈ sizes, s ≤ 8 * N + 5 := by
    intro s hs
    simp only [sizes, times, List.mem_map, List.mem_ofFn] at hs
    obtain ⟨_, ⟨_, ⟨_, ⟨j, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hs
    have hrow := list_nat_encode_length_le [σ 0 j, σ 1 j] N (by simp [h])
    rw [length_delimit]
    simp only [List.length_cons, List.length_nil] at hrow
    omega
  change (((times σ).map bitEncode).map delimit).flatten.length ≤ _
  rw [List.length_flatten]
  have hsum := List.sum_le_length_nsmul sizes _ hsize
  rw [smul_eq_mul, show sizes.length = n by simp [sizes, times]] at hsum
  exact hsum.trans (Nat.mul_le_mul_right _ hn)

private theorem input_bounds {x : List Bool} {i : TwoProcessorFlowShopChainsInstance}
    (hx : bitDecode x = some i) : i.1.2.1.length ≤ x.length ∧ i.1.2.2.size ≤ x.length := by
  obtain ⟨p, e, rfl, hp, -⟩ := decoded_pair_parts hx
  refine ⟨(decoded_middle_list_length_le hp).trans ?_, ?_⟩
  · rw [List.length_append, length_delimit]
    omega
  obtain ⟨m, rest, rfl, -, hr⟩ := decoded_pair_parts hp
  obtain ⟨jobs, d, rfl, -, hd⟩ := decoded_pair_parts hr
  have hd' : decodeNat d = i.1.2.2 := Option.some.inj hd
  have hb := Cslib.Complexity.FramedCNF.length_normalizeNat_le d
  rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode, BinaryNatEncoding.length_encodeNat,
    hd'] at hb
  simp only [List.length_append, length_delimit]
  omega

private theorem complete {x : List Bool} {i : TwoProcessorFlowShopChainsInstance}
    (hx : bitDecode x = some i) (hw : WellFormed i) (hf : TwoProcessorFlowShopChainsFeasible i) :
    ∃ w : List Bool, w.length ≤ 18 * x.length ^ 2 + 11 * x.length + 1 ∧ verify (x, w) = true := by
  obtain ⟨⟨m, jobs, D⟩, es⟩ := i
  have hm : m = 2 := hw.2.1
  subst m
  obtain ⟨hn, hD⟩ := input_bounds hx
  obtain ⟨r, hr, inc⟩ := ranks_exist _ hw.2.2.2.2.2
  obtain ⟨⟨-, hl, hd⟩, -, hb, ht, hh, -⟩ := hw
  obtain ⟨σ, hfinish, hsep, horder, harc⟩ := hf
  refine ⟨delimit (bitEncode (times σ)) ++ bitEncode (List.ofFn r), ?_, ?_⟩
  · have hs := times_length σ hn fun p j =>
      (Nat.size_le_size ((Nat.le_add_right _ _).trans (hfinish p j))).trans hD
    have hrank := bounded_nat_list_encode_length_le (List.ofFn r) x.length
      (by rw [List.length_ofFn]; exact hn) (by
        intro a ha
        obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
        exact (hr j).trans_le hn)
    rw [List.length_append, length_delimit]
    nlinarith
  · rw [verify_iff hx, firstFrame_delimit, afterFrame_delimit]
    refine ⟨rfl, hd, fun a ha b hb => ⟨ht a ha b hb, hh a ha b hb⟩, times σ,
      bitDecode_bitEncode _, schedule_ok σ hl hfinish hsep (horder (0 : Fin 2) Nat.one_lt_two), ?_⟩
    intro a ha
    obtain ⟨hj, hk⟩ := hb a ha
    let j : Fin jobs.length := ⟨a.1, hj⟩
    let k : Fin jobs.length := ⟨a.2, hk⟩
    refine ⟨hj, hk, ?_, ?_⟩
    · change rankAt (bitEncode (List.ofFn r)) j < rankAt (bitEncode (List.ofFn r)) k
      rw [rank_ofFn, rank_ofFn]
      exact inc j k ha
    · change cell (times σ) j (1 : Fin 2) + cell jobs j 1 ≤ cell (times σ) k (0 : Fin 2)
      rw [times_cell, times_cell]
      exact harc j k ha (1 : Fin 2) (0 : Fin 2) rfl rfl

/-- **TWO-PROCESSOR FLOW-SHOP SCHEDULING WITH CHAIN PRECEDENCE CONSTRAINTS belongs to NP.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem twoProcessorFlowShopChains_mem_NP :
    twoProcessorFlowShopChainsDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 18 * Polynomial.X ^ 2 + Polynomial.C 11 * Polynomial.X + 1,
    verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := TwoProcessorFlowShopChainsInstance) x with
  | none => simp [twoProcessorFlowShopChainsDec, verify, hx]
  | some i =>
    simp only [twoProcessorFlowShopChainsDec, hx, decide_eq_true_eq, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
      Polynomial.eval_one]
    exact ⟨fun h => complete hx h.1 h.2, fun ⟨_, _, hv⟩ => sound hx hv⟩

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorFlowShopChains
