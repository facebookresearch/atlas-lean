/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.SimultaneousDivisibilityOfLinearPolynomialsFixedNDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Tabulate
import CSLibExt.Computability.Complexity.Karp.CardinalitySubsetSum
import CSLibExt.Computability.Complexity.Karp.PartitionMembership
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# Simultaneous divisibility with a fixed number of rows

`simultaneousDivisibilityFixedN_mem_NP` uses a certificate of positive variable values and
one quotient per row. Rounding fractions of a minimal solution bounds the certificate size.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.SimultaneousDivisibilityOfLinearPolynomialsFixedN

section Helpers

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

private abbrev Bits := List Bool
private abbrev Row := List ℕ × List ℕ
private abbrev Inst := SimultaneousDivisibilityInstance

variable {m B : ℕ}

private def Good (m B : ℕ) (v : List ℕ) : Prop :=
  v.length = m + 1 ∧ ∀ a ∈ v, 0 < a ∧ a ≤ B

private lemma coeff {v : List ℕ} (h : Good m B v) {j : ℕ} (hj : j ≤ m) :
    0 < v.getD j 0 ∧ v.getD j 0 ≤ B := by
  have hj' : j < v.length := by rw [h.1]; omega
  simpa [List.getD, hj'] using h.2 _ (List.getElem_mem hj')

private def quot (x : Fin m → ℕ) (p : Row) := linearValue p.2 x / linearValue p.1 x

private lemma quot_le (x : Fin m → ℕ) {p : Row} (ha : Good m B p.1)
    (hb : Good m B p.2) : quot x p ≤ B := by
  have h (j : ℕ) (hj : j ≤ m) : p.2.getD j 0 ≤ p.1.getD j 0 * B :=
    (coeff hb hj).2.trans (Nat.le_mul_of_pos_left _ (coeff ha hj).1)
  have hp : 0 < linearValue p.1 x := Nat.add_pos_left (coeff ha (Nat.zero_le _)).1 _
  apply Nat.le_of_mul_le_mul_left _ hp
  refine (Nat.mul_div_le _ _).trans ?_
  unfold linearValue
  rw [Nat.add_mul, Finset.sum_mul]
  refine Nat.add_le_add (h 0 (Nat.zero_le _)) (Finset.sum_le_sum fun j _ => ?_)
  rw [Nat.mul_right_comm]
  exact Nat.mul_le_mul_right _ (h _ j.isLt)

private def part (x : Fin m → ℕ) (D k : ℕ) (j : Fin m) := k * x j / D

private lemma approx (x : Fin m → ℕ) {D k : ℕ} (hk : k < D)
    {v : List ℕ} (hv : Good m B v) :
    D * linearValue v (part x D k) ≤ k * linearValue v x + D * B ∧
    k * linearValue v x ≤ D * linearValue v (part x D k) + D * (m * B) := by
  unfold linearValue
  simp only [Nat.mul_add, Finset.mul_sum]
  constructor
  · rw [Nat.add_right_comm]
    refine Nat.add_le_add ((Nat.mul_le_mul_left D (coeff hv (Nat.zero_le _)).2).trans
      (Nat.le_add_left _ _)) (Finset.sum_le_sum fun j _ => ?_)
    rw [Nat.mul_left_comm, Nat.mul_left_comm k]
    exact Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)
  · rw [Nat.add_assoc, Nat.mul_left_comm D m B,
      ← show (∑ _ : Fin m, D * B) = m * (D * B) by simp, ← Finset.sum_add_distrib]
    refine Nat.add_le_add (Nat.mul_le_mul_right _ hk.le) (Finset.sum_le_sum fun j _ => ?_)
    let a := v.getD (j.val + 1) 0
    have ht : k * x j ≤ D * part x D k j + D := by
      unfold part
      have := Nat.mod_add_div (k * x j) D
      have := Nat.mod_lt (k * x j) (by omega : 0 < D)
      omega
    rw [Nat.mul_left_comm, Nat.mul_left_comm D]
    refine (Nat.mul_le_mul_left a ht).trans ?_
    rw [Nat.mul_add, Nat.mul_comm a D]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (coeff hv j.isLt).2) _

private def residue (x y : Fin m → ℕ) (p : Row) :=
  (linearValue p.1 y * quot x p - linearValue p.2 y,
   linearValue p.2 y - linearValue p.1 y * quot x p)

private lemma residue_bound (x : Fin m → ℕ) {D k : ℕ} (hk : k < D)
    {p : Row} (ha : Good m B p.1) (hb : Good m B p.2)
    (he : linearValue p.1 x * quot x p = linearValue p.2 x) :
    let r := residue x (part x D k) p
    r.1 ≤ (B + m * B) * (B + 1) ∧ r.2 ≤ (B + m * B) * (B + 1) := by
  have hq := quot_le x ha hb
  obtain ⟨a, b⟩ := approx x hk ha
  obtain ⟨c, d⟩ := approx x hk hb
  have u := Nat.mul_le_mul_right (quot x p) a
  have v := Nat.mul_le_mul_right (quot x p) b
  simp only [Nat.add_mul, Nat.mul_assoc, he] at u v
  have l := Nat.mul_le_mul_left D (Nat.mul_le_mul_left B hq)
  have t := Nat.mul_le_mul_left D (Nat.mul_le_mul_left (m * B) hq)
  have hd : 0 < D := by omega
  simp only [residue, Nat.sub_le_iff_le_add]
  constructor <;> apply Nat.le_of_mul_le_mul_left _ hd <;>
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.mul_assoc] at * <;> omega

private lemma shift (v : List ℕ) (x a b y : Fin m → ℕ)
    (h : ∀ j, y j + b j = x j + a j) :
    linearValue v y + linearValue v b = linearValue v x + linearValue v a := by
  unfold linearValue
  rw [add_add_add_comm, add_add_add_comm (v.getD 0 0) (∑ j : Fin m, _ * x j),
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact congrArg _ (Finset.sum_congr rfl fun j _ => by rw [← Nat.mul_add, h, Nat.mul_add])

private lemma preserve (x a b y : Fin m → ℕ) (p : Row)
    (h : ∀ j, y j + b j = x j + a j)
    (he : linearValue p.1 x * quot x p = linearValue p.2 x)
    (hr : residue x a p = residue x b p) :
    linearValue p.1 y ∣ linearValue p.2 y := by
  refine ⟨quot x p, ?_⟩
  have h₁ := congrArg (· * quot x p) (shift p.1 x a b y h)
  rw [Nat.add_mul, Nat.add_mul, he] at h₁
  have h₂ := shift p.2 x a b y h
  simp only [residue, Prod.mk.injEq] at hr
  omega

-- For each coordinate use its value as denominator. That coordinate then records
-- the numerator exactly, so two distinct numerators give a strict improvement.
private lemma small {ps : List Row}
    (hg : ∀ p ∈ ps, Good m B p.1 ∧ Good m B p.2)
    (hf : SimultaneousDivisibilityFeasible (m, ps)) :
    ∃ x : Fin m → ℕ, (∀ j, 0 < x j) ∧ (∀ p ∈ ps, linearValue p.1 x ∣ linearValue p.2 x) ∧
      ∀ j, x j ≤ (((B + m * B) * (B + 1) + 1) ^ 2) ^ ps.length := by
  classical
  let ok (x : Fin m → ℕ) := (∀ j, 0 < x j) ∧ ∀ p ∈ ps, linearValue p.1 x ∣ linearValue p.2 x
  have hex : ∃ s, ∃ x, ok x ∧ (∑ j, x j) = s := by
    obtain ⟨x, hx⟩ := hf
    exact ⟨_, x, hx, rfl⟩
  obtain ⟨x, ⟨hx, hd⟩, hs⟩ := Nat.find_spec hex
  refine ⟨x, hx, hd, fun j => ?_⟩
  let D := x j
  let R := (B + m * B) * (B + 1) + 1
  have he (p) (hp : p ∈ ps) : linearValue p.1 x * quot x p = linearValue p.2 x :=
    Nat.mul_div_cancel' (hd p hp)
  let sig (k : Fin D) (i : Fin ps.length) : Fin R × Fin R :=
    let g := hg _ (ps.get_mem i)
    let h := residue_bound x k.isLt g.1 g.2 (he _ (ps.get_mem i))
    (⟨_, Nat.lt_succ_of_le h.1⟩, ⟨_, Nat.lt_succ_of_le h.2⟩)
  have ne (k l : Fin D) (hlt : k < l) (eq : sig k = sig l) : False := by
    let a := part x D k
    let b := part x D l
    let y := fun i => x i + a i - b i
    have hb (i) : b i < x i := by
      apply (Nat.div_lt_iff_lt_mul (hx j)).mpr
      rw [Nat.mul_comm (x i)]
      exact Nat.mul_lt_mul_of_pos_right l.isLt (hx i)
    have hy : ok y := by
      refine ⟨fun i => by have := hb i; unfold y; omega, fun p hp =>
        preserve x a b y p (fun i => Nat.sub_add_cancel (by have := hb i; omega)) (he p hp) ?_⟩
      obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hp
      exact congrArg (fun z : Fin R × Fin R => (z.1.val, z.2.val)) (congrFun eq i)
    have lt : (∑ i, y i) < ∑ i, x i := by
      apply Finset.sum_lt_sum
      · intro i _
        have hab : a i ≤ b i := Nat.div_le_div_right (Nat.mul_le_mul_right _ hlt.le)
        unfold y
        omega
      · refine ⟨j, Finset.mem_univ _, ?_⟩
        have ha : a j = k.val := Nat.mul_div_cancel _ (hx j)
        have hc : b j = l.val := Nat.mul_div_cancel _ (hx j)
        unfold y
        omega
    exact Nat.find_min hex (lt.trans_eq hs) ⟨y, hy, rfl⟩
  have inj : Function.Injective sig := by
    intro k l eq
    rcases lt_trichotomy k l with h | h | h
    · exact (ne k l h eq).elim
    · exact h
    · exact (ne l k h eq.symm).elim
  simpa [D, R, Fintype.card_fun, pow_two] using Fintype.card_le_of_injective sig inj

/-! ### Evaluating a linear form on framed binary data -/

private def term (u c : Bits) : Bits :=
  let i := encodeNat u.length
  let v := firstFrame c
  let w := afterFrame c
  if frameLt i w then
    delimit (encodeNat (decodeNat (frameAt (encodeNat (u.length + 1)) v) *
      decodeNat (frameAt i w)))
  else []

private lemma polyTerm : IsPolyTime fun s => term (firstFrame s) (afterFrame s) := by
  have hi : IsPolyTime fun s => encodeNat (firstFrame s).length := by
    have h := (polyFirstFrame.comp CardinalitySubsetSum.polyFramedLength).comp polyFirstFrame
    convert h using 2 with s
    simp only [Function.comp_apply]
    simpa using (firstFrame_delimit (encodeNat (firstFrame s).length) []).symm
  have hj : IsPolyTime fun s => encodeNat ((firstFrame s).length + 1) := by
    simpa [decode_encodeNat] using polyEncodeAdd hi (polyConst (encodeNat 1))
  have hw := polyAfterFrame.comp polyAfterFrame
  exact polyIte (polyFrameLt hi hw)
    ((polyEncodeMul (polyFrameAt hj (polyAfterFrame.comp polyFirstFrame))
      (polyFrameAt hi hw)).comp polyDelimit) (polyConst [])

private def value (v w : Bits) : Bits :=
  let ts := (List.range w.length).flatMap fun i =>
    term (List.replicate i false) (delimit v ++ w)
  encodeNat (decodeNat (frameAt (encodeNat 0) v) +
    decodeNat (firstFrame (Partition.reduceToSubsetSum ts)))

private lemma polyValue {v w : Bits → Bits} (hv : IsPolyTime v) (hw : IsPolyTime w) :
    IsPolyTime fun s => value (v s) (w s) :=
  polyEncodeAdd (polyFrameAt (polyConst (encodeNat 0)) hv)
    (((polyTabulate hw (polyPack hv hw) (f := term) polyTerm).comp
      Partition.MembershipMachine.isPolyTime_reduceToSubsetSum).comp polyFirstFrame)

private lemma at_nat {s : Bits} {v : List ℕ} (h : bitDecode s = some v)
    {i : ℕ} (hi : i < v.length) :
    decodeNat (frameAt (encodeNat i) s) = v.getD i 0 := by
  have e := frameAt_decode h (j := encodeNat i) (by simpa [decode_encodeNat] using hi)
  change some (decodeNat _) = some _ at e
  simpa [decode_encodeNat, List.getD, hi] using Option.some.inj e

private def vec (m : ℕ) (xs : List ℕ) (j : Fin m) := xs.getD j.val 0

private lemma value_eq {v w : Bits} {as xs : List ℕ} (hv : bitDecode v = some as)
    (hw : bitDecode w = some xs) (ha : as.length = m + 1) (hx : xs.length = m) :
    value v w = encodeNat (linearValue as (vec m xs)) := by
  let f (i : ℕ) := as.getD (i + 1) 0 * xs.getD i 0
  let g (i : ℕ) := term (List.replicate i false) (delimit v ++ w)
  have hg (i : ℕ) : g i = if i < m then delimit (encodeNat (f i)) else [] := by
    simp only [g, term, List.length_replicate, firstFrame_delimit, afterFrame_delimit,
      frameLt_decode hw, decode_encodeNat, hx, decide_eq_true_eq]
    split
    · rw [at_nat hv (by omega), at_nat hw (by omega)]
    · rfl
  have aux (k : ℕ) (hk : m ≤ k) :
      (List.range k).flatMap g = bitEncode ((List.range m).map f) := by
    induction k, hk using Nat.le_induction with
    | base =>
      change _ = ((((List.range m).map f).map bitEncode).map delimit).flatten
      rw [← List.flatMap_def]
      simp only [List.map_map, List.flatMap_map]
      exact List.flatMap_congr fun i hi => by rw [hg, ite_eq_left (List.mem_range.mp hi)]; rfl
    | succ k hk ih => simp [List.range_succ, ih, hg, Nat.not_lt.mpr hk]
  have hs : ((List.range m).map f).sum = ∑ j : Fin m, f j.val := by
    rw [Fin.sum_univ_eq_sum_range]
    rw [← List.sum_toFinset f List.nodup_range, List.toFinset_range]
  unfold value
  change encodeNat (decodeNat (frameAt (encodeNat 0) v) +
    decodeNat (firstFrame (Partition.reduceToSubsetSum ((List.range w.length).flatMap g)))) = _
  rw [aux _ (hx ▸ decoded_list_length_le hw), at_nat hv (by omega)]
  simp [Partition.reduceToSubsetSum, bitDecode_bitEncode, Cslib.Complexity.Karp.encodeSS,
    decode_encodeNat, hs]
  rfl

/-! ### The verifier -/

private def positive (v : Bits) :=
  allF (fun _ b => decide (0 < decodeNat b)) [] v

private lemma polyPositive {v : Bits → Bits} (hv : IsPolyTime v) :
    IsPolyTime fun s => positive (v s) :=
  polyAllF (P := fun _ b => decide (0 < decodeNat b))
    (polyNatLt (polyConst []) polyAfterFrame) (polyConst []) hv

private lemma nat_eq {b : Bits} {a : ℕ} (h : bitDecode b = some a) : decodeNat b = a :=
  Option.some.inj h

private lemma positive_eq {s : Bits} {v : List ℕ} (h : bitDecode s = some v) :
    positive s ↔ ∀ a ∈ v, 0 < a := by
  unfold positive
  rw [allF_decode (Q := fun a => decide (0 < a)) h (fun b a e => by rw [nat_eq e])]
  simp

private def checkRow (c p q : Bits) :=
  let d := encodeNat (decodeNat (firstFrame c) + 1)
  let w := afterFrame c
  let a := firstFrame p
  let b := afterFrame p
  frameCountEq d a && frameCountEq d b && positive a && positive b &&
    decide (decodeNat (value a w) * decodeNat q = decodeNat (value b w))

private lemma polyRow : IsPolyTime fun s => checkRow (firstFrame s)
    (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) := by
  have hd : IsPolyTime fun s => encodeNat (decodeNat (firstFrame (firstFrame s)) + 1) := by
    simpa [Function.comp_def, decode_encodeNat] using
      polyEncodeAdd (polyFirstFrame.comp polyFirstFrame) (polyConst (encodeNat 1))
  have hw := polyFirstFrame.comp polyAfterFrame
  have hp := polyAfterFrame.comp polyFirstFrame
  have ha := hp.comp polyFirstFrame
  have hb := hp.comp polyAfterFrame
  have he := polyNatEq (polyEncodeMul (polyValue ha hw) (polyAfterFrame.comp polyAfterFrame))
    (polyValue hb hw)
  simp only [decode_encodeNat] at he
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (polyFrameCountEq hd ha) (polyFrameCountEq hd hb)) (polyPositive ha)) (polyPositive hb)) he

private def verify (n : ℕ) (z : Bits × Bits) :=
  let x := z.1
  let w := z.2
  (bitDecode (α := Inst) x).isSome && (bitDecode (α := Row) w).isSome &&
    frameCountEq (encodeNat n) (afterFrame x) &&
    frameCountEq (firstFrame x) (firstFrame w) && positive (firstFrame w) &&
    all2 checkRow (delimit (firstFrame x) ++ firstFrame w) (afterFrame x) (afterFrame w)

private lemma polyVerify (n : ℕ) : IsPolyTime (verify n) := by
  have hl := polyDecodable_list polyDecodable_nat
  have hr := polyDecodable_prod hl hl
  have hi := polyDecodable_prod polyDecodable_nat (polyDecodable_list hr)
  have hu : IsPolyTime unframeBits := polyBlocks [] (fun b => [b]) (fun _ => [])
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have hp := hx.comp polyAfterFrame
  have hm := hx.comp polyFirstFrame
  have hv := hw.comp polyFirstFrame
  have h := combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (hi _ hx) (hr _ hw)) (polyFrameCountEq (polyConst (encodeNat n)) hp))
    (polyFrameCountEq hm hv)) (polyPositive hv))
    (polyAll2 (P := checkRow) polyRow (polyPack hm hv) hp (hw.comp polyAfterFrame))
  apply polyFromRaw h
  intro z
  rw [show bitEncode z = delimit (bitEncode z.1) ++ bitEncode z.2 from rfl]
  simp only [Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode]
  rfl

private def valid (m : ℕ) (xs : List ℕ) (p : Row) (q : ℕ) : Prop :=
  p.1.length = m + 1 ∧ p.2.length = m + 1 ∧ (∀ a ∈ p.1, 0 < a) ∧
    (∀ a ∈ p.2, 0 < a) ∧ linearValue p.1 (vec m xs) * q = linearValue p.2 (vec m xs)

private lemma verify_eq {n : ℕ} {x w : Bits} {ps : List Row} {xs qs : List ℕ}
    (hi : bitDecode x = some (m, ps)) (hc : bitDecode w = some (xs, qs)) :
    verify n (x, w) ↔ ps.length = n ∧ xs.length = m ∧ (∀ a ∈ xs, 0 < a) ∧
      ps.length = qs.length ∧ ∀ r ∈ ps.zip qs, valid m xs r.1 r.2 := by
  classical
  obtain ⟨hm, hp⟩ := decode_pair_fields hi
  obtain ⟨hv, hq⟩ := decode_pair_fields hc
  simp only [verify, hi, hc, Option.isSome_some, Bool.and_eq_true, true_and,
    frameCountEq_decode hp, frameCountEq_decode hv, decode_encodeNat, nat_eq hm,
    decide_eq_true_eq, positive_eq hv, and_assoc]
  by_cases hl : xs.length = m
  · rw [all2_decode (Q := fun p q => decide (valid m xs p q)) hp hq]
    · simp
    intro b t p q hb ht
    obtain ⟨ha, hd⟩ := decode_pair_fields hb
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    simp only [checkRow, firstFrame_delimit, afterFrame_delimit, frameCountEq_decode ha,
      frameCountEq_decode hd, nat_eq hm, decode_encodeNat, Bool.and_eq_true, decide_eq_true_eq,
      positive_eq ha, positive_eq hd, and_assoc, valid, nat_eq ht]
    by_cases h₁ : p.1.length = m + 1
    · by_cases h₂ : p.2.length = m + 1
      · rw [value_eq ha hv h₁ hl, value_eq hd hv h₂ hl, decode_encodeNat, decode_encodeNat]
      · simp [h₂]
    · simp [h₁]
  · simp [hl]

private lemma sound {n : ℕ} {x w : Bits} {ps : List Row} {xs qs : List ℕ}
    (hi : bitDecode x = some (m, ps)) (hc : bitDecode w = some (xs, qs))
    (h : verify n (x, w)) :
    WellFormed n (m, ps) ∧ SimultaneousDivisibilityFeasible (m, ps) := by
  obtain ⟨hn, hl, hpos, he, hall⟩ := (verify_eq hi hc).mp h
  have row (p) (hp : p ∈ ps) : ∃ q, valid m xs p q := by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
    have hz : i < (ps.zip qs).length := by simp [← he, hi]
    have := hall _ (List.getElem_mem hz)
    rw [List.getElem_zip] at this
    exact ⟨_, this⟩
  refine ⟨⟨hn, fun p hp => ?_⟩, vec m xs, fun j => ?_, fun p hp => ?_⟩
  · obtain ⟨_, a, b, c, d, _⟩ := row p hp
    exact ⟨a, b, c, d⟩
  · have hj : j.val < xs.length := hl.symm ▸ j.isLt
    simpa [vec, List.getD, hj] using hpos _ (List.getElem_mem hj)
  · obtain ⟨q, _, _, _, _, hq⟩ := row p hp
    exact ⟨q, hq.symm⟩

/-! ### From the raw input length to a polynomial certificate bound -/

private lemma payload {α : Type} [BitstringEncoding α] {s : Bits} {as : List α}
    (h : bitDecode s = some as) {a : α} (ha : a ∈ as) :
    ∃ b : Bits, bitDecode b = some a ∧ b.length ≤ s.length := by
  classical
  by_contra! hn
  let f (z : α) := if z = a then s.length + 1 else 0
  have hu := sum_le_of_decode f (by
    intro b z e
    unfold f
    split
    · subst z
      exact hn b e
    · exact Nat.zero_le _) h
  have ht := (List.le_sum_of_mem (List.mem_map_of_mem (f := f) ha)).trans hu
  simp [f] at ht

private lemma good_of_decode {s : Bits} {v : List ℕ} {L : ℕ}
    (h : bitDecode s = some v) (hl : s.length ≤ L)
    (hv : v.length = m + 1) (hp : ∀ a ∈ v, 0 < a) :
    Good m (2 ^ (L + 1)) v := by
  refine ⟨hv, fun a ha => ⟨hp a ha, ?_⟩⟩
  obtain ⟨b, hb, ht⟩ := payload h ha
  apply Nat.le_of_lt
  apply Nat.size_le.mp
  rw [← nat_eq hb, ← BinaryNatEncoding.length_encodeNat,
    ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
  exact (Cslib.Complexity.FramedCNF.length_normalizeNat_le _).trans (by omega)

private lemma range_bound (hm : m + 1 ≤ B) (hb : 2 ≤ B) :
    (B + m * B) * (B + 1) + 1 ≤ B ^ 4 := by
  have ht : B + m * B ≤ B ^ 2 := by
    simpa [Nat.add_mul, pow_two, Nat.add_comm] using Nat.mul_le_mul_right B hm
  have hu : B + 2 ≤ B ^ 2 := by
    rw [pow_two]
    exact (show B + 2 ≤ 2 * B by omega).trans (Nat.mul_le_mul_right B hb)
  calc
    _ ≤ B ^ 2 * (B + 1) + B ^ 2 :=
      Nat.add_le_add (Nat.mul_le_mul_right _ ht) (by omega)
    _ = B ^ 2 * (B + 2) := by ring
    _ ≤ B ^ 2 * B ^ 2 := Nat.mul_le_mul_left _ hu
    _ = B ^ 4 := (pow_add B 2 2).symm

private noncomputable def budget (n : ℕ) : Polynomial ℕ :=
  let L := Polynomial.X
  let k := L + 1
  Polynomial.C 2 * (L * (Polynomial.C 2 * (k * Polynomial.C 4 * Polynomial.C 2 *
    Polynomial.C n + 1) + 1)) + 1 + Polynomial.C n * (Polynomial.C 2 * (k + 1) + 1)

private lemma complete {x : Bits} {ps : List Row} {n : ℕ} (hn : 5 ≤ n)
    (hi : bitDecode x = some (m, ps)) (hw : WellFormed n (m, ps))
    (hf : SimultaneousDivisibilityFeasible (m, ps)) :
    ∃ w : Bits, w.length ≤ (budget n).eval x.length ∧ verify n (x, w) := by
  let B := 2 ^ (x.length + 1)
  have hlen : ps.length = n := hw.1
  have row (p) (hp : p ∈ ps) : m + 1 ≤ x.length ∧ Good m B p.1 ∧ Good m B p.2 := by
    obtain ⟨s, hs, hl⟩ := payload (decode_pair_fields hi).2 hp
    obtain ⟨ha, hb⟩ := decode_pair_fields hs
    obtain ⟨ea, eb, pa, pb⟩ := hw.2 p hp
    have := length_frames s
    have hl' := length_afterFrame_le x
    have la : (firstFrame s).length ≤ x.length := by omega
    exact ⟨ea ▸ (decoded_list_length_le ha).trans la, good_of_decode ha la ea pa,
      good_of_decode hb (by omega) eb pb⟩
  have hm : m + 1 ≤ x.length := (row _ (List.getElem_mem (l := ps) (n := 0) (by omega))).1
  have hb : x.length + 1 < B := Nat.lt_two_pow_self
  have hg := fun p hp => (row p hp).2
  obtain ⟨y, hy, hd, hs⟩ := small hg hf
  let xs := List.ofFn y
  let qs := ps.map (quot y)
  refine ⟨bitEncode (xs, qs), ?_, (verify_eq hi (bitDecode_bitEncode (xs, qs))).mpr ?_⟩
  · have hx := list_nat_encode_length_le xs ((x.length + 1) * 4 * 2 * n + 1) (by
      intro a ha
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
      have hh := (hs j).trans (Nat.pow_le_pow_left
        (Nat.pow_le_pow_left (range_bound (m := m) (B := B) (by omega) (by omega)) 2) ps.length)
      rw [hlen] at hh
      unfold B at hh
      rw [← pow_mul, ← pow_mul, ← pow_mul] at hh
      exact (Nat.size_le_size hh).trans (by simp only [Nat.size_pow, Nat.mul_assoc, le_refl]))
    have hq := list_nat_encode_length_le qs (x.length + 1 + 1) (by
      intro a ha
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
      exact (Nat.size_le_size (quot_le y (hg p hp).1 (hg p hp).2)).trans (by
        unfold B
        rw [Nat.size_pow]))
    change (delimit (bitEncode xs) ++ bitEncode qs).length ≤ _
    rw [List.length_append, length_delimit]
    simp only [budget, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_one]
    have hxl : xs.length ≤ x.length := by simp only [xs, List.length_ofFn]; omega
    rw [show qs.length = n by simp [qs, hlen]] at hq
    have := hx.trans (Nat.mul_le_mul_right _ hxl)
    omega
  · have e : vec m xs = y := by funext j; simp [vec, xs, List.getD, j.isLt]
    refine ⟨hlen, List.length_ofFn, ?_, by simp [qs], ?_⟩
    · intro a ha
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
      exact hy j
    · have hz : ps.zip qs = ps.map (fun p => (p, quot y p)) := by
        simpa [qs] using (List.zip_map' (f := id) (g := quot y) (l := ps))
      rw [hz]
      intro r hr
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
      obtain ⟨a, b, c, d⟩ := hw.2 p hp
      refine ⟨a, b, c, d, ?_⟩
      rw [e]
      exact Nat.mul_div_cancel' (hd p hp)

end Helpers

open MetaMathlibExt.BitstringEncoding

/-- **SIMULTANEOUS DIVISIBILITY OF LINEAR POLYNOMIALS belongs to NP for every fixed number `n ≥ 5`
of divisibilities.** A yes-instance has a polynomially bounded certificate checkable in polynomial
time. -/
public theorem simultaneousDivisibilityFixedN_mem_NP (n : ℕ) (hn : 5 ≤ n) :
    simultaneousDivisibilityFixedNDec n ∈ Cslib.Complexity.NP
    := by
  classical
  refine ⟨budget n, verify n, polyVerify n, fun x => ?_⟩
  cases hi : bitDecode (α := Inst) x with
  | none => simp [simultaneousDivisibilityFixedNDec, hi, verify]
  | some i =>
    obtain ⟨m, ps⟩ := i
    simp only [simultaneousDivisibilityFixedNDec, hi, decide_eq_true_eq]
    constructor
    · exact fun h => complete hn hi h.1 h.2
    · rintro ⟨w, -, hv⟩
      cases hc : bitDecode (α := Row) w with
      | none => simp [verify, hc] at hv
      | some c => exact sound hi hc hv

end MetaMathlibExt.Complexity.NPComplete.SimultaneousDivisibilityOfLinearPolynomialsFixedN
