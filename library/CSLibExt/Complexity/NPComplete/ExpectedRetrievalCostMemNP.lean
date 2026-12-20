/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ExpectedRetrievalCostDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.Akari.Frames
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.CardinalitySubsetSum
import CSLibExt.Computability.Complexity.Karp.PartitionMembership
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.Tabulate
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.List
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# EXPECTED RETRIEVAL COST belongs to NP

The verifier uses integer arithmetic to check a common denominator, the sector assignments
and the scaled record probabilities.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ExpectedRetrievalCost

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

private abbrev Bits := List Bool
private abbrev Inst := ExpectedRetrievalCostInstance
private abbrev Pair := ℕ × ℕ
private abbrev Cert := ℕ × List Pair

private def row (c : Cert) (r : ℕ) : Pair := c.2.getD r (0, 0)

private def Matches (d : ℕ) (q t : Pair) : Prop :=
  0 < q.2 ∧ q.1 ≤ q.2 ∧ q.1 * d = t.2 * q.2

-- The arrival time and the first time after departure differ by the latency. Keeping
-- both sides separately lets the verifier use only addition, multiplication and comparison.
private def arrival (m i j : ℕ) : ℕ := if i < j then j else m + j

private def total (n : ℕ) (c : Cert) (g : ℕ → ℕ → ℕ) : ℕ :=
  ∑ r : Fin n, ∑ s : Fin n,
    (row c r).2 * (row c s).2 * g (row c r).1 (row c s).1

private def Valid (a : Inst) (c : Cert) : Prop :=
  c.2.length = a.1.length ∧ 0 < c.1 ∧ 0 < a.2.2 ∧ a.2.1 ≤ a.1.length ∧
  (∀ r : Fin a.1.length, Matches c.1 (a.1.getD r (0, 0)) (row c r) ∧ (row c r).1 < a.2.1) ∧
  (∑ r : Fin a.1.length, (row c r).2) = c.1 ∧
  (∀ j : Fin a.1.length, j.val < a.2.1 → ∃ r : Fin a.1.length, (row c r).1 = j.val) ∧
  total a.1.length c (arrival a.2.1) ≤
    c.1 * c.1 * a.2.2 + total a.1.length c (fun i _ => i + 1)

/-! ### Correctness of the integer checks -/

variable {a : Inst} {c : Cert}

private theorem Matches.scale {d : ℕ} {q t : Pair} (h : Matches d q t) :
    (t.2 : ℚ) = toRat q * d := by
  have hb : (q.2 : ℚ) ≠ 0 := by exact_mod_cast h.1.ne'
  rw [toRat, div_mul_eq_mul_div, eq_div_iff hb]
  exact_mod_cast h.2.2.symm

private theorem normalized (hd : 0 < c.1)
    (h : ∀ r : Fin a.1.length, Matches c.1 a.1[r] (row c r)) :
    (∑ r : Fin a.1.length, (row c r).2) = c.1 ↔ (a.1.map toRat).sum = 1 := by
  have hd' : (c.1 : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [← Nat.cast_inj (R := ℚ), Nat.cast_sum, ← List.ofFn_getElem_eq_map, Fin.sum_ofFn]
  simp_rw [fun r => (h r).scale, Fin.getElem_fin]
  rw [← Finset.sum_mul, mul_eq_right₀ hd']

private theorem byRecord (f : Fin a.1.length → Fin a.2.1) (g : Fin a.2.1 → ℚ) :
    ∑ i, sectorProb a f i * g i = ∑ r, toRat a.1[r] * g (f r) := by
  simp only [sectorProb, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp

private theorem costByRecord (f : Fin a.1.length → Fin a.2.1) :
    retrievalCost a f = ∑ r, ∑ s,
      toRat a.1[r] * toRat a.1[s] * latency a.2.1 (f r) (f s) := by
  unfold retrievalCost
  simp only [mul_assoc, ← Finset.mul_sum]
  rw [byRecord]
  simp_rw [byRecord]

private theorem cost_iff (hd : 0 < c.1) (f : Fin a.1.length → Fin a.2.1)
    (hf : ∀ r : Fin a.1.length, (row c r).1 = (f r).val)
    (h : ∀ r : Fin a.1.length, Matches c.1 a.1[r] (row c r)) :
    total a.1.length c (arrival a.2.1) ≤
        c.1 * c.1 * a.2.2 + total a.1.length c (fun i _ => i + 1) ↔
      retrievalCost a f ≤ a.2.2 := by
  have step (i j : Fin a.2.1) : arrival a.2.1 i j = latency a.2.1 i j + (i.val + 1) := by
    unfold arrival latency
    split <;> omega
  have e : (total a.1.length c (arrival a.2.1) : ℚ) =
      (c.1 : ℚ) * c.1 * retrievalCost a f + total a.1.length c (fun i _ => i + 1) := by
    rw [costByRecord]
    simp only [total, Nat.cast_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
    rw [hf r, hf s, step]
    push_cast
    rw [(h r).scale, (h s).scale]
    ring
  have hp : 0 < (c.1 : ℚ) * c.1 := by positivity
  rw [← Nat.cast_le (α := ℚ), e, Nat.cast_add, Nat.cast_mul, Nat.cast_mul,
    add_le_add_iff_right, mul_le_mul_iff_right₀ hp]

private theorem sound (hc : Valid a c) : WellFormed a ∧ ExpectedRetrievalCostFeasible a := by
  obtain ⟨-, hd, hk, hm, rows, hs, cover, cost⟩ := hc
  have h (r : Fin a.1.length) : Matches c.1 a.1[r] (row c r) := by
    simpa only [List.getD_eq_getElem _ _ r.isLt, Fin.getElem_fin] using (rows r).1
  let f : Fin a.1.length → Fin a.2.1 := fun r => ⟨(row c r).1, (rows r).2⟩
  refine ⟨⟨?_, (normalized hd h).mp hs, hk⟩, f, ?_, (cost_iff hd f (fun _ => rfl) h).mp cost⟩
  · intro q hq
    obtain ⟨r, rfl⟩ := List.mem_iff_get.mp hq
    exact ⟨(h r).1, (h r).2.1⟩
  · intro j
    obtain ⟨r, hr⟩ := cover ⟨j, j.isLt.trans_le hm⟩ j.isLt
    exact ⟨r, Fin.ext hr⟩

/-! ### A common denominator with a short binary encoding -/

private def denom (l : List Pair) := (l.map Prod.snd).prod

private theorem denom_size {x : Bits} (hx : bitDecode x = some a) :
    (denom a.1).size ≤ 2 * x.length + 1 := by
  have bound (l : List Pair) : denom l < 2 ^ ((l.map fun q => q.2.size).sum + 1) := by
    induction l with
    | nil => decide
    | cons q l ih =>
      simp only [denom, List.map_cons, List.prod_cons, List.sum_cons, add_assoc, pow_add]
      exact Nat.mul_lt_mul_of_lt_of_lt (Nat.size_le.mp le_rfl) ih
  have hs := sum_le_of_decode (fun q : Pair => q.2.size - 1) (by
    intro b q h
    have ht := MinimumEquivalentDigraph.size_decodeNat_le (afterFrame b)
    rw [Option.some.inj (decode_pair_fields h).2] at ht
    have := length_afterFrame_le b
    omega) (decode_pair_fields hx).1
  have sum (l : List Pair) : (l.map fun q => q.2.size).sum ≤
      (l.map fun q => q.2.size - 1).sum + l.length := by
    induction l with
    | nil => simp
    | cons q l ih => simp only [List.map_cons, List.sum_cons, List.length_cons]; omega
  have := sum a.1
  have := length_frames x
  have := decoded_fst_list_length_le hx
  exact (Nat.size_le.mpr (bound a.1)).trans (by omega)

private theorem short {x : Bits} (hx : bitDecode x = some a)
    (t : Fin a.1.length → Pair) (ht : ∀ r, (t r).1 < a.1.length ∧ (t r).2 ≤ denom a.1) :
    (bitEncode (denom a.1, List.ofFn t)).length ≤ 16 * (x.length + 1) ^ 2 := by
  have hn := decoded_fst_list_length_le hx
  have hd := denom_size hx
  have hb := MinimumEquivalentDigraph.length_encode_list_le (List.ofFn t) (4 * x.length + 2) (by
    intro p hp
    obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hp
    rw [BinaryNatEncoding.bitEncode_pair_nat_length]
    have h₁ := Nat.size_le.mpr (((ht r).1.trans_le hn).trans Nat.lt_two_pow_self)
    have h₂ := Nat.size_le_size (ht r).2
    omega)
  rw [List.length_ofFn] at hb
  change (delimit (bitEncode (denom a.1)) ++ bitEncode (List.ofFn t)).length ≤ _
  rw [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
  nlinarith [Nat.mul_le_mul_right (2 * (4 * x.length + 2) + 1) hn]

private theorem complete {x : Bits} (hx : bitDecode x = some a) (hw : WellFormed a)
    (ha : ExpectedRetrievalCostFeasible a) :
    ∃ c : Cert, (bitEncode c).length ≤ 16 * (x.length + 1) ^ 2 ∧ Valid a c := by
  obtain ⟨f, surj, cost⟩ := ha
  have hm : a.2.1 ≤ a.1.length := by simpa using Fintype.card_le_of_surjective f surj
  let d := denom a.1
  have hd : 0 < d := by
    apply List.prod_pos
    intro b hb
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hb
    exact (hw.1 q hq).1
  let t := fun r : Fin a.1.length => ((f r).val, a.1[r].1 * (d / a.1[r].2))
  let c : Cert := (d, List.ofFn t)
  have lookup (r : Fin a.1.length) : row c r = t r := by
    simp [row, c, r.isLt]
  have scale (r : Fin a.1.length) : Matches d a.1[r] (t r) ∧ (t r).2 ≤ d := by
    obtain ⟨hb, hab⟩ := hw.1 _ (List.get_mem a.1 r)
    have dvd : a.1[r].2 ∣ d := List.dvd_prod (List.mem_map_of_mem (List.get_mem a.1 r))
    refine ⟨⟨hb, hab, ?_⟩, ?_⟩
    · simp only [t, mul_assoc, Nat.div_mul_cancel dvd]
    · exact (Nat.mul_le_mul_right _ hab).trans_eq (Nat.mul_div_cancel' dvd)
  have h (r : Fin a.1.length) : Matches c.1 a.1[r] (row c r) := lookup r ▸ (scale r).1
  have hf (r : Fin a.1.length) : (row c r).1 = (f r).val := by rw [lookup]
  refine ⟨c, short hx t (fun r => ⟨(f r).isLt.trans_le hm, (scale r).2⟩), List.length_ofFn,
    hd, hw.2.2, hm, ?_, (normalized hd h).mpr hw.2.1, ?_, (cost_iff hd f hf h).mpr cost⟩
  · intro r
    rw [List.getD_eq_getElem _ _ r.isLt]
    exact ⟨h r, (hf r).trans_lt (f r).isLt⟩
  · intro j hj
    obtain ⟨r, hr⟩ := surj ⟨j, hj⟩
    exact ⟨r, (hf r).trans (congrArg Fin.val hr)⟩

/-! ### Polynomial-time operations on every successful decoding -/

open Akari

section Operations

variable {A : Type} [BitstringEncoding A] {p : A → Prop} {f g : A → ℕ}

private theorem readsIte [DecidablePred p] (hp : Checks p) (hf : Reads f) (hg : Reads g) :
    Reads fun a => if p a then f a else g a := by
  obtain ⟨_, ht, t⟩ := checks_iff.mp hp
  obtain ⟨_, hu, h⟩ := reads_iff.mp hf
  obtain ⟨_, hv, k⟩ := reads_iff.mp hg
  refine reads_iff.mpr ⟨_, polyIte ht hu hv, fun ha => ?_⟩
  rw [if_congr (t ha) rfl rfl]
  split <;> [exact h ha; exact k ha]

private theorem checksLe (hf : Reads f) (hg : Reads g) : Checks fun a => f a ≤ g a := by
  simpa only [not_lt] using (hg.lt hf).not

private theorem readsAdd (hf : Reads f) (hg : Reads g) : Reads fun a => f a + g a := by
  obtain ⟨_, hu, h⟩ := reads_iff.mp hf
  obtain ⟨_, hv, k⟩ := reads_iff.mp hg
  exact reads_iff.mpr ⟨_, polyEncodeAdd hu hv, fun ha => by
    rw [Option.some.inj (h ha), Option.some.inj (k ha)]; exact bitDecode_bitEncode _⟩

private theorem readsMul (hf : Reads f) (hg : Reads g) : Reads fun a => f a * g a := by
  obtain ⟨_, hu, h⟩ := reads_iff.mp hf
  obtain ⟨_, hv, k⟩ := reads_iff.mp hg
  exact reads_iff.mpr ⟨_, polyEncodeMul hu hv, fun ha => by
    rw [Option.some.inj (h ha), Option.some.inj (k ha)]; exact bitDecode_bitEncode _⟩

open FrameMap (frameMarks frameMarks_frames)
open StreamScan (polyScan polyDelimit)

private theorem polyBinary : IsPolyTime fun s : Bits => encodeNat s.length := by
  have he (x : Bits) : firstFrame (delimit x) = x := by
    simpa only [List.append_nil] using firstFrame_delimit x []
  simpa only [Function.comp_def, he] using CardinalitySubsetSum.polyFramedLength.comp polyFirstFrame

variable {l : A → List Pair}

private theorem readsMarks (hl : Reads l) :
    ∃ m : Bits → Bits, IsPolyTime m ∧
      ∀ {s a}, bitDecode s = some a → (m s).length = (l a).length := by
  obtain ⟨u, hu, h⟩ := reads_iff.mp hl
  have hp : IsPolyTime frameMarks := polyScan _ _ _
  refine ⟨_, hu.comp hp, ?_⟩
  intro s a ha
  have hs := h ha
  change (undelimitBlocks (u s)).bind (List.mapM bitDecode) = some (l a) at hs
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp hs
  rw [Function.comp_apply, blocks_decode_sound hb, frameMarks_frames, List.length_replicate,
    length_eq_of_mapM_eq_some _ hm]

private theorem readsLength (hl : Reads l) : Reads fun a => (l a).length := by
  obtain ⟨_, hm, h⟩ := readsMarks hl
  exact reads_iff.mpr ⟨_, hm.comp polyBinary, fun ha => by
    rw [Function.comp_apply, h ha]; exact bitDecode_bitEncode _⟩

-- Tabulate the summands on the record indices, normalizing their binary payloads. The
-- first field of the PARTITION reduction is the sum of the resulting list.
open Cslib.Complexity.FramedCNF in
private theorem readsSum {F : A → ℕ → ℕ} (hl : Reads l)
    (hf : Reads fun p : A × ℕ => F p.1 p.2) :
    Reads fun a => ∑ r : Fin (l a).length, F a r := by
  obtain ⟨m, hm, h⟩ := readsMarks hl
  obtain ⟨u, hu, k⟩ := reads_iff.mp hf
  let term (i s : Bits) := delimit (normalizeNat (u (delimit s ++ encodeNat i.length)))
  have ht : IsPolyTime fun b => term (firstFrame b) (afterFrame b) :=
    ((polyPack polyAfterFrame (polyFirstFrame.comp polyBinary)).comp hu).comp
      (NormalizeMachine.isPolyTime_normalizeNat.comp polyDelimit)
  have hi : IsPolyTime (fun s : Bits => s) := ⟨Turing.idComputableInPolyTime _⟩
  have ht' := polyTabulate hm hi ht
  refine reads_iff.mpr ⟨_, (ht'.comp Partition.MembershipMachine.isPolyTime_reduceToSubsetSum).comp
    polyFirstFrame, ?_⟩
  intro s a ha
  have he (j : ℕ) : term (List.replicate j false) s = delimit (bitEncode (F a j)) := by
    have e : decodeNat (u (delimit s ++ encodeNat j)) = F a j :=
      Option.some.inj (k (decodePair ha (bitDecode_bitEncode j)))
    simp only [term, List.length_replicate, normalizeNat_eq_encode_decode, e,
      BinaryNatEncoding.bitEncode_nat]
  have e : (List.range (m s).length).flatMap (fun j => term (List.replicate j false) s) =
      bitEncode ((List.range (l a).length).map (F a)) := by
    simp only [h ha, he, Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap,
      List.flatMap_map]
  simp only [Function.comp_apply, Partition.reduceToSubsetSum, e, bitDecode_bitEncode,
    Cslib.Complexity.Karp.encodeSS, firstFrame_delimit]
  rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range, Finset.sum_range]
  exact bitDecode_bitEncode _

private theorem checksAllFin {P : A → ℕ → Prop} (hl : Reads l)
    (hp : Checks fun p : A × ℕ => P p.1 p.2) :
    Checks fun a => ∀ r : Fin (l a).length, P a r := by
  classical
  have test := (readsSum (F := fun a j => if P a j then 0 else 1) hl
    (readsIte hp (.const 0) (.const 1))).eq (.const 0)
  simpa [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)] using test

private theorem checksAnyFin {P : A → ℕ → Prop} (hl : Reads l)
    (hp : Checks fun p : A × ℕ => P p.1 p.2) :
    Checks fun a => ∃ r : Fin (l a).length, P a r := by
  simpa using (checksAllFin (P := fun a j => ¬P a j) hl hp.not).not

end Operations

/-! ### Assembling the verifier -/

section Tests

variable {A : Type} [BitstringEncoding A] {i : A → Inst} {w : A → Cert}

private theorem checks_rows (hi : Reads i) (hw : Reads w) : Checks fun a =>
    ∀ r : Fin (i a).1.length, Matches (w a).1 ((i a).1.getD r (0, 0)) (row (w a) r) ∧
      (row (w a) r).1 < (i a).2.1 := by
  have q := hi.fst.up.getD Reads.item (0, 0)
  have t := hw.snd.up.getD Reads.item (0, 0)
  apply checksAllFin (P := fun a r => Matches (w a).1 ((i a).1.getD r (0, 0)) (row (w a) r) ∧
    (row (w a) r).1 < (i a).2.1) hi.fst
  exact .and (.and ((Reads.const 0).lt q.snd) (.and (checksLe q.fst q.snd)
    ((readsMul q.fst hw.fst.up).eq (readsMul t.snd q.snd)))) (t.fst.lt hi.snd.fst.up)

private theorem checks_cover (hi : Reads i) (hw : Reads w) : Checks fun a =>
    ∀ j : Fin (i a).1.length, j.val < (i a).2.1 →
      ∃ r : Fin (i a).1.length, (row (w a) r).1 = j.val := by
  apply checksAllFin (P := fun a j => j < (i a).2.1 →
    ∃ r : Fin (i a).1.length, (row (w a) r).1 = j) hi.fst
  have hex := checksAnyFin (P := fun p r => (row (w p.1) r).1 = p.2) hi.fst.up
    ((hw.snd.up.up.getD Reads.item (0, 0)).fst.eq Reads.item.up)
  simpa only [not_and, not_not] using ((Reads.item.lt hi.snd.fst.up).and hex.not).not

private theorem readsTotal {g : A → ℕ → ℕ → ℕ} (hi : Reads i) (hw : Reads w)
    (hg : Reads fun p : (A × ℕ) × ℕ =>
      g p.1.1 (row (w p.1.1) p.1.2).1 (row (w p.1.1) p.2).1) :
    Reads fun a => total (i a).1.length (w a) (g a) := by
  let term := fun a r s => (row (w a) r).2 * (row (w a) s).2 *
    g a (row (w a) r).1 (row (w a) s).1
  have weight := (hw.snd.up.getD Reads.item (0, 0)).snd
  exact readsSum (F := fun a r => ∑ s : Fin (i a).1.length, term a r s) hi.fst
    (readsSum (F := fun p s => term p.1 p.2 s) hi.fst.up
      (readsMul (readsMul weight.up (hw.snd.up.up.getD Reads.item (0, 0)).snd) hg))

private theorem checks_valid (hi : Reads i) (hw : Reads w) : Checks fun a => Valid (i a) (w a) := by
  have m := hi.snd.fst
  have d := hw.fst
  have t := hw.snd.up.getD Reads.item (0, 0)
  have r := t.fst.up (D := ℕ)
  have s := (hw.snd.up (D := ℕ) |>.up.getD Reads.item (0, 0)).fst
  have arrive := readsTotal (g := fun a => arrival (i a).2.1) hi hw
    (readsIte (r.lt s) s (readsAdd m.up.up s))
  have depart := readsTotal (g := fun _ i _ => i + 1) hi hw (readsAdd r (.const 1))
  have mass := readsSum (F := fun a r => (row (w a) r).2) hi.fst t.snd
  have n := readsLength hi.fst
  have budget := readsMul (readsMul d d) hi.snd.snd
  refine Checks.and ((readsLength hw.snd).eq n) ?_
  exact .and ((Reads.const 0).lt d) (.and ((Reads.const 0).lt hi.snd.snd)
    (.and (checksLe m n) (.and (checks_rows hi hw) (.and (mass.eq d)
      (.and (checks_cover hi hw) (checksLe arrive (readsAdd budget depart)))))))

end Tests

private def verify (test : Bits → Bool) (p : Bits × Bits) : Bool :=
  (bitDecode (α := Inst) p.1).isSome && (bitDecode (α := Cert) p.2).isSome &&
    test (delimit p.1 ++ p.2)

open StreamScan (polyBlocks unframeBits unframeBits_encode)

private theorem polyVerify {test : Bits → Bool} (ht : IsPolyTime test) :
    IsPolyTime (verify test) := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have pair := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have inst := polyDecodable_prod (polyDecodable_list pair) pair
  have cert := polyDecodable_prod polyDecodable_nat (polyDecodable_list pair)
  have ok := combine Bool.and (inst _ hx) (cert _ hw)
  refine polyFromRaw (combine Bool.and ok ((polyPack hx hw).comp ht)) ?_
  rintro ⟨x, w⟩
  have e : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [e, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode, verify]

/-- **EXPECTED RETRIEVAL COST belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem expectedRetrievalCost_mem_NP :
    expectedRetrievalCostDec ∈ Cslib.Complexity.NP := by
  classical
  have input : Reads (fun p : Inst × Cert => p) := Reads.input
  obtain ⟨test, ht, spec⟩ := checks_iff.mp (checks_valid input.fst input.snd)
  refine ⟨Polynomial.C 16 * (Polynomial.X + 1) ^ 2, verify test, polyVerify ht, fun x => ?_⟩
  cases hx : bitDecode (α := Inst) x with
  | none => simp [expectedRetrievalCostDec, hx, verify]
  | some a =>
    simp only [expectedRetrievalCostDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, ha⟩
      obtain ⟨c, hlen, hc⟩ := complete hx hw ha
      refine ⟨bitEncode c, by simpa using hlen, ?_⟩
      simp only [verify, hx, bitDecode_bitEncode, Option.isSome_some, Bool.true_and]
      exact (spec (decodePair hx (bitDecode_bitEncode c))).mpr hc
    · rintro ⟨w, -, h⟩
      cases hw : bitDecode (α := Cert) w with
      | none => simp [verify, hw] at h
      | some c => exact sound ((spec (decodePair hx hw)).mp (Bool.and_eq_true_iff.mp h).2)

end MetaMathlibExt.Complexity.NPComplete.ExpectedRetrievalCost
