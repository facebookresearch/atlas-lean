/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.MultipurposeParallelPrecedenceMakespanDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Data.List.OfFn

/-!
# Membership in NP for parallel unit jobs with eligible machines and precedence

The certificate lists a machine and a start time for each job in input order. A positive,
strictly increasing tag distinguishes different positions even when the two assignments are
identical. The verifier compares each pair of entries and rejects equal machine-time pairs
with different tags. Precedence arcs index the list directly, not by tag. The starts increase
strictly along arcs, so no separate acyclicity algorithm is needed.

The verifier scans explicit lists and compares binary numbers. It never loops up to the
machine count or the deadline. With tags `1, …, n`, the certificate needs at most
`15 (|x| + 1)²` bits on input `x`: the machine and start time are bounded by input fields.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelPrecedenceMakespan

open MultiPurposeJobShopThreeJobs (Operation opLength)
open UnitFlowShopPrecedenceMakespan (Prec)
open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)

private abbrev Instance := MultipurposeParallelPrecedenceMakespanInstance
private abbrev Job := List (ℕ × List ℕ)
private abbrev Entry := ℕ × ℕ × ℕ
private abbrev pad : Entry := (0, 0, 0)

/-- A row pairs a single unit operation with an eligible machine. -/
private def row (m : ℕ) (job : Job) (e : Entry) : Bool :=
  decide (job.length = 1) && job.all fun o =>
    decide (o.1 = 1) && (o.2.any fun a => decide (a = e.2.1)) &&
      o.2.all fun a => decide (0 < a) && !decide (m < a)

/-- The zero tag at the right boundary ends the comparison of adjacent entries. -/
private def nextTag (p q : Entry) : Bool := decide (q.1 = 0) || decide (p.1 < q.1)

private def compatible (p q : Entry) : Bool :=
  decide (p.1 = q.1) || !decide (p.2.1 = q.2.1) || !decide (p.2.2 = q.2.2)

private def arc (c : List Entry) (a : ℕ × ℕ) : Bool :=
  decide (a.1 < c.length) && decide (a.2 < c.length) &&
    decide ((c.getD a.1 pad).2.2 < (c.getD a.2 pad).2.2)

/-- The length check prevents `zip` from silently dropping jobs or assignments. -/
private def check (i : Instance) (c : List Entry) : Bool :=
  decide (0 < i.1.1) &&
    ((decide (i.1.2.1.length = c.length) &&
      (i.1.2.1.zip c).all fun p => row i.1.1 p.1 p.2) &&
    ((c.all fun p => decide (0 < p.1) && decide (p.2.2 < i.1.2.2)) &&
    ((((pad :: c).zip (c ++ [pad])).all fun p => nextTag p.1 p.2) &&
    ((c.all fun p => c.all (compatible p)) && i.2.all (arc c)))))

private theorem tags (c : List Entry) (p : Entry) (h : ∀ q ∈ c, 0 < q.1) :
    (((p :: c).zip (c ++ [pad])).all fun z => nextTag z.1 z.2) = true ↔
      (p :: c).Pairwise (fun a b => a.1 < b.1) := by
  induction c generalizing p with
  | nil => simp [nextTag, pad]
  | cons q c ih =>
    have hq := (h q (by simp)).ne'
    rw [List.cons_append, List.zip_cons_cons, List.all_cons, Bool.and_eq_true,
      ih q (fun a ha => h a (List.mem_cons_of_mem _ ha)), List.pairwise_cons (a := p)]
    simp only [nextTag, hq, decide_false, Bool.false_or, decide_eq_true_eq]
    constructor
    · rintro ⟨hpq, hpw⟩
      refine ⟨?_, hpw⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact hpq
      · exact hpq.trans ((List.pairwise_cons.mp hpw).1 _ ha)
    · exact fun ⟨hp, hpw⟩ => ⟨hp q (by simp), hpw⟩

/-- A passing table gives start times which rank the precedence graph. -/
private theorem sound {i : Instance} {c : List Entry} (h : check i c = true) :
    WellFormed i ∧ MultipurposeParallelPrecedenceMakespanFeasible i := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hm, ⟨hl, hr⟩, he, ht, hd, ha⟩ := h
  simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at he
  have hpw := (List.pairwise_cons.mp ((tags c pad fun q hq => (he q hq).1).mp ht)).2
  let f (j : Fin i.1.2.1.length) := c.getD j.val pad
  have hf (j : Fin i.1.2.1.length) : f j = c[j.val]'(hl ▸ j.isLt) :=
    List.getD_eq_getElem _ _ _
  have hmem (j : Fin i.1.2.1.length) : f j ∈ c := hf j ▸ List.getElem_mem _
  have rows (j : Fin i.1.2.1.length) : row i.1.1 (i.1.2.1.get j) (f j) = true := by
    have hj : j.val < (i.1.2.1.zip c).length := by simp [← hl]
    have r := List.all_eq_true.mp hr _ (List.getElem_mem hj)
    rw [List.getElem_zip] at r
    rw [hf]
    exact r
  simp only [row, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not, not_lt] at rows
  have len (job) (hj : job ∈ i.1.2.1) : job.length = 1 := by
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hj
    exact (rows j).1
  have ops (t : Operation i.1) := (rows t.1).2 _ (List.get_mem _ t.2)
  have unit (t : Operation i.1) : opLength i.1 t = 1 := (ops t).1.1
  simp only [List.all_eq_true, arc, Bool.and_eq_true, decide_eq_true_eq] at ha
  have inc {j k : Fin i.1.2.1.length} (e : Prec i.2 j k) : (f j).2.2 < (f k).2.2 :=
    (ha (j.val, k.val) e).2
  have path {j k : Fin i.1.2.1.length} (e : Relation.TransGen (Prec i.2) j k) :
      (f j).2.2 < (f k).2.2 := by
    induction e with
    | single e => exact inc e
    | tail _ e ih => exact ih.trans (inc e)
  constructor
  · refine ⟨hm, ⟨rfl, ?_, ?_, ?_⟩, ?_, ?_, fun j hj => lt_irrefl _ (path hj)⟩
    · intro job hj hnil
      simpa [hnil] using len job hj
    · intro job hj o ho
      obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hj
      obtain ⟨a, ha, -⟩ := ((rows j).2 o ho).1.2
      exact List.ne_nil_of_mem ha
    · intro job hj o ho
      obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hj
      exact ((rows j).2 o ho).2
    · intro job hj
      obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hj
      exact ⟨(rows j).1, fun o ho => ((rows j).2 o ho).1.1⟩
    · rw [hl]
      exact fun a hmem => (ha a hmem).1
  · refine ⟨fun t => (f t.1).2.1, fun t => (f t.1).2.2, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · intro t
      obtain ⟨a, ha, rfl⟩ := (ops t).1.2
      exact ha
    · intro t u hne hmch _ _
      have hj : t.1 ≠ u.1 := by
        rintro eq
        obtain ⟨j, k⟩ := t
        obtain ⟨j', k'⟩ := u
        change j = j' at eq
        subst j'
        have := (rows j).1
        exact hne (congrArg (fun x => Sigma.mk j x) (Fin.ext (by omega)))
      have lt {j k : Fin i.1.2.1.length} (hjk : j < k) : (f j).1 < (f k).1 := by
        rw [hf, hf]
        exact (List.pairwise_iff_getElem.mp hpw) _ _ _ _ hjk
      have htag : (f t.1).1 ≠ (f u.1).1 := by
        rcases lt_or_gt_of_ne hj with h | h
        · exact (lt h).ne
        · exact (lt h).ne'
      have hh := List.all_eq_true.mp (List.all_eq_true.mp hd _ (hmem t.1)) _ (hmem u.1)
      simp only [compatible, htag, hmch, decide_true, decide_false, Bool.not_true,
        Bool.false_or, Bool.not_eq_true', decide_eq_false_iff_not] at hh
      rw [unit, unit]
      exact lt_or_gt_of_ne hh
    · intro j k k' hk
      have := (rows j).1
      omega
    · intro t u e
      rw [unit]
      exact inc e
    · intro t
      rw [unit]
      exact (he _ (hmem t.1)).2

/-- One framed triple uses at most `10b + 5` bits when each field uses at most `b`. -/
private theorem table_size (c : List Entry) (b : ℕ)
    (h : ∀ e ∈ c, e.1.size ≤ b ∧ e.2.1.size ≤ b ∧ e.2.2.size ≤ b) :
    (bitEncode c).length ≤ c.length * (10 * b + 5) := by
  induction c with
  | nil => exact Nat.zero_le _
  | cons e c ih =>
    obtain ⟨ht, hm, hs⟩ := h e List.mem_cons_self
    have rest := ih fun p hp => h p (List.mem_cons_of_mem _ hp)
    change (delimit (delimit (bitEncode e.1) ++ bitEncode e.2) ++ bitEncode c).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.bitEncode_pair_nat_length,
      BinaryNatEncoding.length_bitEncode, List.length_cons, Nat.add_mul, one_mul]
    omega

/-- The length estimate allows noncanonical binary inputs. -/
private theorem short {x : List Bool} {i : Instance} (hx : bitDecode x = some i)
    {c : List Entry} (hlen : c.length = i.1.2.1.length)
    (h : ∀ e ∈ c, e.1 ≤ c.length ∧ e.2.1 ≤ i.1.1 ∧ e.2.2 < i.1.2.2) :
    (bitEncode c).length ≤ 15 * (x.length + 1) ^ 2 := by
  have size {p : List Bool} {n : ℕ} (hp : bitDecode p = some n) : n.size ≤ p.length + 1 := by
    rw [← (Option.some.inj hp : decodeNat p = n), ← BinaryNatEncoding.length_encodeNat,
      ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
    exact Cslib.Complexity.FramedCNF.length_normalizeNat_le p
  obtain ⟨⟨m, jobs, K⟩, A⟩ := i
  dsimp only at hlen h
  obtain ⟨s, arcs, rfl, hs, -⟩ := decoded_pair_parts hx
  obtain ⟨u, r, rfl, hu, hv⟩ := decoded_pair_parts hs
  obtain ⟨v, w, rfl, hv, hw⟩ := decoded_pair_parts hv
  have hj := decoded_list_length_le hv
  have hm := size hu
  have hk := size hw
  simp only [List.length_append, length_delimit]
  set L := 2 * (2 * u.length + 1 + (2 * v.length + 1 + w.length)) + 1 + arcs.length
  apply le_trans (table_size c (L + 1) ?_)
  · calc
      _ ≤ (L + 1) * (15 * (L + 1)) := Nat.mul_le_mul (by omega) (by omega)
      _ = _ := by ring
  · intro e he
    obtain ⟨et, em, es⟩ := h e he
    have ht : c.length.size ≤ c.length := Nat.size_le.mpr Nat.lt_two_pow_self
    exact ⟨(Nat.size_le_size et).trans (by omega), (Nat.size_le_size em).trans (by omega),
      (Nat.size_le_size es.le).trans (by omega)⟩

/-- In a feasible instance the only operation of each job supplies its row of the table. -/
private theorem complete {x : List Bool} {i : Instance} (hx : bitDecode x = some i)
    (hw : WellFormed i) (hf : MultipurposeParallelPrecedenceMakespanFeasible i) :
    ∃ c, (bitEncode c).length ≤ 15 * (x.length + 1) ^ 2 ∧ check i c = true := by
  obtain ⟨a, σ, ⟨ha, hd, -⟩, hp, hK⟩ := hf
  have jobs (j : Fin i.1.2.1.length) := hw.2.2.1 _ (List.get_mem _ j)
  let op (j : Fin i.1.2.1.length) : Operation i.1 := ⟨j, ⟨0, by rw [(jobs j).1]; decide⟩⟩
  have unit (j) : opLength i.1 (op j) = 1 := (jobs j).2 _ (List.get_mem _ (op j).2)
  let entry (j : Fin i.1.2.1.length) : Entry := (j.val + 1, a (op j), σ (op j))
  let c := List.ofFn entry
  have len : c.length = i.1.2.1.length := List.length_ofFn
  have deadline (j) : (entry j).2.2 < i.1.2.2 := by
    have h := hK (op j)
    rw [unit] at h
    exact h
  have pos (q) (hq : q ∈ c) : 0 < q.1 ∧ q.2.2 < i.1.2.2 := by
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hq
    exact ⟨Nat.succ_pos _, deadline j⟩
  refine ⟨c, short hx len ?_, ?_⟩
  · intro q hq
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hq
    have bound := hw.2.1.2.2.2 _ (List.get_mem _ j) _ (List.get_mem _ (op j).2) _ (ha (op j))
    exact ⟨len.symm ▸ j.isLt, bound.2, deadline j⟩
  simp only [check, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨hw.1, ⟨len.symm, List.all_eq_true.mpr ?_⟩, ?_,
    (tags c pad fun q hq => (pos q hq).1).mpr ?_, ?_, ?_⟩
  · intro p hmem
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hmem
    rw [List.getElem_zip]
    simp only [c, List.getElem_ofFn, row, Bool.and_eq_true, decide_eq_true_eq,
      List.all_eq_true, List.any_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_lt]
    have hj' : j < i.1.2.1.length := by simpa [← len] using hj
    let k : Fin i.1.2.1.length := ⟨j, hj'⟩
    refine ⟨(jobs k).1, fun o ho => ⟨⟨(jobs k).2 o ho, ?_⟩,
      hw.2.1.2.2.2 _ (List.get_mem _ k) o ho⟩⟩
    obtain ⟨u, rfl⟩ := List.mem_iff_get.mp ho
    have hjlen : i.1.2.1[j].length = 1 := (jobs k).1
    have eu : u = (op k).2 := Fin.ext (by omega)
    rw [eu]
    exact ⟨_, ha (op k), rfl⟩
  · simpa only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] using pos
  · rw [List.pairwise_cons]
    refine ⟨fun q hq => (pos q hq).1, ?_⟩
    simp only [c, List.pairwise_iff_getElem, List.getElem_ofFn, entry]
    exact fun _ _ _ _ h => Nat.succ_lt_succ h
  · simp only [List.all_eq_true]
    intro p hp' q hq
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hp'
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hq
    simp only [compatible, entry, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      decide_eq_false_iff_not, Nat.add_right_cancel_iff]
    by_cases h : j = k
    · exact Or.inl (Or.inl (congrArg Fin.val h))
    by_cases he : a (op j) = a (op k)
    · have sep := hd (op j) (op k) (fun eq => h (congrArg Sigma.fst eq)) he
        (by rw [unit]; decide) (by rw [unit]; decide)
      rw [unit, unit] at sep
      exact Or.inr (by omega)
    · exact Or.inl (Or.inr he)
  · simp only [List.all_eq_true, arc, Bool.and_eq_true, decide_eq_true_eq]
    intro b hb
    obtain ⟨hj, hk⟩ := hw.2.2.2.1 b hb
    have hj' : b.1 < c.length := by rwa [len]
    have hk' : b.2 < c.length := by rwa [len]
    refine ⟨⟨hj', hk'⟩, ?_⟩
    rw [List.getD_eq_getElem _ _ hj', List.getD_eq_getElem _ _ hk']
    simp only [c, List.getElem_ofFn]
    have h := hp (op ⟨_, hj⟩) (op ⟨_, hk⟩) hb
    rw [unit] at h
    exact h

/-! ### Frame operations on the original bit strings -/

private abbrev Bits := List Bool

private def machine (e : Bits) := firstFrame (afterFrame e)
private def start (e : Bits) := afterFrame (afterFrame e)

private def inRange (m a : Bits) : Bool :=
  decide (decodeNat [] < decodeNat a) && !decide (decodeNat m < decodeNat a)

private def same (b a : Bits) : Bool := decide (decodeNat a = decodeNat b)

/-- Context `z` packs the number of machines and the selected machine. -/
private def unitOp (z o : Bits) : Bool :=
  decide (decodeNat (firstFrame o) = decodeNat (encodeNat 1)) &&
    anyF same (afterFrame z) (afterFrame o) && allF inRange (firstFrame z) (afterFrame o)

private def rowBits (m job e : Bits) : Bool :=
  frameCountEq (encodeNat 1) job && allF unitOp (delimit m ++ machine e) job

private def inTime (K e : Bits) : Bool :=
  decide (decodeNat [] < decodeNat (firstFrame e)) && decide (decodeNat (start e) < decodeNat K)

private def adjacent (_ p q : Bits) : Bool :=
  decide (decodeNat (firstFrame q) = decodeNat []) ||
    decide (decodeNat (firstFrame p) < decodeNat (firstFrame q))

private def separate (p q : Bits) : Bool :=
  decide (decodeNat (firstFrame p) = decodeNat (firstFrame q)) ||
    !decide (decodeNat (machine p) = decodeNat (machine q)) ||
    !decide (decodeNat (start p) = decodeNat (start q))

private def respects (w a : Bits) : Bool :=
  frameLt (firstFrame a) w && frameLt (afterFrame a) w &&
    decide (decodeNat (start (frameAt (firstFrame a) w)) <
      decodeNat (start (frameAt (afterFrame a) w)))

private def raw (x w : Bits) : Bool :=
  let m := firstFrame (firstFrame x)
  let rest := afterFrame (firstFrame x)
  let border := delimit (bitEncode pad)
  decide (decodeNat [] < decodeNat m) &&
    (all2 rowBits m (firstFrame rest) w &&
    (allF inTime (afterFrame rest) w &&
    (all2 adjacent [] (border ++ w) (w ++ border) &&
    (allF (fun c p => allF separate p c) w w && allF respects w (afterFrame x)))))

/-- Both encodings must decode, including any fields the schedule does not use. -/
private def verify (q : Bits × Bits) : Bool :=
  (bitDecode (α := Instance) q.1).isSome &&
    ((bitDecode (α := List Entry) q.2).isSome && raw q.1 q.2)

private theorem fields {b : Bits} {e : Entry} (h : bitDecode b = some e) :
    decodeNat (firstFrame b) = e.1 ∧ decodeNat (machine b) = e.2.1 ∧
      decodeNat (start b) = e.2.2 := by
  obtain ⟨h₁, h₂⟩ := decode_pair_fields h
  obtain ⟨ha, ht⟩ := decode_pair_fields h₂
  exact ⟨Option.some.inj h₁, Option.some.inj ha, Option.some.inj ht⟩

private theorem rowBits_eq {b d : Bits} {j : Job} {e : Entry} (m : Bits)
    (hj : bitDecode b = some j) (he : bitDecode d = some e) :
    rowBits m b d = row (decodeNat m) j e := by
  rw [rowBits, row, frameCountEq_decode hj, decode_encodeNat]
  congr 1
  apply allF_decode hj
  intro u o ho
  obtain ⟨hp, hs⟩ := decode_pair_fields ho
  simp only [unitOp, afterFrame_delimit, firstFrame_delimit, decode_encodeNat, Option.some.inj hp]
  congr 1
  · congr 1
    apply anyF_decode hs
    intro a A ha
    rw [same, (fields he).2.1, (Option.some.inj ha : decodeNat a = A)]
  · apply allF_decode hs
    intro a A ha
    rw [inRange, (Option.some.inj ha : decodeNat a = A)]
    rfl

private theorem respects_eq {w b : Bits} {c : List Entry} {a : ℕ × ℕ}
    (hw : bitDecode w = some c) (hb : bitDecode b = some a) : respects w b = arc c a := by
  obtain ⟨hu, hv⟩ := decode_pair_fields hb
  have eu : decodeNat (firstFrame b) = a.1 := Option.some.inj hu
  have ev : decodeNat (afterFrame b) = a.2 := Option.some.inj hv
  rw [respects, arc, frameLt_decode hw, frameLt_decode hw, eu, ev]
  by_cases hj : a.1 < c.length
  · by_cases hk : a.2 < c.length
    · have h₁ : decodeNat (firstFrame b) < c.length := eu.symm ▸ hj
      have h₂ : decodeNat (afterFrame b) < c.length := ev.symm ▸ hk
      have u := (fields (frameAt_decode hw h₁)).2.2
      have v := (fields (frameAt_decode hw h₂)).2.2
      rw [u, v, List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hk]
      simp only [eu, ev]
    · simp [hk]
  · simp [hj]

/-- Appending a boundary entry preserves even noncanonical payloads in the original table. -/
private theorem endPad {w : Bits} {c : List Entry} (h : bitDecode w = some c) :
    bitDecode (w ++ delimit (bitEncode pad)) = some (c ++ [pad]) := by
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  have he : w ++ delimit (bitEncode pad) = ((bs ++ [bitEncode pad]).map delimit).flatten := by
    simp [blocks_decode_sound hb]
  change (undelimitBlocks _).bind (List.mapM bitDecode) = _
  rw [he, undelimitBlocks_flatten_delimit, Option.bind_some, List.mapM_append, hm]
  simp [bitDecode_bitEncode]

private theorem raw_eq {x w : Bits} {i : Instance} {c : List Entry}
    (hx : bitDecode x = some i) (hw : bitDecode w = some c) : raw x w = check i c := by
  obtain ⟨hshop, hA⟩ := decode_pair_fields hx
  obtain ⟨hm, hrest⟩ := decode_pair_fields hshop
  obtain ⟨hj, hK⟩ := decode_pair_fields hrest
  have hleft : bitDecode (delimit (bitEncode pad) ++ w) = some (pad :: c) := by
    rw [decode_list_delimit, bitDecode_bitEncode, hw]
    rfl
  have hadj (p q : Bits) (a b : Entry) (hp : bitDecode p = some a) (hq : bitDecode q = some b) :
      adjacent [] p q = nextTag a b := by
    rw [adjacent, nextTag, (fields hp).1, (fields hq).1]
    rfl
  have hsep (p q : Bits) (a b : Entry) (hp : bitDecode p = some a) (hq : bitDecode q = some b) :
      separate p q = compatible a b := by
    obtain ⟨ha, hm, ht⟩ := fields hp
    obtain ⟨hb, hn, hu⟩ := fields hq
    rw [separate, compatible, ha, hm, ht, hb, hn, hu]
  dsimp only [raw, check]
  rw [all2_decode hj hw (fun b d j e hj' he => rowBits_eq _ hj' he),
    all2_decode hleft (endPad hw) hadj, allF_decode hA (fun b a hb => respects_eq hw hb)]
  have htime (b : Bits) (e : Entry) (he : bitDecode b = some e) :
      inTime (afterFrame (afterFrame (firstFrame x))) b =
        (decide (0 < e.1) && decide (e.2.2 < i.1.2.2)) := by
    rw [inTime, (fields he).1, (fields he).2.2, Option.some.inj hK]
    rfl
  have hpair (p : Bits) (a : Entry) (hp : bitDecode p = some a) :
      allF separate p w = c.all (compatible a) :=
    allF_decode hw fun q b hq => hsep p q a b hp hq
  rw [allF_decode hw htime, allF_decode (P := fun c p => allF separate p c) hw hpair]
  simp only [Option.some.inj hm, List.length_cons, List.length_append, List.length_nil,
    Nat.zero_add, decide_true, Bool.true_and]
  rfl

/-! ### Polynomial time on all inputs -/

private theorem polyRows : IsPolyTime fun s => rowBits (firstFrame s)
    (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) := by
  have f := polyFirstFrame
  have r := polyAfterFrame
  have range : IsPolyTime fun s => inRange (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatLt (polyConst []) r) (polyNotB (polyNatLt f r))
  have hSame : IsPolyTime fun s => same (firstFrame s) (afterFrame s) := polyNatEq r f
  have unit : IsPolyTime fun s => unitOp (firstFrame s) (afterFrame s) :=
    combine Bool.and (combine Bool.and (polyNatEq (r.comp f) (polyConst (encodeNat 1)))
      (polyAnyF hSame (f.comp r) (r.comp r))) (polyAllF range (f.comp f) (r.comp r))
  have job := r.comp f
  have selected := ((r.comp r).comp r).comp f
  exact combine Bool.and (polyFrameCountEq (polyConst (encodeNat 1)) job)
    (polyAllF unit (polyPack f selected) job)

private theorem polyRaw {X W : Bits → Bits} (hx : IsPolyTime X) (hw : IsPolyTime W) :
    IsPolyTime fun s => raw (X s) (W s) := by
  have f := polyFirstFrame
  have r := polyAfterFrame
  have z := polyConst []
  have m := (hx.comp f).comp f
  have rest := (hx.comp f).comp r
  have time : IsPolyTime fun s => inTime (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatLt z (r.comp f)) (polyNatLt ((r.comp r).comp r) f)
  have adj : IsPolyTime fun s => adjacent (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    combine Bool.or (polyNatEq ((r.comp r).comp f) z)
      (polyNatLt ((r.comp f).comp f) ((r.comp r).comp f))
  have border := polyConst (delimit (bitEncode pad))
  have order := polyAll2 (P := adjacent) adj z (StreamScan.polyAppend border hw)
    (StreamScan.polyAppend hw border)
  have sep : IsPolyTime fun s => separate (firstFrame s) (afterFrame s) :=
    combine Bool.or (combine Bool.or (polyNatEq (f.comp f) (r.comp f))
      (polyNotB (polyNatEq ((f.comp r).comp f) ((r.comp r).comp f))))
      (polyNotB (polyNatEq ((f.comp r).comp r) ((r.comp r).comp r)))
  have pairs := polyAllF (P := fun c p => allF separate p c) (polyAllF sep r f) hw hw
  have u := r.comp f
  have v := r.comp r
  have arcs : IsPolyTime fun s => respects (firstFrame s) (afterFrame s) :=
    combine Bool.and (combine Bool.and (polyFrameLt u f) (polyFrameLt v f))
      (polyNatLt (((polyFrameAt u f).comp r).comp r) (((polyFrameAt v f).comp r).comp r))
  exact combine Bool.and (polyNatLt z m) (combine Bool.and (polyAll2 polyRows m (rest.comp f) hw)
    (combine Bool.and (polyAllF time (rest.comp r) hw)
      (combine Bool.and order (combine Bool.and pairs (polyAllF arcs hw (hx.comp r))))))

private theorem polyVerify : IsPolyTime verify := by
  have bits : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have x := polyFirstFrame.comp bits
  have w := polyAfterFrame.comp bits
  have n := polyDecodable_nat
  have job : PolyDecodable Job := polyDecodable_list (polyDecodable_prod n (polyDecodable_list n))
  have shop := polyDecodable_prod n (polyDecodable_prod (polyDecodable_list job) n)
  have inst := polyDecodable_prod shop (polyDecodable_list (polyDecodable_prod n n))
  have table := polyDecodable_list (polyDecodable_prod n (polyDecodable_prod n n))
  refine polyFromRaw (combine Bool.and (inst _ x)
    (combine Bool.and (table _ w) (polyRaw x w))) ?_
  rintro ⟨u, v⟩
  rw [show bitEncode (u, v) = delimit (bitEncode u) ++ bitEncode v from rfl]
  simp only [Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode, verify]

/-- **`PMPM|prec; pᵢ = 1|C_max` belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem multipurposeParallelPrecedenceMakespan_mem_NP :
    multipurposeParallelPrecedenceMakespanDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 15 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := Instance) x with
  | none => simp [multipurposeParallelPrecedenceMakespanDec, hx, verify]
  | some i =>
    simp only [multipurposeParallelPrecedenceMakespanDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨c, hs, hc⟩ := complete hx hw hf
      refine ⟨bitEncode c, by simpa using hs, ?_⟩
      simp [verify, hx, bitDecode_bitEncode, raw_eq hx (bitDecode_bitEncode c), hc]
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := List Entry) w with
      | none => simp [verify, hw] at hv
      | some c =>
        apply sound (c := c)
        simpa [verify, hx, hw, raw_eq hx hw] using hv

end MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelPrecedenceMakespan
