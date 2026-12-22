/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ChainsTimeLagsUnitMakespanDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameCount
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import Mathlib.Data.List.FinRange

/-!
# Single-machine makespan with chains, time lags and unit jobs belongs to NP

The certificate lists the starts in job order. For each arc `(j, k, l)` it also lists, in
three separate columns, `j`, `k` and `start j + l`. Checking the columns against the arcs lets
us use the frame multiplicity test on each endpoint column and the SUBSET-SUM verifier for
each addition. The last column must be strictly below the corresponding starts of the successors.
Thus starts strictly increase along arcs, ruling out cycles without a reachability computation.
Neither the verifier nor the certificate enumerates time slots up to the binary deadline.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ChainsTimeLagsUnitMakespan

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)

private abbrev Edge := ℕ × ℕ × ℕ
private abbrev Cert := List ℕ × List ℕ × List ℕ × List ℕ
private abbrev Bits := List Bool

private def offset (s : List ℕ) (e : Edge) : ℕ := s.getD e.1 0 + e.2.2

private def respects (s : List ℕ) (e : Edge) : Prop :=
  e.1 < s.length ∧ e.2.1 < s.length ∧ offset s e < s.getD e.2.1 0

private def Valid (i : ChainsTimeLagsUnitMakespanInstance) (s : List ℕ) : Prop :=
  i.1 = List.replicate s.length 1 ∧ (∀ t ∈ s, t < i.2.2) ∧ s.Nodup ∧
    (i.2.1.map Prod.fst).Nodup ∧ (i.2.1.map fun e => e.2.1).Nodup ∧
    ∀ e ∈ i.2.1, respects s e

private def columns (i : ChainsTimeLagsUnitMakespanInstance) (s : List ℕ) : Cert :=
  (s, i.2.1.map Prod.fst, i.2.1.map (fun e => e.2.1), i.2.1.map (offset s))

private theorem valid_iff (i : ChainsTimeLagsUnitMakespanInstance) :
    (∃ s, Valid i s) ↔ WellFormed i ∧ ChainsTimeLagsUnitMakespanFeasible i := by
  constructor
  · rintro ⟨s, hp, ht, hs, ha, hb, he⟩
    obtain ⟨hlen, hone⟩ := List.eq_replicate_iff.mp hp
    have unit (j : Job i) : processingTime i j = 1 := hone _ (i.1.get_mem j)
    let σ (j : Job i) := s.getD j.val 0
    have hj (j : Job i) : j.val < s.length := hlen ▸ j.isLt
    have lag (j k : Job i) (l : ℕ) (h : (j.val, k.val, l) ∈ i.2.1) : σ j + l < σ k :=
      (he _ h).2.2
    have inc : Arc i ≤ fun j k => σ j < σ k := by
      rintro j k ⟨l, h⟩
      exact lt_of_le_of_lt (Nat.le_add_right _ _) (lag j k l h)
    have acyclic (j : Job i) (h : Relation.TransGen (Arc i) j j) : False := by
      have h' : Relation.TransGen (· < ·) (σ j) (σ j) :=
        Relation.TransGen.lift (p := (· < ·)) σ inc j j h
      rw [Relation.transGen_eq_self] at h'
      exact lt_irrefl _ h'
    refine ⟨⟨hone, ?_, ha, hb, acyclic⟩, σ, ⟨?_, ?_⟩, ?_, ?_⟩
    · intro e h
      rw [hlen]
      exact ⟨(he e h).1, (he e h).2.1⟩
    · intro j k h
      unfold σ at h
      rw [List.getD_eq_getElem _ _ (hj j), List.getD_eq_getElem _ _ (hj k)] at h
      exact Fin.ext (hs.getElem_inj_iff.mp h)
    · intro j k h
      rw [unit]
      exact h
    · intro j k l h
      rw [unit, Nat.add_right_comm]
      exact lag j k l h
    · intro j
      rw [unit]
      unfold σ
      rw [List.getD_eq_getElem _ _ (hj j)]
      exact ht _ (List.getElem_mem _)
  · rintro ⟨⟨hp, hb, ha, hc, -⟩, σ, hσ, hl, ht⟩
    have unit (j : Job i) : processingTime i j = 1 := hp _ (i.1.get_mem j)
    refine ⟨List.ofFn σ, by rw [List.length_ofFn, List.eq_replicate_length]; exact hp,
      ?_, List.nodup_ofFn.mpr hσ.1, ha, hc, ?_⟩
    · intro t h
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp h
      have := ht j
      rw [unit] at this
      exact this
    · rintro ⟨j, k, l⟩ h
      obtain ⟨hj, hk⟩ := hb _ h
      have hlag := hl ⟨j, hj⟩ ⟨k, hk⟩ l h
      rw [unit, Nat.add_right_comm] at hlag
      simp only [respects, offset, List.length_ofFn]
      refine ⟨hj, hk, ?_⟩
      rw [List.getD_eq_getElem _ _ (by simpa using hj),
        List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_ofFn, List.getElem_ofFn]
      exact hlag

/-! ### A quadratic bound on the four columns -/

private theorem columns_length {x : Bits} {i : ChainsTimeLagsUnitMakespanInstance}
    (hx : bitDecode x = some i) {s : List ℕ} (h : Valid i s) :
    (bitEncode (columns i s)).length ≤ 21 * (x.length + 1) ^ 2 := by
  obtain ⟨p, es, K⟩ := i
  have hn := decoded_fst_list_length_le hx
  have hm := decoded_middle_list_length_le hx
  obtain ⟨hp, ht, -, -, -, he⟩ := h
  have hs : s.length ≤ x.length := (List.eq_replicate_iff.mp hp).1 ▸ hn
  have hK : K.size ≤ x.length + 1 := by
    obtain ⟨a, b, rfl, -, h'⟩ := decoded_pair_parts hx
    obtain ⟨c, d, rfl, -, hd⟩ := decoded_pair_parts h'
    have hd' : decodeNat d = K := Option.some.inj hd
    rw [← hd', ← BinaryNatEncoding.length_encodeNat, ← FramedCNF.normalizeNat_eq_encode_decode]
    exact (FramedCNF.length_normalizeNat_le d).trans (by simp; omega)
  have small (l : List ℕ) (hl : l.length ≤ x.length) (hb : ∀ t ∈ l, t < K) :
      (bitEncode l).length ≤ x.length * (2 * (x.length + 1) + 1) :=
    (list_nat_encode_length_le l _ fun t h => (Nat.size_le_size (hb t h).le).trans hK).trans
      (Nat.mul_le_mul_right _ hl)
  have h₁ := small s hs ht
  have h₂ := bounded_nat_list_encode_length_le (es.map Prod.fst) x.length
    (by simpa using hm) (by
      intro j hj
      obtain ⟨e, h, rfl⟩ := List.mem_map.mp hj
      exact (he e h).1.trans_le hs)
  have h₃ := bounded_nat_list_encode_length_le (es.map fun e => e.2.1) x.length
    (by simpa using hm) (by
      intro k hk
      obtain ⟨e, h, rfl⟩ := List.mem_map.mp hk
      exact (he e h).2.1.trans_le hs)
  have h₄ := small (es.map (offset s)) (by simpa using hm) (by
    intro t h
    obtain ⟨e, hem, rfl⟩ := List.mem_map.mp h
    obtain ⟨-, hk, hl⟩ := he e hem
    rw [List.getD_eq_getElem _ _ hk] at hl
    exact hl.trans (ht _ (List.getElem_mem hk)))
  change (delimit (bitEncode s) ++ (delimit (bitEncode (es.map Prod.fst)) ++
    (delimit (bitEncode (es.map fun e => e.2.1)) ++ bitEncode (es.map (offset s))))).length ≤ _
  simp only [List.length_append, length_delimit]
  nlinarith

/-! ### Checking the columns on raw bit strings -/

-- Count equal values, not equal payloads: a final zero carries an implicit leading one.
private def distinct (x : Bits) : Bool :=
  FrameCount.countCheck false (blocks [] (fun b => [true, b])
    (fun z => delimit (if z = some false then [true] else [])) x) [true, true]

private theorem distinct_iff {x : Bits} {l : List ℕ} (hx : bitDecode x = some l) :
    distinct x = true ↔ l.Nodup := by
  rw [decode_list_nat] at hx
  obtain ⟨ps, hp, rfl⟩ := Option.map_eq_some_iff.mp hx
  have canon (qs : List Bits) :
      blocks [] (fun b => [true, b]) (fun z => delimit (if z = some false then [true] else []))
        (qs.map delimit).flatten = bitEncode (qs.map decodeNat) := by
    induction qs with
    | nil => rw [List.map_nil, List.flatten_nil, blocks_nil]; rfl
    | cons q qs ih =>
      change blocks _ _ _ (delimit q ++ (qs.map delimit).flatten) =
        delimit (bitEncode (decodeNat q)) ++ bitEncode (qs.map decodeNat)
      rw [blocks_frame, ih, List.nil_append, ← FrameMap.delimit_append,
        BinaryNatEncoding.bitEncode_nat, ← FramedCNF.normalizeNat_eq_encode_decode]
      by_cases hz : q.getLast? = some false <;> simp [FramedCNF.normalizeNat, hz]
  rw [distinct, blocks_decode_sound hp, canon]
  have inj : Function.Injective (bitEncode (α := ℕ)) :=
    Function.LeftInverse.injective (g := decodeNat) fun n => by
      simp [BinaryNatEncoding.bitEncode_nat]
  generalize ps.map decodeNat = ns
  rw [← List.nodup_map_iff inj]
  change FrameCount.countCheck false ((ns.map bitEncode).map delimit).flatten _ = true ↔ _
  simp only [FrameCount.countCheck, undelimitBlocks_flatten_delimit, List.all_eq_true,
    beq_iff_eq, decide_eq_false_iff_not, List.length_cons, List.length_nil,
    List.nodup_iff_count_eq_one]
  exact forall_congr' fun a => forall_congr' fun ha => by
    have := List.count_pos_iff.mpr ha
    omega

-- Each paired scan validates a column against a function of the input entries and, optionally,
-- checks a predicate on those entries.
private theorem column_iff {α : Type} [BitstringEncoding α] {xs ys c : Bits}
    {as : List α} {bs : List ℕ} (hx : bitDecode xs = some as) (hy : bitDecode ys = some bs)
    (P : Bits → Bits → Bits → Bool) (f : α → ℕ) (R : α → Prop)
    (h : ∀ x y a, bitDecode x = some a → (P c x y = true ↔ f a = decodeNat y ∧ R a)) :
    all2 P c xs ys = true ↔ bs = as.map f ∧ ∀ a ∈ as, R a := by
  classical
  rw [all2_decode (Q := fun a b => decide (f a = b ∧ R a)) hx hy (by
    intro x y a b ha hb
    rw [Bool.eq_iff_iff, h x y a ha, decide_eq_true_eq,
      show decodeNat y = b from Option.some.inj hb])]
  clear hx hy
  induction as generalizing bs with
  | nil => cases bs <;> simp
  | cons a as ih =>
    cases bs with
    | nil => simp
    | cons b bs =>
      simp only [List.length_cons, Nat.succ_inj, List.zip_cons_cons, List.all_cons,
        Bool.and_eq_true, decide_eq_true_eq, List.map_cons, List.cons.injEq,
        List.forall_mem_cons] at ih ⊢
      specialize ih (bs := bs)
      grind

private def jobCheck (k t p : Bits) : Bool :=
  decide (decodeNat p = 1) && decide (decodeNat t < decodeNat k)

private def sourceCheck (_ e j : Bits) : Bool := decide (decodeNat (firstFrame e) = decodeNat j)

private def targetCheck (_ e k : Bits) : Bool :=
  decide (decodeNat (firstFrame (afterFrame e)) = decodeNat k)

private def lagCheck (s e d : Bits) : Bool :=
  let j := firstFrame e
  let k := firstFrame (afterFrame e)
  let l := afterFrame (afterFrame e)
  frameLt j s && frameLt k s &&
    Karp.SSVerify.ssCheck
      (Karp.encodeSS [decodeNat (frameAt j s), decodeNat l] (decodeNat d)) [true, true] &&
    decide (decodeNat d < decodeNat (frameAt k s))

private theorem lagCheck_iff {w : Bits} {s : List ℕ} (hw : bitDecode w = some s)
    (e d : Bits) (a : Edge) (ha : bitDecode e = some a) :
    lagCheck w e d = true ↔ offset s a = decodeNat d ∧ respects s a := by
  obtain ⟨hj, hr⟩ := decode_pair_fields ha
  obtain ⟨hk, hl⟩ := decode_pair_fields hr
  have lookup (p : Bits) (hp : decodeNat p < s.length) :
      decodeNat (frameAt p w) = s.getD (decodeNat p) 0 := by
    rw [List.getD_eq_getElem _ _ hp]
    exact Option.some.inj (frameAt_decode hw hp)
  have hj' : decodeNat (firstFrame e) = a.1 := Option.some.inj hj
  have hk' : decodeNat (firstFrame (afterFrame e)) = a.2.1 := Option.some.inj hk
  have hl' : decodeNat (afterFrame (afterFrame e)) = a.2.2 := Option.some.inj hl
  simp only [lagCheck, frameLt_decode hw, Bool.and_eq_true, decide_eq_true_eq,
    Karp.SSVerify.ssCheck_encode, Karp.SSVerify.pick, List.headD_cons, List.tail_cons,
    ↓reduceIte, List.sum_cons, List.sum_nil, Nat.add_zero, respects, offset, ← hj', ← hk', hl']
  constructor
  · rintro ⟨⟨⟨h₁, h₂⟩, hadd⟩, hlt⟩
    rw [lookup _ h₁] at hadd
    rw [lookup _ h₂] at hlt
    exact ⟨hadd, h₁, h₂, hadd.symm ▸ hlt⟩
  · rintro ⟨hadd, h₁, h₂, hlt⟩
    rw [lookup _ h₁, lookup _ h₂, ← hadd]
    exact ⟨⟨⟨h₁, h₂⟩, rfl⟩, hlt⟩

private def check (x w : Bits) : Bool :=
  let s := firstFrame w
  let a := firstFrame (afterFrame w)
  let b := firstFrame (afterFrame (afterFrame w))
  let d := afterFrame (afterFrame (afterFrame w))
  let es := firstFrame (afterFrame x)
  all2 jobCheck (afterFrame (afterFrame x)) s (firstFrame x) && distinct s &&
    all2 sourceCheck [] es a && distinct a && all2 targetCheck [] es b && distinct b &&
    all2 lagCheck s es d

private theorem check_iff {x w : Bits} {i : ChainsTimeLagsUnitMakespanInstance} {c : Cert}
    (hx : bitDecode x = some i) (hw : bitDecode w = some c) :
    check x w = true ↔ Valid i c.1 ∧ c = columns i c.1 := by
  obtain ⟨s, a, b, d⟩ := c
  obtain ⟨hp, hr⟩ := decode_pair_fields hx
  obtain ⟨he, hk⟩ := decode_pair_fields hr
  obtain ⟨hs, hr'⟩ := decode_pair_fields hw
  obtain ⟨ha, hr''⟩ := decode_pair_fields hr'
  obtain ⟨hb, hd⟩ := decode_pair_fields hr''
  simp only [check, Bool.and_eq_true, distinct_iff hs, distinct_iff ha, distinct_iff hb]
  rw [column_iff hs hp jobCheck (fun _ => 1) (fun t => t < i.2.2) (by
        intro t p u hu
        have ht : decodeNat t = u := Option.some.inj hu
        have hK : decodeNat (afterFrame (afterFrame x)) = i.2.2 := Option.some.inj hk
        rw [jobCheck, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, ht, hK, eq_comm]),
      column_iff he ha sourceCheck Prod.fst (fun _ => True) (by
        intro e j y hy
        have h : decodeNat (firstFrame e) = y.1 := Option.some.inj (decode_pair_fields hy).1
        simp [sourceCheck, h]),
      column_iff he hb targetCheck (fun e => e.2.1) (fun _ => True) (by
        intro e k y hy
        have h : decodeNat (firstFrame (afterFrame e)) = y.2.1 :=
          Option.some.inj (decode_pair_fields (decode_pair_fields hy).2).1
        simp [targetCheck, h]),
      column_iff he hd lagCheck (offset s) (respects s) (lagCheck_iff hs)]
  simp only [Valid, columns, Prod.mk.injEq, List.map_const', true_and]
  grind

/-! ### Polynomial running time, including on malformed pairs -/

private def verify (q : Bits × Bits) : Bool :=
  (bitDecode (α := ChainsTimeLagsUnitMakespanInstance) q.1).isSome &&
    (bitDecode (α := Cert) q.2).isSome && check q.1 q.2

private theorem polyDistinct {xs : Bits → Bits} (h : IsPolyTime xs) :
    IsPolyTime fun v => distinct (xs v) := by
  unfold distinct
  exact (polyPair (h.comp (polyBlocks _ _ _)) (polyConst [true, true])).comp
    (FrameCount.isPolyTime_countCheck false)

-- Supply the two selected operands and the claimed offset in canonical binary to SUBSET-SUM.
private theorem polyLag : IsPolyTime fun v =>
    lagCheck (firstFrame v) (firstFrame (afterFrame v)) (afterFrame (afterFrame v)) := by
  have e := polyAfterFrame.comp polyFirstFrame
  have j := e.comp polyFirstFrame
  have k := (e.comp polyAfterFrame).comp polyFirstFrame
  have l := (e.comp polyAfterFrame).comp polyAfterFrame
  have d := polyAfterFrame.comp polyAfterFrame
  have norm := FramedCNF.NormalizeMachine.isPolyTime_normalizeNat
  have sum := (polyPair (polyPack (d.comp norm) (polyPack
    ((polyFrameAt j polyFirstFrame).comp norm) ((l.comp norm).comp polyDelimit)))
    (polyConst [true, true])).comp Karp.isPolyTime_ssCheck
  have checks := combine Bool.and (combine Bool.and (combine Bool.and
    (polyFrameLt j polyFirstFrame) (polyFrameLt k polyFirstFrame)) sum)
    (polyNatLt d (polyFrameAt k polyFirstFrame))
  simpa only [Function.comp_def, lagCheck, Karp.encodeSS, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, FramedCNF.normalizeNat_eq_encode_decode] using checks

private theorem polyVerify : IsPolyTime verify := by
  have unpack : IsPolyTime unframeBits := polyBlocks _ _ _
  have x := polyFirstFrame.comp unpack
  have w := polyAfterFrame.comp unpack
  have s := w.comp polyFirstFrame
  have rest := w.comp polyAfterFrame
  have a := rest.comp polyFirstFrame
  have b := (rest.comp polyAfterFrame).comp polyFirstFrame
  have d := (rest.comp polyAfterFrame).comp polyAfterFrame
  have es := (x.comp polyAfterFrame).comp polyFirstFrame
  have e := polyAfterFrame.comp polyFirstFrame
  have y := polyAfterFrame.comp polyAfterFrame
  have jobs := polyAll2 (P := jobCheck) (combine Bool.and
    (polyNatEq y (polyConst [true])) (polyNatLt e polyFirstFrame))
    ((x.comp polyAfterFrame).comp polyAfterFrame) s (x.comp polyFirstFrame)
  have sources := polyAll2 (P := sourceCheck) (polyNatEq (e.comp polyFirstFrame) y)
    (polyConst []) es a
  have targets := polyAll2 (P := targetCheck)
    (polyNatEq ((e.comp polyAfterFrame).comp polyFirstFrame) y) (polyConst []) es b
  have lags := polyAll2 (P := lagCheck) polyLag s es d
  have ok := combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (combine Bool.and jobs (polyDistinct s)) sources) (polyDistinct a))
    targets) (polyDistinct b)) lags
  have ns := polyDecodable_list polyDecodable_nat
  have edge : PolyDecodable Edge :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have inst : PolyDecodable ChainsTimeLagsUnitMakespanInstance :=
    polyDecodable_prod ns (polyDecodable_prod (polyDecodable_list edge) polyDecodable_nat)
  have cert : PolyDecodable Cert :=
    polyDecodable_prod ns (polyDecodable_prod ns (polyDecodable_prod ns ns))
  refine polyFromRaw (combine Bool.and (combine Bool.and (inst _ x) (cert _ w)) ok) ?_
  rintro ⟨u, v⟩
  rw [show bitEncode (u, v) = delimit (bitEncode u) ++ bitEncode v from rfl]
  simp only [Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode]
  rfl

/-- **SINGLE-MACHINE MAKESPAN with chains, time lags and unit processing times belongs to NP.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem chainsTimeLagsUnitMakespan_mem_NP :
    chainsTimeLagsUnitMakespanDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 21 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := ChainsTimeLagsUnitMakespanInstance) x with
  | none => simp [chainsTimeLagsUnitMakespanDec, hx, verify]
  | some i =>
    simp only [chainsTimeLagsUnitMakespanDec, hx, decide_eq_true_eq, ← valid_iff]
    constructor
    · rintro ⟨s, hs⟩
      refine ⟨bitEncode (columns i s), by simpa using columns_length hx hs, ?_⟩
      simp only [verify, hx, bitDecode_bitEncode, Option.isSome_some, Bool.true_and]
      exact (check_iff hx (bitDecode_bitEncode (columns i s))).mpr ⟨hs, rfl⟩
    · rintro ⟨w, -, h⟩
      simp only [verify, Bool.and_eq_true] at h
      obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp h.1.2
      exact ⟨c.1, ((check_iff hx hc).mp h.2).1⟩

end MetaMathlibExt.Complexity.NPComplete.ChainsTimeLagsUnitMakespan
