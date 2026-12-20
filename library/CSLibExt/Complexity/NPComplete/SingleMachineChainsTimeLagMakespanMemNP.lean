/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SingleMachineChainsTimeLagMakespanDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameCount
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts

/-!
# `1|chains(l)|Cmax` belongs to NP

A certificate `(T, R, N)` lists a tag and a triple `(s, c, e)` for each job, and a number `N`. For a
feasible schedule, `s` is the start time of the job, `c = s + p_j` its completion time and
`e = c + l` the time at which the lag after it ends. The check `check i C` asks that the instance
is well formed, that there is one triple per job and one tag per triple, that the triple of each
job `j` satisfies `s + p_j = c`, `c + l = e` and `c ≤ K`, that the tags are pairwise distinct, that
of two jobs with different tags one starts no earlier than the other completes, that `N` is at
least the number of triples, and that along each chain each job starts no earlier than the lag
after the job before it ends. Each chain is read with `N` added at both ends, so that the pairs
it checks are exactly the pairs of consecutive entries of the chain that are both below the number
of triples. Times are only added and compared, never enumerated, so the certificate stays short
when `K` is large.

* `check_sound`, `check_complete`: a passing certificate gives a well-formed instance with a
  feasible schedule, whose start times are the first entries of the triples; a well-formed instance
  with a feasible schedule `S` passes the certificate with tags `0, …, n - 1`, the triples
  `(S j, S j + p_j, S j + p_j + l)` and `N = n`, which has at most `24 (|x| + 1)²` bits on a bit
  string `x` that decodes to the instance (`length_certificateOf_le`).
* `verifyWith checkRaw`: the check on bit strings, read on the raw input with the polynomial-time
  loops over frames of `Cslib.Complexity.PolynomialEncoding.FrameLoop` (`polyCheckRaw`,
  `polyVerifyWith`); `checkRaw_eq` relates it to `check`. A sum `a + b = c` is decided by the
  SUBSET-SUM verifier `Cslib.Complexity.Karp.SSVerify.ssCheck` on the numbers `a`, `b` and the
  target `c`, and the distinctness of the tags and of the entries of the chains by the
  frame-multiplicity check `Cslib.Complexity.PolynomialEncoding.FrameCount.countCheck`, after
  each binary payload is put in canonical form by a frame scan
  (`Cslib.Complexity.PolynomialEncoding.StreamScan.blocks`). The entries of all chains are read
  as one list by removing one level of framing
  (`Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits`).
* `singleMachineChainsTimeLagMakespan_mem_NP`: `1|chains(l)|Cmax` belongs to NP.

## Implementation notes

The section of helpers copied from other modules holds the only declarations that copy or closely
adapt private code of other modules: `verifyWith` and `polyVerifyWith`, the private `verify` and
`polyVerify` of `ConjunctiveBooleanQueryMemNP.lean` for any raw check. Other parts follow private
code of other modules without copying it. `checkRaw_eq` and the lemmas before it follow the
`checkRaw_eq` of `ConjunctiveBooleanQueryMemNP.lean`, `polyCheckRaw` its `polyCheckRaw`,
`length_certificateOf_le` its `length_certificateOf_le_of_decode` (the bound on the size of a
decoded number is the argument of its private `size_decodeNat_le`), and the proof of
`singleMachineChainsTimeLagMakespan_mem_NP` that of `conjunctiveBooleanQuery_mem_NP`. `addRaw`
decides a sum with the SUBSET-SUM verifier as the private `polyAddEq` of
`ResourceConstrainedSchedulingMemNP.lean` does, `normRaw` is a frame scan like the private
`normList` of `EnvyFreeAllocation/Membership.lean`, and reading each chain with `N` added at both
ends follows the private `chainRaw_eq` of `ResourceConstrainedSchedulingMemNP.lean`, which reads
its certificate with an empty frame added at both ends.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.SingleMachineChainsTimeLagMakespan

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan (blocks blocks_frame blocks_nil polyAppend
  polyBlocks polyDelimit polyPair unframeBits unframeBits_encode)
open Cslib.Complexity.PolynomialEncoding.FrameCount (countCheck isPolyTime_countCheck)
open Cslib.Complexity.FramedCNF (normalizeNat normalizeNat_eq_encode_decode)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)

/-! ### The check on decoded instances -/

/-- The certificate `(T, R, N)`: a tag per job, a triple `(s, c, e)` per job, and a number `N`. -/
private abbrev Certificate := List ℕ × List (ℕ × ℕ × ℕ) × ℕ

/-- The triple `r = (s, c, e)` of a job with processing time `q`, for the lag `l` and the bound
`K`: `s + q = c`, `c + l = e`, and not `K < c`. -/
private def jobOk (l K : ℕ) (r : ℕ × ℕ × ℕ) (q : ℕ) : Bool :=
  decide (r.1 + q = r.2.1) && decide (r.2.1 + l = r.2.2) && !decide (K < r.2.1)

/-- Two jobs with tags `a`, `b` and triples `r`, `r'`: the tags are equal, or the job of `r'` does
not start before the job of `r` completes, or the job of `r` does not start before the job of `r'`
completes. -/
private def apart (a : ℕ) (r : ℕ × ℕ × ℕ) (b : ℕ) (r' : ℕ × ℕ × ℕ) : Bool :=
  decide (a = b) || !decide (r'.1 < r.2.1) || !decide (r.1 < r'.2.1)

/-- A pair `(a, b)` of entries, against the triples `R`: `a` or `b` is not below the number of
triples, or the job `b`, which starts at the first entry of its triple, does not start before the
lag after the job `a` ends, at the third entry of its triple. -/
private def linkOk (R : List (ℕ × ℕ × ℕ)) (a b : ℕ) : Bool :=
  !decide (a < R.length) || !decide (b < R.length) ||
    !decide ((R.getD b (0, 0, 0)).1 < (R.getD a (0, 0, 0)).2.2)

/-- The check of a certificate `C = (T, R, N)` against a decoded instance `(p, chains, l, K)`. -/
private def check (i : SingleMachineChainsTimeLagMakespanInstance) (C : Certificate) : Bool :=
  decide i.2.1.flatten.Nodup && i.2.1.flatten.all (fun j => decide (j < i.1.length)) &&
    (decide (C.2.1.length = i.1.length) &&
      (C.2.1.zip i.1).all fun q => jobOk i.2.2.1 i.2.2.2 q.1 q.2) &&
    decide C.1.Nodup &&
    (decide (C.1.length = C.2.1.length) && (C.1.zip C.2.1).all fun q =>
      decide (C.1.length = C.2.1.length) &&
        (C.1.zip C.2.1).all fun q' => apart q.1 q.2 q'.1 q'.2) &&
    !decide (C.2.2 < C.2.1.length) &&
    i.2.1.all fun c => decide ((C.2.2 :: c).length = (c ++ [C.2.2]).length) &&
      ((C.2.2 :: c).zip (c ++ [C.2.2])).all fun q => linkOk C.2.1 q.1 q.2

/-! ### Soundness and completeness of the decoded check -/

/-- **Soundness.** A passing certificate gives a well-formed instance with a feasible schedule. -/
private theorem check_sound {i : SingleMachineChainsTimeLagMakespanInstance} {C : Certificate}
    (h : check i C = true) : WellFormed i ∧ SingleMachineChainsTimeLagMakespanFeasible i := by
  obtain ⟨p, chs, l, K⟩ := i
  obtain ⟨T, R, N⟩ := C
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hnd, hrange⟩, hRp, hjob⟩, hT⟩, hTR, hpair⟩, -⟩, hchain⟩ := h
  have key : ∀ j < p.length, (R.getD j (0, 0, 0)).1 + pt (p, chs, l, K) j =
      (R.getD j (0, 0, 0)).2.1 ∧ (R.getD j (0, 0, 0)).2.1 + l = (R.getD j (0, 0, 0)).2.2 ∧
      (R.getD j (0, 0, 0)).2.1 ≤ K := by
    intro j hj
    have hjR : j < R.length := hRp ▸ hj
    have h := hjob _ (List.getElem_mem (show j < (R.zip p).length by simp; omega))
    rw [List.getElem_zip] at h
    simp only [jobOk, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      decide_eq_false_iff_not, Nat.not_lt] at h
    rw [List.getD_eq_getElem _ _ hjR, pt, List.getD_eq_getElem _ _ hj]
    exact ⟨h.1.1, h.1.2, h.2⟩
  refine ⟨⟨hnd, hrange⟩, fun j => (R.getD j (0, 0, 0)).1, fun j hj => ?_,
    fun a ha b hb hab => ?_, fun c hc k hk => ?_⟩ <;> dsimp only at *
  · have := key j hj
    omega
  · have haR : a < R.length := hRp ▸ ha
    have hbR : b < R.length := hRp ▸ hb
    have hm : ∀ m (hmR : m < R.length), (T.zip R)[m]'(by simp; omega) ∈ T.zip R :=
      fun m _ => List.getElem_mem _
    have h := (hpair _ (hm a haR)).2 _ (hm b hbR)
    rw [List.getElem_zip, List.getElem_zip] at h
    have htab : T[a]'(by omega) ≠ T[b]'(by omega) := fun he => hab (hT.getElem_inj_iff.mp he)
    simp only [apart, Bool.or_eq_true, decide_eq_true_eq, htab, false_or, Bool.not_eq_true',
      decide_eq_false_iff_not, Nat.not_lt] at h
    have ka := key a ha
    have kb := key b hb
    rw [List.getD_eq_getElem _ _ haR] at ka ⊢
    rw [List.getD_eq_getElem _ _ hbR] at kb ⊢
    omega
  · obtain ⟨-, hlink⟩ := hchain c hc
    have hk' : k < c.length := by omega
    have h := hlink _ (List.getElem_mem (show k + 1 < ((N :: c).zip (c ++ [N])).length by
      simp; omega))
    rw [List.getElem_zip, List.getElem_cons_succ, List.getElem_append_left hk] at h
    have hmem : ∀ m (hmc : m < c.length), c[m] < R.length := fun m hmc =>
      hRp ▸ hrange _ (List.mem_flatten.mpr ⟨c, hc, List.getElem_mem hmc⟩)
    simp only [linkOk, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_lt,
      hmem k hk', hmem (k + 1) hk, not_true_eq_false, false_or] at h
    have kk := key _ (hRp ▸ hmem k hk')
    rw [List.getD_eq_getElem _ _ hk', List.getD_eq_getElem _ _ hk]
    omega

/-- The certificate of start times `S`: tags `0, …, n - 1`, the triples
`(S j, S j + p_j, S j + p_j + l)`, and `N = n`. -/
private def certificateOf (i : SingleMachineChainsTimeLagMakespanInstance) (S : ℕ → ℕ) :
    Certificate :=
  (List.range i.1.length,
    (List.range i.1.length).map fun j => (S j, S j + pt i j, S j + pt i j + i.2.2.1), i.1.length)

/-- **Completeness.** A well-formed instance with a feasible schedule `S` passes the certificate
of `S`. -/
private theorem check_complete {i : SingleMachineChainsTimeLagMakespanInstance} (hw : WellFormed i)
    {S : ℕ → ℕ} (hK : ∀ j < i.1.length, S j + pt i j ≤ i.2.2.2)
    (hsep : ∀ a < i.1.length, ∀ b < i.1.length, a ≠ b →
      S a + pt i a ≤ S b ∨ S b + pt i b ≤ S a)
    (hlag : ∀ c ∈ i.2.1, ∀ k, k + 1 < c.length →
      S (c.getD k 0) + pt i (c.getD k 0) + i.2.2.1 ≤ S (c.getD (k + 1) 0)) :
    check i (certificateOf i S) = true := by
  obtain ⟨p, chs, l, K⟩ := i
  obtain ⟨hnd, hrange⟩ := hw
  have hR : ∀ j < p.length, ((List.range p.length).map fun j =>
      (S j, S j + pt (p, chs, l, K) j, S j + pt (p, chs, l, K) j + l)).getD j (0, 0, 0) =
        (S j, S j + pt (p, chs, l, K) j, S j + pt (p, chs, l, K) j + l) := by
    intro j hj
    rw [List.getD_eq_getElem _ _ (by simpa using hj)]
    simp
  simp only [check, certificateOf, Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨⟨decide_eq_true hnd, ?_⟩, decide_eq_true (by simp), ?_⟩,
    decide_eq_true List.nodup_range⟩, decide_eq_true (by simp), ?_⟩, by simp⟩, ?_⟩
  · exact List.all_eq_true.mpr fun j hj => decide_eq_true (hrange j hj)
  · refine List.all_eq_true.mpr fun q hq => ?_
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hq
    simp only [List.length_zip, List.length_map, List.length_range, Nat.min_self] at hk
    have hpk : pt (p, chs, l, K) k = p[k] := List.getD_eq_getElem _ _ hk
    simp only [List.getElem_zip, List.getElem_map, List.getElem_range, jobOk, ← hpk,
      Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not,
      Nat.not_lt]
    simpa using hK k hk
  · refine List.all_eq_true.mpr fun q hq => Bool.and_eq_true _ _ ▸
      ⟨decide_eq_true (by simp), List.all_eq_true.mpr fun q' hq' => ?_⟩
    obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem hq
    obtain ⟨b, hb, rfl⟩ := List.getElem_of_mem hq'
    simp only [List.length_zip, List.length_map, List.length_range, Nat.min_self] at ha hb
    simp only [List.getElem_zip, List.getElem_map, List.getElem_range, apart, Bool.or_eq_true,
      decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_lt]
    by_cases hab : a = b
    · exact Or.inl (Or.inl hab)
    · rcases hsep a ha b hb hab with h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
  · refine List.all_eq_true.mpr fun c hc => Bool.and_eq_true _ _ ▸
      ⟨decide_eq_true (by simp), List.all_eq_true.mpr fun q hq => ?_⟩
    obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hq
    simp only [List.length_zip, List.length_cons, List.length_append] at hm
    simp only [List.getElem_zip, linkOk, List.length_map, List.length_range, Bool.or_eq_true,
      Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_lt]
    cases m with
    | zero => exact Or.inl (Or.inl (by simp))
    | succ k =>
      rw [List.getElem_cons_succ]
      by_cases hk : k + 1 < c.length
      · rw [List.getElem_append_left hk]
        have hmem : ∀ m (hmc : m < c.length), c[m] < p.length := fun m hmc =>
          hrange _ (List.mem_flatten.mpr ⟨c, hc, List.getElem_mem hmc⟩)
        right
        rw [hR _ (hmem k (by omega)), hR _ (hmem (k + 1) hk)]
        have h := hlag c hc k hk
        rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ hk] at h
        exact h
      · rw [List.getElem_append_right (by omega)]
        exact Or.inl (Or.inr (by simp))

/-! ### Helpers copied from other modules

Each declaration of this section copies or closely adapts private code of another module, as its
note says. -/

/-- **The verifier for a raw check `c`.** The instance and the certificate decode, and `c` passes on
the raw instance and certificate. Adapted from the private `verify` of
`ConjunctiveBooleanQueryMemNP.lean`, for any raw check `c`. -/
private def verifyWith (c : List Bool → List Bool → Bool) (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := SingleMachineChainsTimeLagMakespanInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && c q.1 q.2

/-- `verifyWith c` is polynomial-time when `c` is polynomial-time on polynomial-time arguments.
Adapted from the private `polyVerify` of `ConjunctiveBooleanQueryMemNP.lean`, for any raw check
`c`. -/
private theorem polyVerifyWith {c : List Bool → List Bool → Bool}
    (hc : ∀ {X W : List Bool → List Bool}, IsPolyTime X → IsPolyTime W →
      IsPolyTime fun s => c (X s) (W s)) : IsPolyTime (verifyWith c) := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hinst : PolyDecodable SingleMachineChainsTimeLagMakespanInstance :=
    polyDecodable_prod (polyDecodable_list polyDecodable_nat)
      (polyDecodable_prod (polyDecodable_list (polyDecodable_list polyDecodable_nat))
        (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
  have hcert : PolyDecodable Certificate :=
    polyDecodable_prod (polyDecodable_list polyDecodable_nat)
      (polyDecodable_prod (polyDecodable_list (polyDecodable_prod polyDecodable_nat
        (polyDecodable_prod polyDecodable_nat polyDecodable_nat))) polyDecodable_nat)
  have h := combine Bool.and (combine Bool.and (hinst _ hX) (hcert _ hW)) (hc hX hW)
  refine polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode,
    verifyWith]

/-! ### The check on raw bit strings -/

-- The fields `a`, `b` and `c` of a raw triple `delimit a ++ (delimit b ++ c)`.
local notation "fst₃ " x:max => firstFrame x
local notation "snd₃ " x:max => firstFrame (afterFrame x)
local notation "thd₃ " x:max => afterFrame (afterFrame x)

-- Each frame `delimit p` becomes `delimit (normalizeNat p)`: the scan writes `true` before each
-- payload bit and, after a last payload bit `false`, also the payload bit `true`.
private def normRaw : List Bool → List Bool :=
  blocks [] (fun b => [true, b]) fun | some false => [true, true, false] | _ => [false]

/-- `a + b = c` for the values of the payloads `a`, `b` and `c`, decided by the SUBSET-SUM verifier
on the numbers `a`, `b` and the target `c`, with both numbers selected. -/
private def addRaw (a b c : List Bool) : Bool :=
  Karp.SSVerify.ssCheck (normRaw (delimit c ++ (delimit a ++ delimit b))) [true, true]

/-- `jobOk` on a raw triple `r` and a raw processing time `q`, read on a raw pair `c` of the lag
and the bound. -/
private def jobRaw (c r q : List Bool) : Bool :=
  addRaw (fst₃ r) q (snd₃ r) && addRaw (snd₃ r) (fst₃ c) (thd₃ r) &&
    !decide (decodeNat (afterFrame c) < decodeNat (snd₃ r))

/-- `apart` on a raw tag `b` and a raw triple `r'`, against the raw tag and triple read on
`delimit a ++ r`. -/
private def apartRaw (c b r' : List Bool) : Bool :=
  decide (decodeNat (fst₃ c) = decodeNat b) ||
    !decide (decodeNat (fst₃ r') < decodeNat (snd₃ (afterFrame c))) ||
    !decide (decodeNat (snd₃ c) < decodeNat (snd₃ r'))

/-- `linkOk` on raw entries `a` and `b`, against the raw triples `R`. -/
private def linkRaw (R a b : List Bool) : Bool :=
  !frameLt a R || !frameLt b R ||
    !decide (decodeNat (fst₃ (frameAt b R)) < decodeNat (thd₃ (frameAt a R)))

/-- The links of a raw chain `ch`, with `N` added at both ends, against the raw certificate
`w = delimit T ++ (delimit R ++ N)`. -/
private def chainRaw (w ch : List Bool) : Bool :=
  all2 linkRaw (snd₃ w) (delimit (thd₃ w) ++ ch) (ch ++ delimit (thd₃ w))

/-- The check on a raw instance `x` and a raw certificate `w`. -/
private def checkRaw (x w : List Bool) : Bool :=
  countCheck false (normRaw (unframeBits (snd₃ x))) [true, true] &&
    allF (fun P j => frameLt j P) (fst₃ x) (unframeBits (snd₃ x)) &&
    all2 jobRaw (thd₃ x) (snd₃ w) (fst₃ x) && countCheck false (normRaw (fst₃ w)) [true, true] &&
    all2 (fun c a r => all2 apartRaw (delimit a ++ r) (fst₃ c) (snd₃ c)) w (fst₃ w) (snd₃ w) &&
    !frameLt (thd₃ w) (snd₃ w) && allF chainRaw w (snd₃ x)

/-! ### The raw check reads the decoded instance -/

private theorem normRaw_cons (p r : List Bool) :
    normRaw (delimit p ++ r) = delimit (normalizeNat p) ++ normRaw r := by
  rw [normRaw, blocks_frame, List.nil_append, ← normRaw]
  congr 1
  cases h : p.getLast? with
  | none =>
    simp only [normalizeNat, h, reduceCtorEq, ↓reduceIte]
    conv_rhs => rw [← List.append_nil p, FrameMap.delimit_append]
    rfl
  | some b =>
    cases b with
    | false =>
      simp only [normalizeNat, h, ↓reduceIte, FrameMap.delimit_append]
      rfl
    | true =>
      simp only [normalizeNat, h, Option.some.injEq, Bool.true_eq_false, ↓reduceIte]
      conv_rhs => rw [← List.append_nil p, FrameMap.delimit_append]
      rfl

-- On a raw list that decodes to a list of naturals, `normRaw` gives the canonical encoding.
private theorem normRaw_eq {X : List Bool} {xs : List ℕ} (h : bitDecode X = some xs) :
    normRaw X = bitEncode xs := by
  rw [decode_list_nat] at h
  obtain ⟨bs, hb, rfl⟩ := Option.map_eq_some_iff.mp h
  rw [blocks_decode_sound hb, encode_decoded_nat_blocks]
  clear h hb
  induction bs with
  | nil => exact blocks_nil _ _ _
  | cons p bs ih => simp only [List.map_cons, List.flatten_cons, normRaw_cons, ih]

-- On a raw list that decodes to a list of naturals, the multiplicity check of the normalized
-- frames is the distinctness of the list: a frame occurs at least twice exactly when the frame
-- repeated twice is a sublist.
private theorem countNorm_eq {X : List Bool} {xs : List ℕ} (h : bitDecode X = some xs) :
    countCheck false (normRaw X) [true, true] = decide xs.Nodup := by
  have hinj : Function.Injective (bitEncode : ℕ → List Bool) :=
    Computability.encodingNatBool.encode_injective
  rw [normRaw_eq h, Bool.eq_iff_iff, decide_eq_true_iff, ← List.nodup_map_iff hinj,
    List.nodup_iff_sublist]
  change countCheck false ((xs.map bitEncode).map delimit).flatten [true, true] = true ↔ _
  generalize xs.map bitEncode = ss
  simp only [countCheck, undelimitBlocks_flatten_delimit, List.all_eq_true, beq_iff_eq,
    decide_eq_false_iff_not, List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd,
    ← List.replicate_sublist_iff, List.replicate_succ, List.replicate_zero]
  exact ⟨fun hs a hsub => hs a (hsub.subset List.mem_cons_self) hsub, fun hs s _ => hs s⟩

-- Two raw lists of naturals, one after the other, decode to the two lists one after the other.
private theorem decode_append {X Y : List Bool} {xs ys : List ℕ} (hX : bitDecode X = some xs)
    (hY : bitDecode Y = some ys) : bitDecode (X ++ Y) = some (xs ++ ys) := by
  rw [decode_list_nat] at hX hY ⊢
  obtain ⟨bs, hb, rfl⟩ := Option.map_eq_some_iff.mp hX
  obtain ⟨cs, hc, rfl⟩ := Option.map_eq_some_iff.mp hY
  rw [blocks_decode_sound hb, blocks_decode_sound hc, ← List.flatten_append, ← List.map_append,
    undelimitBlocks_flatten_delimit, Option.map_some, List.map_append]

-- Removing one level of framing from a raw list of lists of naturals gives a raw list that decodes
-- to the concatenation of the lists.
private theorem decode_unframeBits {X : List Bool} {xss : List (List ℕ)}
    (h : bitDecode X = some xss) : bitDecode (α := List ℕ) (unframeBits X) = some xss.flatten := by
  change (undelimitBlocks X).bind (List.mapM bitDecode) = some xss at h
  obtain ⟨cs, hc, hm⟩ := Option.bind_eq_some_iff.mp h
  rw [blocks_decode_sound hc]
  have hf := List.mapM_eq_some_iff_forall₂.mp hm
  clear h hc hm
  induction hf with
  | nil =>
    rw [List.map_nil, List.flatten_nil, unframeBits, blocks_nil]
    rfl
  | @cons c xs cs xss' hcx _ ih =>
    simp only [List.map_cons, List.flatten_cons]
    rw [unframeBits, blocks_frame, ← unframeBits]
    simp only [List.nil_append, List.append_nil, List.flatMap_singleton']
    exact decode_append hcx ih

private theorem addRaw_eq (a b c : List Bool) :
    addRaw a b c = decide (decodeNat a + decodeNat b = decodeNat c) := by
  have hd : bitDecode (α := List ℕ) (delimit c ++ (delimit a ++ delimit b)) =
      some [decodeNat c, decodeNat a, decodeNat b] := by
    rw [← List.append_nil (delimit b)]
    simp only [decode_list_delimit]
    rfl
  have he : bitEncode [decodeNat c, decodeNat a, decodeNat b] =
      Karp.encodeSS [decodeNat a, decodeNat b] (decodeNat c) := rfl
  rw [addRaw, normRaw_eq hd, he, Bool.eq_iff_iff, Karp.SSVerify.ssCheck_encode, decide_eq_true_iff]
  simp [Karp.SSVerify.pick]

private theorem jobRaw_eq {c r q : List Bool} {l K : ℕ} {t : ℕ × ℕ × ℕ} {v : ℕ}
    (hc : bitDecode c = some (l, K)) (hr : bitDecode r = some t)
    (hq : bitDecode (α := ℕ) q = some v) : jobRaw c r q = jobOk l K t v := by
  obtain ⟨s, d, e⟩ := t
  obtain ⟨hl, hK⟩ := decode_pair_fields hc
  obtain ⟨hs, hde⟩ := decode_pair_fields hr
  obtain ⟨hd, he⟩ := decode_pair_fields hde
  have el : decodeNat (fst₃ c) = l := Option.some.inj hl
  have eK : decodeNat (afterFrame c) = K := Option.some.inj hK
  have es : decodeNat (fst₃ r) = s := Option.some.inj hs
  have ed : decodeNat (snd₃ r) = d := Option.some.inj hd
  have ee : decodeNat (thd₃ r) = e := Option.some.inj he
  have ev : decodeNat q = v := Option.some.inj hq
  simp only [jobRaw, jobOk, addRaw_eq, el, eK, es, ed, ee, ev]

private theorem apartRaw_eq {a r b r' : List Bool} {α β : ℕ} {t t' : ℕ × ℕ × ℕ}
    (ha : bitDecode (α := ℕ) a = some α) (hr : bitDecode r = some t)
    (hb : bitDecode (α := ℕ) b = some β) (hr' : bitDecode r' = some t') :
    apartRaw (delimit a ++ r) b r' = apart α t β t' := by
  obtain ⟨s, d, e⟩ := t
  obtain ⟨s', d', e'⟩ := t'
  obtain ⟨hs, hde⟩ := decode_pair_fields hr
  obtain ⟨hd, -⟩ := decode_pair_fields hde
  obtain ⟨hs', hde'⟩ := decode_pair_fields hr'
  obtain ⟨hd', -⟩ := decode_pair_fields hde'
  have ea : decodeNat a = α := Option.some.inj ha
  have eb : decodeNat b = β := Option.some.inj hb
  have es : decodeNat (fst₃ r) = s := Option.some.inj hs
  have ed : decodeNat (snd₃ r) = d := Option.some.inj hd
  have es' : decodeNat (fst₃ r') = s' := Option.some.inj hs'
  have ed' : decodeNat (snd₃ r') = d' := Option.some.inj hd'
  simp only [apartRaw, apart, firstFrame_delimit, afterFrame_delimit, ea, eb, es, ed, es', ed']

private theorem linkRaw_eq {R a b : List Bool} {rs : List (ℕ × ℕ × ℕ)} {α β : ℕ}
    (hR : bitDecode R = some rs) (ha : bitDecode (α := ℕ) a = some α)
    (hb : bitDecode (α := ℕ) b = some β) : linkRaw R a b = linkOk rs α β := by
  have ea : decodeNat a = α := Option.some.inj ha
  have eb : decodeNat b = β := Option.some.inj hb
  simp only [linkRaw, linkOk, frameLt_decode hR, ea, eb]
  by_cases hα : α < rs.length
  · by_cases hβ : β < rs.length
    · have hA := frameAt_decode hR (j := a) (by rw [ea]; exact hα)
      have hB := frameAt_decode hR (j := b) (by rw [eb]; exact hβ)
      simp only [ea, eb] at hA hB
      obtain ⟨-, hA'⟩ := decode_pair_fields (b := (rs[α].2.1, rs[α].2.2)) hA
      obtain ⟨-, hA''⟩ := decode_pair_fields hA'
      obtain ⟨hB', -⟩ := decode_pair_fields (b := (rs[β].2.1, rs[β].2.2)) hB
      have e₁ : decodeNat (thd₃ (frameAt a R)) = rs[α].2.2 := Option.some.inj hA''
      have e₂ : decodeNat (fst₃ (frameAt b R)) = rs[β].1 := Option.some.inj hB'
      rw [e₁, e₂, List.getD_eq_getElem _ _ hα, List.getD_eq_getElem _ _ hβ]
    · simp [hβ]
  · simp [hα]

private theorem chainRaw_eq {w ch : List Bool} {C : Certificate} {c : List ℕ}
    (hw : bitDecode w = some C) (hch : bitDecode ch = some c) :
    chainRaw w ch = (decide ((C.2.2 :: c).length = (c ++ [C.2.2]).length) &&
      ((C.2.2 :: c).zip (c ++ [C.2.2])).all fun q => linkOk C.2.1 q.1 q.2) := by
  obtain ⟨T, R, N⟩ := C
  obtain ⟨-, hRN⟩ := decode_pair_fields hw
  obtain ⟨hR, hN⟩ := decode_pair_fields hRN
  have hl : bitDecode (α := List ℕ) (delimit (thd₃ w) ++ ch) = some (N :: c) := by
    rw [decode_list_delimit, hN, hch]
    rfl
  have hN' : bitDecode (α := List ℕ) (delimit (thd₃ w)) = some [N] := by
    rw [← List.append_nil (delimit _), decode_list_delimit, hN]
    rfl
  rw [chainRaw, all2_decode hl (decode_append hch hN') fun a b α β ha hb => linkRaw_eq hR ha hb]

/-- On a decoded instance and certificate, the raw check is the check. -/
private theorem checkRaw_eq {x w : List Bool} {i : SingleMachineChainsTimeLagMakespanInstance}
    {C : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some C) :
    checkRaw x w = check i C := by
  obtain ⟨p, chs, l, K⟩ := i
  obtain ⟨T, R, N⟩ := C
  obtain ⟨hP, hx₁⟩ := decode_pair_fields hx
  obtain ⟨hCH, hLK⟩ := decode_pair_fields hx₁
  obtain ⟨hT, hRN⟩ := decode_pair_fields hw
  obtain ⟨hR, hN⟩ := decode_pair_fields hRN
  have hF := decode_unframeBits hCH
  have eN : decodeNat (thd₃ w) = N := Option.some.inj hN
  rw [checkRaw, check, countNorm_eq hF, countNorm_eq hT,
    allF_decode (Q := fun j => decide (j < p.length)) hF fun b v hb => by
      rw [frameLt_decode hP, show decodeNat b = v from Option.some.inj hb],
    all2_decode hR hP fun r q t v hr hq => jobRaw_eq hLK hr hq,
    all2_decode hT hR fun a r α t ha hr => by
      rw [all2_decode hT hR fun b r' β t' hb hr' => apartRaw_eq ha hr hb hr'],
    frameLt_decode hR, eN, allF_decode hCH fun ch c hch => chainRaw_eq hw hch]

/-! ### The verifier is polynomial-time -/

/-- `checkRaw` is polynomial-time on polynomial-time arguments. Follows the private
`polyCheckRaw` of `ConjunctiveBooleanQueryMemNP.lean`. -/
private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hN : IsPolyTime normRaw := polyBlocks _ _ _
  have hU : IsPolyTime unframeBits := polyBlocks _ _ _
  have hAdd : ∀ {a b c : List Bool → List Bool}, IsPolyTime a → IsPolyTime b → IsPolyTime c →
      IsPolyTime fun s => addRaw (a s) (b s) (c s) := fun ha hb hc =>
    (polyPair ((polyPack hc (polyPack ha (hb.comp polyDelimit))).comp hN)
      (polyConst [true, true])).comp Karp.isPolyTime_ssCheck
  have hCount : ∀ {f : List Bool → List Bool}, IsPolyTime f →
      IsPolyTime fun s => countCheck false (normRaw (f s)) [true, true] := fun hf =>
    (polyPair (hf.comp hN) (polyConst [true, true])).comp (isPolyTime_countCheck false)
  have hJob : IsPolyTime fun s => jobRaw (fst₃ s) (snd₃ s) (thd₃ s) := by
    have hr := hA.comp hF
    exact combine Bool.and (combine Bool.and
      (hAdd (hr.comp hF) (hA.comp hA) ((hr.comp hA).comp hF))
      (hAdd ((hr.comp hA).comp hF) (hF.comp hF) ((hr.comp hA).comp hA)))
      (polyNotB (polyNatLt (hF.comp hA) ((hr.comp hA).comp hF)))
  have hApart : IsPolyTime fun s => apartRaw (fst₃ s) (snd₃ s) (thd₃ s) := by
    have hr' := hA.comp hA
    exact combine Bool.or (combine Bool.or (polyNatEq (hF.comp hF) (hA.comp hF))
      (polyNotB (polyNatLt (hr'.comp hF) (((hF.comp hA).comp hA).comp hF))))
      (polyNotB (polyNatLt ((hF.comp hA).comp hF) ((hr'.comp hA).comp hF)))
  have hPairs : IsPolyTime fun s =>
      all2 apartRaw (delimit (snd₃ s) ++ thd₃ s) (fst₃ (fst₃ s)) (snd₃ (fst₃ s)) :=
    polyAll2 hApart (polyPack (hA.comp hF) (hA.comp hA)) (hF.comp hF) ((hF.comp hA).comp hF)
  have hLink : IsPolyTime fun s => linkRaw (fst₃ s) (snd₃ s) (thd₃ s) := by
    have hfa := polyFrameAt (hA.comp hF) hF
    have hfb := polyFrameAt (hA.comp hA) hF
    exact combine Bool.or (combine Bool.or (polyNotB (polyFrameLt (hA.comp hF) hF))
      (polyNotB (polyFrameLt (hA.comp hA) hF)))
      (polyNotB (polyNatLt (hfb.comp hF) ((hfa.comp hA).comp hA)))
  have hChain : IsPolyTime fun s => chainRaw (fst₃ s) (afterFrame s) := by
    have hn := (hF.comp hA).comp hA
    exact polyAll2 hLink ((hF.comp hA).comp hF) (polyPack hn hA)
      (polyAppend hA (hn.comp polyDelimit))
  have hP := hX.comp hF
  have hCH := (hX.comp hA).comp hF
  have hLK := (hX.comp hA).comp hA
  have hT := hW.comp hF
  have hR := (hW.comp hA).comp hF
  have hNN := (hW.comp hA).comp hA
  have c₁ := hCount (hCH.comp hU)
  have c₂ := polyAllF (P := fun P j => frameLt j P) (polyFrameLt hA hF) hP (hCH.comp hU)
  have c₃ := polyAll2 hJob hLK hR hP
  have c₄ := hCount hT
  have c₅ := polyAll2
    (P := fun c a r => all2 apartRaw (delimit a ++ r) (fst₃ c) (snd₃ c))
    hPairs hW hT hR
  have c₆ := polyNotB (polyFrameLt hNN hR)
  have c₇ := polyAllF hChain hW hCH
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (combine Bool.and c₁ c₂) c₃) c₄) c₅) c₆) c₇

/-! ### The certificate is short -/

/-- **The certificate is short.** On a bit string `x` that decodes to an instance, the certificate
of start times `S` under which every job completes by `K` has at most `24 (|x| + 1)²` bits. -/
private theorem length_certificateOf_le {x : List Bool}
    {i : SingleMachineChainsTimeLagMakespanInstance} (hx : bitDecode x = some i) {S : ℕ → ℕ}
    (hK : ∀ j < i.1.length, S j + pt i j ≤ i.2.2.2) :
    (bitEncode (certificateOf i S)).length ≤ 24 * (x.length + 1) ^ 2 := by
  obtain ⟨p, chs, l, K⟩ := i
  obtain ⟨Pp, r₁, rfl, hPp, hr₁⟩ := decoded_pair_parts hx
  obtain ⟨Cp, r₂, rfl, -, hr₂⟩ := decoded_pair_parts hr₁
  obtain ⟨Lp, Kp, rfl, hLp, hKp⟩ := decoded_pair_parts hr₂
  have hn : p.length ≤ Pp.length := decoded_list_length_le hPp
  have hsize : ∀ {q : List Bool} {v : ℕ}, bitDecode (α := ℕ) q = some v → v < 2 ^ (q.length + 1) :=
    fun {q v} hq => by
      rw [← Nat.size_le, ← (Option.some.inj hq : decodeNat q = v),
        ← BinaryNatEncoding.length_encodeNat, ← normalizeNat_eq_encode_decode]
      exact Cslib.Complexity.FramedCNF.length_normalizeNat_le q
  have hK' := hsize hKp
  have hl' := hsize hLp
  set Y := Kp.length + Lp.length + 1
  set Z := Y + 1
  have hZ : K + l < 2 ^ Z := by
    have h₁ : 2 ^ (Kp.length + 1) ≤ 2 ^ Y := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h₂ : 2 ^ (Lp.length + 1) ≤ 2 ^ Y := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [pow_succ]
    omega
  have hrec : ∀ j ∈ List.range p.length, 2 * (bitEncode
      (S j, S j + pt (p, chs, l, K) j, S j + pt (p, chs, l, K) j + l)).length + 1 ≤ 10 * Z + 5 := by
    intro j hj
    have hj' := hK j (List.mem_range.mp hj)
    have hs : ∀ v ≤ K + l, v.size ≤ Z := fun v hv => Nat.size_le.mpr (by omega)
    have e₁ := hs (S j) (by simp only at hj'; omega)
    have e₂ := hs (S j + pt (p, chs, l, K) j) (by simp only at hj'; omega)
    have e₃ := hs (S j + pt (p, chs, l, K) j + l) (by simp only at hj'; omega)
    change 2 * (delimit (bitEncode (S j)) ++ (delimit (bitEncode (S j + pt (p, chs, l, K) j)) ++
      bitEncode (S j + pt (p, chs, l, K) j + l))).length + 1 ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
    omega
  have hR : (bitEncode ((List.range p.length).map fun j =>
      (S j, S j + pt (p, chs, l, K) j, S j + pt (p, chs, l, K) j + l))).length ≤
        p.length * (10 * Z + 5) := by
    have hlen : ∀ R : List (ℕ × ℕ × ℕ),
        (bitEncode R).length = ((R.map bitEncode).map delimit).flatten.length := fun _ => rfl
    rw [hlen, List.length_flatten, List.map_map, List.map_map, List.map_map]
    refine (List.sum_le_length_nsmul _ (10 * Z + 5) fun v hv => ?_).trans (by simp)
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv
    simpa using hrec j hj
  have hT : (bitEncode (List.range p.length)).length ≤ p.length * (2 * p.length + 1) :=
    bounded_nat_list_encode_length_le _ _ (by simp) fun a ha => List.mem_range.mp ha
  have hN : p.length.size ≤ p.length := Nat.size_le.mpr Nat.lt_two_pow_self
  change (delimit (bitEncode (List.range p.length)) ++ (delimit (bitEncode
    ((List.range p.length).map fun j =>
      (S j, S j + pt (p, chs, l, K) j, S j + pt (p, chs, l, K) j + l))) ++
    bitEncode p.length)).length ≤ _
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
  set X := 2 * Pp.length + 1 + (2 * Cp.length + 1 + (2 * Lp.length + 1 + Kp.length))
  have hnX : p.length ≤ X := by omega
  have hZX : Z ≤ X := by omega
  have h₁ : p.length * (2 * p.length + 1) ≤ X * (2 * X + 1) :=
    Nat.mul_le_mul hnX (by omega)
  have h₂ : p.length * (10 * Z + 5) ≤ X * (10 * X + 5) := Nat.mul_le_mul hnX (by omega)
  nlinarith

/-- **`1|chains(l)|Cmax` belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem singleMachineChainsTimeLagMakespan_mem_NP :
    singleMachineChainsTimeLagMakespanDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 24 * (Polynomial.X + 1) ^ 2, verifyWith checkRaw,
    polyVerifyWith polyCheckRaw, fun x => ?_⟩
  cases hx : bitDecode (α := SingleMachineChainsTimeLagMakespanInstance) x with
  | none => simp [singleMachineChainsTimeLagMakespanDec, verifyWith, hx]
  | some i =>
    simp only [singleMachineChainsTimeLagMakespanDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, S, hK, hsep, hlag⟩
      refine ⟨bitEncode (certificateOf i S), ?_, ?_⟩
      · simpa using length_certificateOf_le hx hK
      · simp only [verifyWith, hx, bitDecode_bitEncode, Option.isSome_some, Bool.true_and,
          checkRaw_eq hx (bitDecode_bitEncode _)]
        exact check_complete hw hK hsep hlag
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verifyWith, hw] at hv
      | some C =>
        simp only [verifyWith, hx, hw, Option.isSome_some, Bool.true_and, checkRaw_eq hx hw] at hv
        exact check_sound hv

end MetaMathlibExt.Complexity.NPComplete.SingleMachineChainsTimeLagMakespan
