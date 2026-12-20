/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.WeakPartitionBoundedCoefficientsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.PartitionSizes
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# WEAK PARTITION with coefficients bounded by a fixed K belongs to NP

Fix a natural number `K`. A certificate for an instance with sizes `a₀, …, aₙ₋₁` holds a target
`T` in binary, the sizes again in canonical binary, and one record per size, the record of `aⱼ`
being a sign bit `sⱼ` followed by bits `bⱼ₀, bⱼ₁, …` (missing bits count as unset). It stands for
the coefficient vector with `xⱼ = cⱼ` when `sⱼ` is set and `xⱼ = -cⱼ` otherwise, where `cⱼ` is
the number of `k < K` with `bⱼₖ` set, so that `|xⱼ| ≤ K`.

The verifier adds and multiplies no numbers itself. It checks that every size is positive, that
the certificate's sizes have the values of the instance's, that there is one record per size and
that `T > 0`, and it runs the SUBSET-SUM verifier (`Cslib.Complexity.Karp.SSVerify.ssCheck`)
twice on the instance with target `T` whose numbers are `K` copies of the certificate's sizes,
`a₀, …, aₙ₋₁, a₀, …`: in copy `k`, the positive mask selects `aⱼ` when `sⱼ` and `bⱼₖ` are set,
and the negative mask selects `aⱼ` when `bⱼₖ` is set and `sⱼ` is not. The SUBSET-SUM verifier
reads only canonical binary, which is why the certificate repeats the sizes: the instance may
write them with trailing zeros. If both masked sums equal `T`, then `∑ⱼ xⱼ aⱼ = T - T = 0`, and
`T > 0` makes some `xⱼ` positive. Conversely, a vector `x` of a yes-instance gives a certificate:
`T` is the sum of the positive terms `xⱼ aⱼ`, and the record of `aⱼ` is the sign of `xⱼ` followed
by `|xⱼ|` set bits.

* `weakPartitionBoundedCoefficientsDec_mem_NP`: the problem belongs to NP for every natural
  number `K`.
* `weakPartitionBoundedCoefficients_mem_NP`: the problem belongs to NP for every positive
  integer `K`.

## Implementation notes

`polyVerify`, in the section of copied helpers, is adapted from the private `polyVerify` of
`CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`. The case split of `complete` and
the assembly of `weakPartitionBoundedCoefficientsDec_mem_NP` follow `complete` and
`kAnonymity_mem_NP` of `CSLibExt.Complexity.NPComplete.KAnonymityMemNP`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.WeakPartitionBoundedCoefficients

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open MetaMathlibExt.Complexity.NPComplete.Partition (PartitionInstance)
open MetaMathlibExt.Complexity.NPComplete.WeakPartition (WellFormed)
open Cslib.Complexity.Karp (encodeSS isPolyTime_ssCheck)
open Cslib.Complexity.Karp.SSVerify (pick ssCheck ssCheck_encode sum_pick_cons decodeSS_eq_some)
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameMap (frameMap frameMap_frames polyFrameMap)
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open Cslib.Complexity.DenseSAT.Converter (bitEncode_eq_flatMap)

/-! ### Masks read off the records -/

-- One step of deleting the second bit of a bit string. The state is the number of bits read so
-- far, counted up to `2`.
private def dropStep (n : Fin 3) (b : Bool) : Fin 3 × List Bool :=
  (if n = 0 then 1 else 2, if n = 1 then [] else [b])

private theorem scan_dropStep (r : List Bool) :
    scan dropStep (fun _ => []) 0 r = r.take 1 ++ r.drop 2 := by
  have keep (t : List Bool) : scan dropStep (fun _ => []) 2 t = t := by
    induction t <;> simp_all [scan, dropStep]
  rcases r with _ | ⟨a, _ | ⟨b, t⟩⟩ <;> simp [scan, dropStep, keep]

-- Deleting the second bit of the payload of every frame.
local notation "dropMap" => frameMap dropStep (fun _ => []) (0 : Fin 3)

private theorem dropMap_iterate (c : ℕ) (rs : List (List Bool)) :
    dropMap^[c] (rs.map delimit).flatten =
      ((rs.map fun r => r.take 1 ++ r.drop (c + 1)).map delimit).flatten := by
  induction c with
  | zero =>
    simp only [Function.iterate_zero, id_eq, Nat.zero_add, List.take_append_drop, List.map_id']
  | succ c ih =>
    rw [Function.iterate_succ_apply', ih, frameMap_frames, List.map_map, List.map_map]
    congr 1
    refine List.map_congr_left fun r _ => ?_
    simp only [Function.comp_apply, scan_dropStep]
    congr 1
    cases r with
    | nil => simp
    | cons a t => simp [List.drop_drop]

-- One step of reading the first two bits of a bit string; `none` marks a bit not yet read.
private def selStep : Option Bool × Option Bool → Bool → (Option Bool × Option Bool) × List Bool
  | (none, _), b => ((some b, none), [])
  | (some a, none), b => ((some a, some b), [])
  | (some a, some c), _ => ((some a, some c), [])

-- The selection bit for the side `sgn`: the first bit is `sgn` and the second bit is set.
private def selFinish (sgn : Bool) : Option Bool × Option Bool → List Bool
  | (some a, some c) => [a == sgn && c]
  | (some _, none) => [false]
  | (none, _) => [false]

private theorem scan_selStep (sgn : Bool) (r : List Bool) :
    scan selStep (selFinish sgn) (none, none) r = [(r.headD false == sgn) && r.getD 1 false] := by
  have hq (a c : Bool) (t : List Bool) :
      scan selStep (selFinish sgn) (some a, some c) t = [a == sgn && c] := by
    induction t with
    | nil => rfl
    | cons b t ih => simpa [scan, selStep] using ih
  match r with
  | [] => cases sgn <;> rfl
  | [a] => cases a <;> cases sgn <;> rfl
  | a :: c :: t => simp [scan, selStep, hq]

-- The selection bit of a record `r` in copy `k` for the side `sgn`: the first bit of `r` is
-- `sgn` and bit `k + 1` of `r` is set.
private def selBit (sgn : Bool) (k : ℕ) (r : List Bool) : Bool :=
  (r.headD false == sgn) && r.getD (k + 1) false

-- The mask of copy `k` for the side `sgn`: one selection bit per frame of `R`.
private def copyMask (sgn : Bool) (k : ℕ) (R : List Bool) : List Bool :=
  unframeBits (frameMap selStep (selFinish sgn) (none, none) (dropMap^[k] R))

-- The masks of the copies `0, …, K - 1` for the side `sgn`, one after another.
private def sideMask (sgn : Bool) (K : ℕ) (R : List Bool) : List Bool :=
  ((List.range K).map fun k => copyMask sgn k R).flatten

private theorem copyMask_frames (sgn : Bool) (k : ℕ) (rs : List (List Bool)) :
    copyMask sgn k (rs.map delimit).flatten = rs.map (selBit sgn k) := by
  have hsel (r : List Bool) :
      scan selStep (selFinish sgn) (none, none) (r.take 1 ++ r.drop (k + 1)) =
        [selBit sgn k r] := by
    rw [scan_selStep]
    cases r with
    | nil => rfl
    | cons a t => simp [selBit]
  -- The frames of one selection bit each are the canonical encoding of the list of the bits.
  rw [copyMask, dropMap_iterate, frameMap_frames, ← unframeBits_encode (rs.map (selBit sgn k)),
    bitEncode_eq_flatMap, List.flatMap_def, List.map_map, List.map_map]
  simp only [Function.comp_def, hsel]
  rfl

private theorem sideMask_frames (sgn : Bool) (K : ℕ) (rs : List (List Bool)) :
    sideMask sgn K (rs.map delimit).flatten =
      ((List.range K).map fun k => rs.map (selBit sgn k)).flatten := by
  simp only [sideMask, copyMask_frames]

private theorem polyCopyMask (sgn : Bool) (k : ℕ) {R : List Bool → List Bool}
    (hR : IsPolyTime R) : IsPolyTime fun s => copyMask sgn k (R s) := by
  have hiter : IsPolyTime fun s => dropMap^[k] (R s) := by
    induction k with
    | zero => simpa using hR
    | succ k ih =>
      have h := ih.comp (polyFrameMap dropStep (fun _ => []) 0)
      simpa only [Function.iterate_succ_apply', Function.comp_def] using h
  exact (hiter.comp (polyFrameMap _ _ _)).comp (polyBlocks _ _ _)

private theorem polySideMask (sgn : Bool) (K : ℕ) {R : List Bool → List Bool}
    (hR : IsPolyTime R) : IsPolyTime fun s => sideMask sgn K (R s) := by
  induction K with
  | zero => simpa [sideMask] using polyConst []
  | succ K ih =>
    have h := polyAppend ih (polyCopyMask sgn K hR)
    simpa [sideMask, List.range_succ] using h

/-! ### The SUBSET-SUM instance -/

private theorem polyCopies (K : ℕ) {f : List Bool → List Bool} (hf : IsPolyTime f) :
    IsPolyTime fun s => (List.replicate K (f s)).flatten := by
  induction K with
  | zero => simpa using polyConst []
  | succ K ih => simpa [List.replicate_succ] using polyAppend hf ih

private theorem bitEncode_copies (K : ℕ) (as : List ℕ) :
    bitEncode (List.replicate K as).flatten = (List.replicate K (bitEncode as)).flatten := by
  simp only [bitEncode_eq_flatMap, List.flatMap_def, List.map_flatten, List.flatten_flatten,
    List.map_replicate]

-- The SUBSET-SUM instance whose target is the payload of the first frame of `w` and whose
-- numbers are `K` copies of the numbers framed in the payload of the second frame of `w`.
private def ssIn (K : ℕ) (w : List Bool) : List Bool :=
  delimit (firstFrame w) ++ (List.replicate K (firstFrame (afterFrame w))).flatten

private theorem ssIn_encode (K T : ℕ) (as : List ℕ) (R : List Bool) :
    ssIn K (delimit (encodeNat T) ++ (delimit (bitEncode as) ++ R)) =
      encodeSS (List.replicate K as).flatten T := by
  rw [ssIn, firstFrame_delimit, afterFrame_delimit, firstFrame_delimit, ← bitEncode_copies,
    encodeSS, bitEncode_eq_flatMap]
  simp only [BinaryNatEncoding.bitEncode_nat]

-- If the SUBSET-SUM verifier accepts `ssIn K w` under a mask `m` and the second frame of `w`
-- holds the frames of `cs`, then `m` selects from `K` copies of the values of `cs` a sum equal to
-- the value of the first frame of `w`. The verifier reads only canonical binary, so the decoded
-- instance determines both frames.
private theorem sum_of_ssCheck {K : ℕ} {w m : List Bool} {cs : List (List Bool)}
    (hC : firstFrame (afterFrame w) = (cs.map delimit).flatten)
    (h : ssCheck (ssIn K w) m = true) :
    (pick (List.replicate K (cs.map decodeNat)).flatten m).sum = decodeNat (firstFrame w) := by
  have hcopies : (List.replicate K (cs.map delimit).flatten).flatten =
      ((List.replicate K cs).flatten.map delimit).flatten := by
    simp only [List.map_flatten, List.flatten_flatten, List.map_replicate]
  unfold ssCheck at h
  split at h
  · rename_i as t hd
    have he := decodeSS_eq_some.mp hd
    rw [ssIn, hC, hcopies, encodeSS] at he
    have ht : encodeNat t = firstFrame w := by simpa using congrArg firstFrame he
    have hs : ((as.map encodeNat).map delimit).flatten =
        ((List.replicate K cs).flatten.map delimit).flatten := by
      simpa [List.flatMap_def, List.map_map, Function.comp_def] using congrArg afterFrame he
    have has : as.map encodeNat = (List.replicate K cs).flatten :=
      Option.some.inj (by rw [← undelimitBlocks_flatten_delimit, hs,
        undelimitBlocks_flatten_delimit])
    have hval : as = (List.replicate K (cs.map decodeNat)).flatten := by
      have := congrArg (List.map decodeNat) has
      simpa [List.map_map, Function.comp_def, List.map_flatten, List.map_replicate] using this
    rw [← hval, ← ht, decode_encodeNat]
    simpa using h
  · simp at h

/-! ### Masked sums -/

-- Under a mask whose first part is as long as the first part of the list, the masked sum of
-- the list is the masked sum of the first parts plus that of the second parts.
private theorem sum_pick_append (l₁ l₂ : List ℕ) {w₁ : List Bool} (w₂ : List Bool)
    (h : w₁.length = l₁.length) :
    (pick (l₁ ++ l₂) (w₁ ++ w₂)).sum = (pick l₁ w₁).sum + (pick l₂ w₂).sum := by
  induction l₁ generalizing w₁ with
  | nil => simp_all [Cslib.Complexity.Karp.SSVerify.pick]
  | cons a l ih =>
    obtain _ | ⟨b, w⟩ := w₁
    · simp at h
    · simp only [List.cons_append, sum_pick_cons, List.headD_cons, List.tail_cons,
        ih (show w.length = l.length by simpa using h)]
      exact (Nat.add_assoc _ _ _).symm

-- The masked sum of `as` under the mask `rs.map g`, entry by entry.
private theorem sum_pick_map (g : List Bool → Bool) : ∀ (as : List ℕ) (rs : List (List Bool)),
    rs.length = as.length → (pick as (rs.map g)).sum =
      ∑ j ∈ Finset.range as.length, if g (rs.getD j []) then as.getD j 0 else 0
  | [], _, _ => by simp [Cslib.Complexity.Karp.SSVerify.pick]
  | a :: as, r :: rs, h => by
    rw [List.map_cons, sum_pick_cons, List.headD_cons, List.tail_cons,
      sum_pick_map g as rs (by simpa using h), List.length_cons, Finset.sum_range_succ']
    simp [add_comm]
  | _ :: _, [], h => by simp at h

private theorem length_copyMasks (K : ℕ) (rs : List (List Bool)) (f : ℕ → List Bool → Bool) :
    (((List.range K).map fun k => rs.map (f k)).flatten).length = K * rs.length := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [List.range_succ, List.map_append, List.flatten_append, List.length_append, ih]
    simp [Nat.succ_mul]

private theorem sum_pick_copies (K : ℕ) (as : List ℕ) (rs : List (List Bool))
    (hl : rs.length = as.length) (f : ℕ → List Bool → Bool) :
    (pick (List.replicate K as).flatten ((List.range K).map fun k => rs.map (f k)).flatten).sum =
      ∑ j ∈ Finset.range as.length,
        (∑ k ∈ Finset.range K, if f k (rs.getD j []) then 1 else 0) * as.getD j 0 := by
  induction K with
  | zero => simp [Cslib.Complexity.Karp.SSVerify.pick]
  | succ K ih =>
    rw [List.replicate_succ', List.flatten_append, List.range_succ, List.map_append,
      List.flatten_append, List.map_singleton, List.flatten_singleton, List.flatten_singleton,
      sum_pick_append _ _ _ (by rw [length_copyMasks]; simp [hl]), ih,
      sum_pick_map (f K) as rs hl, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_range_succ, add_mul]
    split <;> simp

/-! ### Soundness and completeness of the masked sums -/

-- The number of copies `k < K` in which bit `k + 1` of a record `r` is set.
private def recCount (K : ℕ) (r : List Bool) : ℕ :=
  ∑ k ∈ Finset.range K, if r.getD (k + 1) false then 1 else 0

-- The coefficient that a record `r` stands for: `recCount K r` with the sign of its first bit.
private def recCoeff (K : ℕ) (r : List Bool) : ℤ :=
  if r.headD false then (recCount K r : ℤ) else -(recCount K r : ℤ)

private theorem recCount_le (K : ℕ) (r : List Bool) : recCount K r ≤ K := by
  calc recCount K r ≤ ∑ _k ∈ Finset.range K, 1 :=
        Finset.sum_le_sum fun k _ => by split <;> omega
    _ = K := by simp

private theorem sum_selBit (sgn : Bool) (K : ℕ) (r : List Bool) :
    (∑ k ∈ Finset.range K, if selBit sgn k r then 1 else 0) =
      if r.headD false == sgn then recCount K r else 0 := by
  unfold selBit recCount
  cases r.headD false == sgn
  · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Finset.sum_const_zero]
  · simp only [Bool.true_and, ↓reduceIte]

private theorem recCoeff_mul (K a : ℕ) (r : List Bool) :
    recCoeff K r * (a : ℤ) =
      (((if r.headD false == true then recCount K r else 0) * a : ℕ) : ℤ) -
        (((if r.headD false == false then recCount K r else 0) * a : ℕ) : ℤ) := by
  unfold recCoeff
  cases r.headD false <;> simp

private theorem feasible_of_sums {K T : ℕ} {as : List ℕ} {rs : List (List Bool)}
    (hl : rs.length = as.length) (hT : 0 < T)
    (hp : (pick (List.replicate K as).flatten
      ((List.range K).map fun k => rs.map (selBit true k)).flatten).sum = T)
    (hn : (pick (List.replicate K as).flatten
      ((List.range K).map fun k => rs.map (selBit false k)).flatten).sum = T) :
    WeakPartitionBoundedCoefficientsFeasible K as := by
  rw [sum_pick_copies K as rs hl] at hp hn
  simp only [sum_selBit] at hp hn
  refine ⟨fun j => recCoeff K (rs.getD j []), ?_, fun j => ?_, ?_⟩
  · obtain ⟨j, hj, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hp.trans_ne hT.ne')
    have hc : (if (rs.getD j []).headD false == true then recCount K (rs.getD j []) else 0) ≠ 0 :=
      fun h => hne (by rw [h, zero_mul])
    intro hx
    have h0 : recCoeff K (rs.getD j []) = 0 := congrFun hx ⟨j, Finset.mem_range.mp hj⟩
    unfold recCoeff at h0
    cases hb : (rs.getD j []).headD false
    · rw [hb] at hc
      exact hc (by simp)
    · simp only [hb, beq_self_eq_true, ↓reduceIte, ne_eq] at hc
      simp only [hb, ↓reduceIte, Nat.cast_eq_zero] at h0
      exact hc h0
  · have habs : |recCoeff K (rs.getD j [])| = (recCount K (rs.getD j []) : ℤ) := by
      unfold recCoeff
      split <;> simp
    rw [habs]
    exact_mod_cast recCount_le K _
  · change ∑ j : Fin as.length, recCoeff K (rs.getD j []) * ((as.get j : ℕ) : ℤ) = 0
    have hconv : ∑ j : Fin as.length, recCoeff K (rs.getD j []) * ((as.get j : ℕ) : ℤ) =
        ∑ j ∈ Finset.range as.length, recCoeff K (rs.getD j []) * ((as.getD j 0 : ℕ) : ℤ) := by
      rw [Finset.sum_range]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [List.get_eq_getElem, List.getD_eq_getElem as 0 j.isLt]
    rw [hconv, Finset.sum_congr rfl fun j _ => recCoeff_mul K (as.getD j 0) (rs.getD j []),
      Finset.sum_sub_distrib, ← Nat.cast_sum, ← Nat.cast_sum, hp, hn, sub_self]

private theorem sum_lt_eq (K m : ℕ) :
    (∑ k ∈ Finset.range K, if k < m then 1 else 0) = min K m := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ih]
    split <;> omega

private theorem getD_replicate_true (m k : ℕ) :
    (List.replicate m true).getD k false = decide (k < m) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
  split <;> simp_all

private theorem records_of_feasible {K : ℕ} {as : List ℕ} (hw : WellFormed as)
    (hf : WeakPartitionBoundedCoefficientsFeasible K as) :
    ∃ (T : ℕ) (rs : List (List Bool)), rs.length = as.length ∧ (∀ r ∈ rs, r.length ≤ K + 1) ∧
      0 < T ∧
      (pick (List.replicate K as).flatten
        ((List.range K).map fun k => rs.map (selBit true k)).flatten).sum = T ∧
      (pick (List.replicate K as).flatten
        ((List.range K).map fun k => rs.map (selBit false k)).flatten).sum = T := by
  obtain ⟨x, hx0, hxK, hsum⟩ := hf
  have hnat (j : Fin as.length) : (x j).natAbs ≤ K := by
    have := hxK j
    rw [Int.abs_eq_natAbs] at this
    exact_mod_cast this
  let g : Fin as.length → List Bool := fun j =>
    decide (0 < x j) :: List.replicate (x j).natAbs true
  have hcount (j : Fin as.length) : recCount K (g j) = (x j).natAbs := by
    unfold recCount
    simp only [g, List.getD_cons_succ, getD_replicate_true, decide_eq_true_eq]
    rw [sum_lt_eq, min_eq_right (hnat j)]
  have hsums (sgn : Bool) :
      (pick (List.replicate K as).flatten
        ((List.range K).map fun k => (List.ofFn g).map (selBit sgn k)).flatten).sum =
        ∑ j : Fin as.length, (if decide (0 < x j) == sgn then (x j).natAbs else 0) * as.get j := by
    rw [sum_pick_copies K as (List.ofFn g) (by simp), Finset.sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn, sum_selBit, hcount,
      List.getD_eq_getElem as 0 j.isLt, List.get_eq_getElem]
    rfl
  set T : ℕ := ∑ j : Fin as.length, (x j).toNat * as.get j with hT
  have hpos : ∑ j : Fin as.length, (if decide (0 < x j) == true then (x j).natAbs else 0) *
      as.get j = T := by
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : 0 < x j
    · have he : (x j).natAbs = (x j).toNat := by omega
      simp [h, he]
    · have he : (x j).toNat = 0 := by omega
      simp [h, he]
  have hneg : ∑ j : Fin as.length, (if decide (0 < x j) == false then (x j).natAbs else 0) *
      as.get j = ∑ j : Fin as.length, (-x j).toNat * as.get j := by
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : 0 < x j
    · have he : (-x j).toNat = 0 := by omega
      simp [h, he]
    · have he : (x j).natAbs = (-x j).toNat := by omega
      simp [h, he]
  have hbal : ∑ j : Fin as.length, (-x j).toNat * as.get j = T := by
    have hz : ((∑ j : Fin as.length, (x j).toNat * as.get j : ℕ) : ℤ) -
        ((∑ j : Fin as.length, (-x j).toNat * as.get j : ℕ) : ℤ) = 0 := by
      push_cast
      rw [← Finset.sum_sub_distrib, ← hsum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← sub_mul, Int.toNat_sub_toNat_neg]
    rw [hT]
    exact_mod_cast (sub_eq_zero.mp hz).symm
  have hapos (j : Fin as.length) : 0 < as.get j := hw _ (List.get_mem as j)
  refine ⟨T, List.ofFn g, by simp, fun r hr => ?_, ?_, ?_, ?_⟩
  · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr
    simpa [g] using hnat j
  · obtain ⟨j, hj⟩ : ∃ j, x j ≠ 0 := by
      by_contra hc
      exact hx0 (funext fun j => not_not.mp fun h => hc ⟨j, h⟩)
    by_cases h : 0 < x j
    · calc 0 < (x j).toNat * as.get j := Nat.mul_pos (by omega) (hapos j)
        _ ≤ T := Finset.single_le_sum (f := fun j => (x j).toNat * as.get j)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    · rw [← hbal]
      calc 0 < (-x j).toNat * as.get j := Nat.mul_pos (by omega) (hapos j)
        _ ≤ _ := Finset.single_le_sum (f := fun j => (-x j).toNat * as.get j)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  · rw [hsums, hpos]
  · rw [hsums, hneg, hbal]

/-! ### The verifier -/

-- The verifier on a raw instance `x` and a raw certificate `w`: the first frame of `w` holds the
-- target, the second the sizes in canonical binary, and the rest the records.
private def verifyRaw (K : ℕ) (x w : List Bool) : Bool :=
  all2 (fun _ p _ => !p.isEmpty) [] x (afterFrame (afterFrame w)) &&
    all2 (fun _ p q => decide (decodeNat p = decodeNat q)) [] x (firstFrame (afterFrame w)) &&
    !(firstFrame w).isEmpty &&
    ssCheck (ssIn K w) (sideMask true K (afterFrame (afterFrame w))) &&
    ssCheck (ssIn K w) (sideMask false K (afterFrame (afterFrame w)))

private theorem polyVerifyRaw (K : ℕ) {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => verifyRaw K (X s) (W s) := by
  have hR := (hW.comp polyAfterFrame).comp polyAfterFrame
  have hC := (hW.comp polyAfterFrame).comp polyFirstFrame
  have hT := hW.comp polyFirstFrame
  have hP : IsPolyTime fun s => !(firstFrame (afterFrame s)).isEmpty :=
    polyNotB ((polyAfterFrame.comp polyFirstFrame).comp polyIsEmpty)
  have hE : IsPolyTime fun s =>
      decide (decodeNat (firstFrame (afterFrame s)) = decodeNat (afterFrame (afterFrame s))) :=
    polyNatEq (polyAfterFrame.comp polyFirstFrame) (polyAfterFrame.comp polyAfterFrame)
  have h₁ := polyAll2 (P := fun _ p _ => !p.isEmpty) hP (polyConst []) hX hR
  have h₂ := polyAll2 (P := fun _ p q => decide (decodeNat p = decodeNat q)) hE (polyConst [])
    hX hC
  have h₃ := polyNotB (hT.comp polyIsEmpty)
  have hin : IsPolyTime fun s => ssIn K (W s) := polyAppend (hT.comp polyDelimit) (polyCopies K hC)
  have h₄ := (polyPair hin (polySideMask true K hR)).comp isPolyTime_ssCheck
  have h₅ := (polyPair hin (polySideMask false K hR)).comp isPolyTime_ssCheck
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and h₁ h₂) h₃) h₄) h₅

/-! ### Copied helpers -/

-- Adapted from the private `polyVerify` of `ConjunctiveBooleanQueryMemNP.lean`.
private theorem polyVerify (K : ℕ) :
    IsPolyTime fun q : List Bool × List Bool => verifyRaw K q.1 q.2 := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have h := polyVerifyRaw K (polyFirstFrame.comp hu) (polyAfterFrame.comp hu)
  refine polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit, unframeBits_encode]

/-! ### Soundness and completeness of the verifier -/

private theorem all2_true {P : List Bool → List Bool → List Bool → Bool} {c xs ys : List Bool}
    (h : all2 P c xs ys = true) :
    ∃ bs cs : List (List Bool), xs = (bs.map delimit).flatten ∧ ys = (cs.map delimit).flatten ∧
      bs.length = cs.length ∧ ∀ q ∈ bs.zip cs, P c q.1 q.2 = true := by
  unfold all2 at h
  split at h
  · rename_i bs cs hb hc
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    exact ⟨bs, cs, Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hb,
      Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hc, h.1, h.2⟩
  · simp at h

private theorem decode_frames (ps : List (List Bool)) :
    bitDecode (α := PartitionInstance) (ps.map delimit).flatten = some (ps.map decodeNat) := by
  change bitDecode (α := List ℕ) _ = _
  rw [Cslib.Complexity.PolynomialEncoding.decode_list_nat, undelimitBlocks_flatten_delimit]
  rfl

private theorem sound {K : ℕ} {x w : List Bool} (h : verifyRaw K x w = true) :
    weakPartitionBoundedCoefficientsDec K x = true := by
  simp only [verifyRaw, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at h
  obtain ⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₅⟩ := h
  obtain ⟨ps, rs, rfl, hR, hl, hpos⟩ := all2_true h₁
  obtain ⟨ps', cs, hx, hC, hl', heq⟩ := all2_true h₂
  obtain rfl : ps = ps' := Option.some.inj (by
    rw [← undelimitBlocks_flatten_delimit ps, hx, undelimitBlocks_flatten_delimit])
  -- The certificate's sizes have the values of the instance's.
  have hcs : cs.map decodeNat = ps.map decodeNat := by
    have h2 : List.Forall₂ (fun a b => a = b) (ps.map decodeNat) (cs.map decodeNat) := by
      simp only [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
      exact List.forall₂_iff_zip.mpr ⟨hl', fun hq => by simpa using heq _ hq⟩
    rw [List.forall₂_eq_eq_eq] at h2
    exact h2.symm
  rw [hR, sideMask_frames] at h₄ h₅
  have hp := sum_of_ssCheck hC h₄
  have hn := sum_of_ssCheck hC h₅
  rw [hcs] at hp hn
  have hT : 0 < decodeNat (firstFrame w) :=
    Nat.pos_of_ne_zero fun h0 => h₃ ((decodeNat_eq_zero_iff _).mp h0)
  have hfeas := feasible_of_sums (by simp [hl]) hT hp hn
  have hwf : WellFormed (ps.map decodeNat) := by
    intro a ha
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
    have hfst : p ∈ (ps.zip rs).map Prod.fst := by
      rw [List.map_fst_zip (show ps.length ≤ rs.length by omega)]
      exact hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hfst
    have hne := hpos q hq
    simp only [Bool.not_eq_true', List.isEmpty_eq_false_iff] at hne
    exact Nat.pos_of_ne_zero fun h0 => hne ((decodeNat_eq_zero_iff _).mp h0)
  simp [weakPartitionBoundedCoefficientsDec, decode_frames, hwf, hfeas]

private theorem complete {K : ℕ} {x : List Bool}
    (h : weakPartitionBoundedCoefficientsDec K x = true) :
    ∃ w : List Bool, w.length ≤ (8 * K + 9) * x.length + 2 ∧ verifyRaw K x w = true := by
  unfold weakPartitionBoundedCoefficientsDec at h
  cases hd : bitDecode (α := PartitionInstance) x with
  | none => rw [hd] at h; exact absurd h (by simp)
  | some as =>
    rw [hd] at h
    simp only [decide_eq_true_eq] at h
    obtain ⟨hw, hf⟩ := h
    have hd' : bitDecode (α := List ℕ) x = some as := hd
    rw [Cslib.Complexity.PolynomialEncoding.decode_list_nat] at hd'
    obtain ⟨ps, hps, rfl⟩ := Option.map_eq_some_iff.mp hd'
    have hx := Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hps
    obtain ⟨T, rs, hl, hr, hT, hp, hn⟩ := records_of_feasible hw hf
    refine ⟨delimit (encodeNat T) ++
      (delimit (bitEncode (ps.map decodeNat)) ++ (rs.map delimit).flatten), ?_, ?_⟩
    · have hC : (bitEncode (ps.map decodeNat)).length ≤ 3 * x.length :=
        Cslib.Complexity.PolynomialEncoding.decoded_list_nat_encode_length_le hd
      have hTlen : (encodeNat T).length ≤ K * (3 * x.length) := by
        have hle : T ≤ ((List.replicate K (ps.map decodeNat)).flatten).sum :=
          hp ▸ (Cslib.Complexity.Karp.SSVerify.pick_sublist _ _).sum_le_sum
            fun _ _ => Nat.zero_le _
        calc (encodeNat T).length = T.size := BinaryNatEncoding.length_encodeNat T
          _ ≤ ((List.replicate K (ps.map decodeNat)).flatten).sum.size := Nat.size_le_size hle
          _ = (encodeNat ((List.replicate K (ps.map decodeNat)).flatten).sum).length :=
              (BinaryNatEncoding.length_encodeNat _).symm
          _ ≤ (bitEncode (List.replicate K (ps.map decodeNat)).flatten).length :=
              Partition.sum_encoding_length_le _
          _ = K * (bitEncode (ps.map decodeNat)).length := by
              rw [bitEncode_copies]
              simp
          _ ≤ K * (3 * x.length) := Nat.mul_le_mul_left _ hC
      have hn' : rs.length ≤ x.length := by
        rw [hl]
        exact Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hd
      -- Every record has at most `K + 1` bits, so its frame has at most `2 K + 3`.
      have hR : ((rs.map delimit).flatten).length ≤ rs.length * (2 * K + 3) := by
        rw [List.length_flatten, List.map_map]
        calc _ ≤ (rs.map (List.length ∘ delimit)).length • (2 * K + 3) :=
              List.sum_le_length_nsmul _ _ fun n hn => by
                obtain ⟨r, hmem, rfl⟩ := List.mem_map.mp hn
                have := hr r hmem
                simp only [Function.comp_apply, length_delimit]
                omega
          _ = rs.length * (2 * K + 3) := by simp
      simp only [List.length_append, length_delimit]
      nlinarith
    · subst hx
      have hpos : ∀ q ∈ ps.zip rs, (fun (_ p _ : List Bool) => !p.isEmpty) [] q.1 q.2 = true := by
        intro q hq
        have hq1 : q.1 ∈ ps := (List.of_mem_zip hq).1
        have := hw _ (List.mem_map_of_mem (f := decodeNat) hq1)
        simp only [Bool.not_eq_true', List.isEmpty_eq_false_iff]
        intro h0
        rw [(decodeNat_eq_zero_iff _).mpr h0] at this
        exact absurd this (lt_irrefl 0)
      -- The canonical sizes, as frames, and their values.
      have hCf : bitEncode (ps.map decodeNat) =
          ((ps.map fun p => encodeNat (decodeNat p)).map delimit).flatten := by
        simp [bitEncode_eq_flatMap, List.flatMap_def, List.map_map, Function.comp_def]
      have hzip : ∀ l : List (List Bool), l.zip (l.map fun p => encodeNat (decodeNat p)) =
          l.map fun p => (p, encodeNat (decodeNat p)) := by
        intro l
        induction l <;> simp_all
      have h₂ : all2 (fun _ p q => decide (decodeNat p = decodeNat q)) []
          (ps.map delimit).flatten (bitEncode (ps.map decodeNat)) = true := by
        rw [hCf, all2_frames, hzip]
        simp [decode_encodeNat]
      have hssIn := ssIn_encode K T (ps.map decodeNat) (rs.map delimit).flatten
      simp only [verifyRaw, hssIn, firstFrame_delimit, afterFrame_delimit, h₂, all2_frames,
        sideMask_frames, ssCheck_encode, hp, hn, Bool.and_eq_true, decide_eq_true_eq,
        List.all_eq_true]
      refine ⟨⟨⟨⟨⟨by simp [hl], hpos⟩, trivial⟩, ?_⟩, trivial⟩, trivial⟩
      simp only [Bool.not_eq_true', List.isEmpty_eq_false_iff]
      intro h0
      have := (decodeNat_eq_zero_iff _).mpr h0
      rw [decode_encodeNat] at this
      omega

/-! ### Membership in NP -/

/-- **WEAK PARTITION with coefficients bounded by $K$ is in NP for every natural number $K$.**
Let $K$ be a natural number, and consider the decision problem that accepts a bit string exactly
when it decodes, under the canonical bitstring encoding, to a list of natural numbers (the sizes)
$s_1, \dots, s_n$, all positive, for which some integer vector $x = (x_1, \dots, x_n) \ne 0$ with
$|x_i| \le K$ for every $i$ has $\sum_i x_i s_i = 0$. This problem belongs to NP: there are a
polynomial $p$ with natural-number coefficients and a polynomial-time computable verifier $R$ such
that the problem accepts a bit string $y$ exactly when $R(y, w)$ holds for some bit string $w$
whose length is at most $p$ evaluated at the length of $y$.

Source: derived here. -/
public theorem weakPartitionBoundedCoefficientsDec_mem_NP (K : ℕ) :
    weakPartitionBoundedCoefficientsDec K ∈ Cslib.Complexity.NP := by
  refine ⟨Polynomial.C (8 * K + 9) * Polynomial.X + Polynomial.C 2,
    fun q => verifyRaw K q.1 q.2, polyVerify K, fun x => ?_⟩
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  constructor
  · intro h
    obtain ⟨w, hw, hv⟩ := complete h
    exact ⟨w, hw, hv⟩
  · rintro ⟨w, -, hw⟩
    exact sound hw

-- The hypothesis `1 ≤ K` is not needed: `weakPartitionBoundedCoefficientsDec_mem_NP` proves the
-- membership for every natural number `K`.
set_option linter.unusedVariables false in
/-- **WEAK PARTITION with coefficients bounded by `K` belongs to NP for every fixed positive
integer `K`.** A yes-instance has a polynomially bounded certificate checkable in polynomial time.
-/
@[nolint unusedArguments]
public theorem weakPartitionBoundedCoefficients_mem_NP (K : ℕ) (hK : 1 ≤ K) :
    weakPartitionBoundedCoefficientsDec K ∈ Cslib.Complexity.NP :=
  weakPartitionBoundedCoefficientsDec_mem_NP K

end MetaMathlibExt.Complexity.NPComplete.WeakPartitionBoundedCoefficients
