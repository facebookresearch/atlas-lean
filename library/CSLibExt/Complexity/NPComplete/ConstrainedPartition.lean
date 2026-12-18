/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.ConstrainedPartitionDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.PartitionComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameCount
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# CONSTRAINED PARTITION is NP-complete

This module proves `constrainedPartition_npComplete`: the decision problem
`constrainedPartitionDec` belongs to `MetaMathlibExt.ComplexityTheory.NP`, and every language in
`NP` has a polynomial-time many-one reduction (`Cslib.CookLevin.PolyManyOneRed`) to it.

For membership in `NP`, a certificate for a decoded instance `(A, a₀, S, K)` is a pair `(m, T)`
consisting of a Boolean mask `m` specifying the subset `A' = {j < |A| | m[j] = true}` (missing
bits count as `false`) and a duplicate-free list `T` of length `K` of elements of `S` lying on the
same side of `m` as `a₀`. The polynomial-time verifier checks decodability, well-formedness
(`∀ a ∈ A, 0 < a`, `a₀ < |A|`, `∀ a ∈ S, a < |A|`, `0 < K`), balanced partition weights via
`Partition.reduceToSubsetSum` and `SSVerify.ssCheck`, and the constraints on `T` using `FrameLoop`
and `FrameCount.countCheck` (after canonicalizing the binary payloads of `T`). Because every
element of `T` lies below `|A|` and `|T| = K ≤ |S|`, a witness `(m, T)` with `|m| = |A|` has
canonical encoding of quadratic length in the input size.

For NP-hardness, binary `PARTITION` (`Partition.partitionDec`) reduces to `constrainedPartitionDec`
by stripping empty (zero-weight) frames from the input list with a finite-state scan: malformed
inputs map to the empty string (rejected), all-zero or empty lists map to the feasible instance
`([1, 1], 0, [0], 1)`, and nonempty positive lists `A'` map to `(A', 0, [0], 1)`, where the side
constraint holds automatically for every partition.

Source: derived here, for CONSTRAINED PARTITION from P. Crescenzi and V. Kann (eds.),
*A compendium of NP optimization problems* (web edition, 2000), entry MAXIMUM CONSTRAINED
PARTITION (not read; unverified); D. Zuckerman, "On unapproximable versions of NP-complete
problems", SIAM Journal on Computing 25 (1996), 1293-1304, doi:10.1137/S0097539794266407,
Theorem 3.1, problem 20 (CONSTRAINED MAX PARTITION) (not read; unverified); conference version:
Proc. 8th Annual Structure in Complexity Theory Conference (1993), 305-312,
doi:10.1109/SCT.1993.336517 (not read; unverified); and M. R. Garey and D. S. Johnson,
*Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman (1979),
problem [SP12] PARTITION (the special case `a₀ ∈ S`, `K = 1`) (not read; unverified).
-/

namespace MetaMathlibExt.Complexity.NPComplete.ConstrainedPartition

open MetaMathlibExt BitstringEncoding ComplexityTheory Computability
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open MetaMathlibExt.Complexity.NPComplete.Partition (PartitionFeasible PartitionInstance)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open Cslib.Complexity Cslib.Complexity.Karp Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan

/-! ### Relating index subsets, Boolean masks, and `SSVerify.pick` -/

-- Positions below `n` where the mask `m` is `true`.
private def maskSet (n : ℕ) (m : List Bool) : Finset ℕ :=
  (Finset.range n).filter fun j => m.getD j false = true

private theorem maskSet_subset (n : ℕ) (m : List Bool) : maskSet n m ⊆ Finset.range n :=
  Finset.filter_subset _ _

-- Boolean mask of length `n` recording membership in `A'`.
private def setMask (n : ℕ) (A' : Finset ℕ) : List Bool :=
  (List.range n).map fun j => decide (j ∈ A')

private theorem length_setMask (n : ℕ) (A' : Finset ℕ) : (setMask n A').length = n := by
  simp [setMask]

private theorem getD_setMask {n j : ℕ} (A' : Finset ℕ) (hj : j < n) :
    (setMask n A').getD j false = decide (j ∈ A') := by
  simp [setMask, List.getD_eq_getElem?_getD, hj]

private theorem maskSet_setMask {n : ℕ} {A' : Finset ℕ} (h : A' ⊆ Finset.range n) :
    maskSet n (setMask n A') = A' := by
  ext j
  simp only [maskSet, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hj, hm⟩
    rw [getD_setMask A' hj, decide_eq_true_eq] at hm
    exact hm
  · intro hj
    have hlt : j < n := Finset.mem_range.mp (h hj)
    refine ⟨hlt, ?_⟩
    rw [getD_setMask A' hlt, decide_eq_true_eq]
    exact hj

private theorem sum_range_getD (as : List ℕ) :
    ∑ j ∈ Finset.range as.length, as.getD j 0 = as.sum := by
  induction as with
  | nil => simp
  | cons a as ih =>
    rw [List.length_cons, Finset.sum_range_succ']
    simpa [Nat.add_comm] using congrArg (· + a) ih

private theorem sum_pick_eq_sum_maskSet (as : List ℕ) (m : List Bool) :
    (SSVerify.pick as m).sum = ∑ j ∈ maskSet as.length m, as.getD j 0 := by
  induction as generalizing m with
  | nil => simp [SSVerify.pick, maskSet]
  | cons a as ih =>
    rw [SSVerify.sum_pick_cons, ih m.tail]
    simp only [maskSet, Finset.sum_filter, List.length_cons, Finset.sum_range_succ']
    have h0 : m.getD 0 false = m.headD false := by cases m <;> rfl
    have htail (j : ℕ) : m.getD (j + 1) false = m.tail.getD j false := by cases m <;> rfl
    simp only [h0, htail, List.getD_cons_zero, List.getD_cons_succ]
    omega

private theorem sum_eq_sdiff_iff (as : List ℕ) {A' : Finset ℕ}
    (hA' : A' ⊆ Finset.range as.length) :
    (∑ j ∈ A', as.getD j 0 = ∑ j ∈ Finset.range as.length \ A', as.getD j 0) ↔
      (∑ j ∈ A', as.getD j 0) * 2 = as.sum := by
  have htot := Finset.sum_sdiff hA' (f := fun j => as.getD j 0)
  rw [sum_range_getD] at htot
  omega

private theorem sum_pick_double (as : List ℕ) (m : List Bool) :
    (SSVerify.pick (as.map (· * 2)) m).sum = (SSVerify.pick as m).sum * 2 := by
  induction as generalizing m with
  | nil => rfl
  | cons a as ih =>
    rw [List.map_cons, SSVerify.sum_pick_cons, SSVerify.sum_pick_cons, ih]
    cases m.headD false <;> simp [Nat.add_mul]

/-! ### NP-hardness: reduction from binary PARTITION -/

private theorem partitionFeasible_filter_ne_zero (as : List ℕ) :
    PartitionFeasible (as.filter fun a => decide (a ≠ 0)) ↔ PartitionFeasible as := by
  constructor
  · rintro ⟨s, hs, hsum⟩
    exact ⟨s, hs.trans List.filter_sublist, hsum.trans (List.sum_filter_bne_zero as)⟩
  · rintro ⟨s, hs, hsum⟩
    refine ⟨s.filter fun a => decide (a ≠ 0), hs.filter _, ?_⟩
    exact (congrArg (· * 2) (List.sum_filter_bne_zero s)).trans
      (hsum.trans (List.sum_filter_bne_zero as).symm)

private theorem partitionFeasible_of_filter_nil {as : List ℕ}
    (h : (as.filter fun a => decide (a ≠ 0)) = []) : PartitionFeasible as := by
  refine ⟨[], List.nil_sublist as, ?_⟩
  have hsum : (as.filter fun a => decide (a ≠ 0)).sum = as.sum := List.sum_filter_bne_zero as
  rw [h] at hsum
  simp [← hsum]

private theorem wellFormed_base {as : List ℕ} (hne : as ≠ []) (hpos : ∀ a ∈ as, 0 < a) :
    WellFormed (as, 0, [0], 1) := by
  have hl : 0 < as.length := List.length_pos_of_ne_nil hne
  exact ⟨hpos, hl, fun a ha => by simpa [List.mem_singleton.mp ha] using hl, Nat.zero_lt_one⟩

private theorem feasible_base_iff (as : List ℕ) :
    ConstrainedPartitionFeasible (as, 0, [0], 1) ↔ PartitionFeasible as := by
  constructor
  · rintro ⟨A', hA', hbal, -⟩
    have hsum := (sum_eq_sdiff_iff as hA').mp hbal
    refine ⟨SSVerify.pick as (setMask as.length A'), SSVerify.pick_sublist _ _, ?_⟩
    rw [sum_pick_eq_sum_maskSet, maskSet_setMask hA']
    exact hsum
  · rintro ⟨s, hs, hsum⟩
    obtain ⟨m, -, rfl⟩ := SSVerify.exists_pick hs
    refine ⟨maskSet as.length m, maskSet_subset _ _, ?_, ?_⟩
    · rw [sum_eq_sdiff_iff as (maskSet_subset _ _), ← sum_pick_eq_sum_maskSet]
      exact hsum
    · have hfilt : (([0] : List ℕ).toFinset.filter fun a =>
          (a ∈ maskSet as.length m ↔ 0 ∈ maskSet as.length m)) = {0} := by
        ext a
        simp only [Finset.mem_filter, List.mem_toFinset, List.mem_singleton, Finset.mem_singleton,
          and_iff_left_iff_imp]
        rintro rfl
        rfl
      rw [hfilt]
      simp

-- Strip empty frames (which decode to `0`) from a sequence of self-delimiting frames.
private def dropZeros : List Bool → List Bool :=
  blocks [] (fun b => [true, b]) (fun last => if last.isSome then [false] else [])

private theorem polyDropZeros : IsPolyTime dropZeros := polyBlocks _ _ _

private theorem dropZeros_frame (p r : List Bool) :
    dropZeros (delimit p ++ r) = (if p.isEmpty then [] else delimit p) ++ dropZeros r := by
  unfold dropZeros
  rw [blocks_frame]
  cases p with
  | nil => simp
  | cons b p =>
    have hlast : (b :: p).getLast?.isSome = true := by simp
    have hdel : (b :: p).flatMap (fun c => [true, c]) ++ [false] = delimit (b :: p) := by
      simpa [delimit] using (FrameMap.delimit_append (b :: p) []).symm
    simp only [List.nil_append, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, hlast,
      List.append_assoc]
    rw [← List.append_assoc, hdel]

private theorem dropZeros_frames (ps : List (List Bool)) :
    dropZeros (ps.map delimit).flatten =
      ((ps.filter fun p => !p.isEmpty).map delimit).flatten := by
  induction ps with
  | nil => exact blocks_nil _ _ _
  | cons p ps ih =>
    simp only [List.map_cons, List.flatten_cons, List.filter_cons, dropZeros_frame, ih]
    cases hp : p.isEmpty <;> simp

private theorem decode_dropZeros (ps : List (List Bool)) :
    bitDecode (α := List ℕ) (dropZeros (ps.map delimit).flatten) =
      some ((ps.map decodeNat).filter fun a => decide (a ≠ 0)) := by
  rw [dropZeros_frames, decode_list_nat, undelimitBlocks_flatten_delimit, Option.map_some,
    List.filter_map]
  have hf : (fun p : List Bool => !p.isEmpty) = (fun a => decide (a ≠ 0)) ∘ decodeNat := by
    funext p
    rw [Bool.eq_iff_iff]
    simp only [Function.comp_apply, Bool.not_eq_true', List.isEmpty_eq_false_iff,
      decide_eq_true_eq, ne_eq, decodeNat_eq_zero_iff]
  rw [hf]

private def yesInstanceBits : List Bool :=
  bitEncode (([1, 1], 0, [0], 1) : ConstrainedPartitionInstance)

private def baseSuffixBits : List Bool :=
  bitEncode ((0, [0], 1) : ℕ × List ℕ × ℕ)

private def reduceHard (x : List Bool) : List Bool :=
  if (undelimitBlocks x).isSome then
    if (dropZeros x).isEmpty then yesInstanceBits
    else delimit (dropZeros x) ++ baseSuffixBits
  else []

private theorem polyReduceHard : IsPolyTime reduceHard :=
  polyIte polyUndelimitBlocksIsSome
    (polyIte (polyDropZeros.comp polyIsEmpty)
      (polyConst yesInstanceBits)
      (polyPack polyDropZeros (polyConst baseSuffixBits)))
    (polyConst [])

private theorem constrainedPartitionDec_yes :
    constrainedPartitionDec yesInstanceBits = true := by
  have hw : WellFormed (([1, 1], 0, [0], 1) : ConstrainedPartitionInstance) := by
    unfold WellFormed; decide
  have hf : ConstrainedPartitionFeasible (([1, 1], 0, [0], 1) : ConstrainedPartitionInstance) :=
    ⟨{0}, by decide, by decide, by decide⟩
  simp [constrainedPartitionDec, yesInstanceBits, bitDecode_bitEncode, hw, hf]

private theorem decode_delimit_baseSuffix {p : List Bool} {as : List ℕ}
    (hp : bitDecode (α := List ℕ) p = some as) :
    bitDecode (α := ConstrainedPartitionInstance) (delimit p ++ baseSuffixBits) =
      some (as, 0, [0], 1) := by
  have hb : bitDecode (α := ℕ × List ℕ × ℕ) baseSuffixBits = some (0, [0], 1) :=
    bitDecode_bitEncode _
  unfold bitDecode BitstringEncoding.instProd
  simp [hp, hb]

private theorem reduceHard_correct (x : List Bool) :
    Partition.partitionDec x = constrainedPartitionDec (reduceHard x) := by
  classical
  cases hx : undelimitBlocks x with
  | none =>
    have hd : bitDecode (α := List ℕ) x = none := by simp [decode_list_nat, hx]
    have hnil : bitDecode (α := ConstrainedPartitionInstance) [] = none := rfl
    simp [Partition.partitionDec, constrainedPartitionDec, reduceHard, hx, hd, hnil]
  | some ps =>
    have hx' : x = (ps.map delimit).flatten := blocks_decode_sound hx
    have hd : bitDecode (α := List ℕ) x = some (ps.map decodeNat) := by
      simp [decode_list_nat, hx]
    have hdrop : bitDecode (α := List ℕ) (dropZeros x) =
        some ((ps.map decodeNat).filter fun a => decide (a ≠ 0)) := by
      rw [hx']
      exact decode_dropZeros ps
    simp only [reduceHard, hx, Option.isSome_some, ↓reduceIte]
    cases hemp : (dropZeros x).isEmpty with
    | true =>
      have he : dropZeros x = [] := List.isEmpty_iff.mp hemp
      have hfil : ((ps.map decodeNat).filter fun a => decide (a ≠ 0)) = [] := by
        rw [he] at hdrop
        have hnil : bitDecode (α := List ℕ) [] = some [] := rfl
        rw [hnil] at hdrop
        exact (Option.some.inj hdrop).symm
      simp only [↓reduceIte, constrainedPartitionDec_yes, Partition.partitionDec, hd,
        decide_eq_true_eq]
      exact partitionFeasible_of_filter_nil hfil
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hne_bits : dropZeros x ≠ [] := List.isEmpty_eq_false_iff.mp hemp
      have hne : ((ps.map decodeNat).filter fun a => decide (a ≠ 0)) ≠ [] := by
        intro hnil
        rw [hx', dropZeros_frames] at hne_bits
        have hpf : ps.filter (fun p => !p.isEmpty) = [] := by
          by_contra h
          obtain ⟨q, hq⟩ := List.exists_mem_of_ne_nil _ h
          have hq' := List.mem_filter.mp hq
          have hqne : decodeNat q ≠ 0 := by
            intro hz
            have := (decodeNat_eq_zero_iff q).mp hz
            simp [this] at hq'
          have hmem : decodeNat q ∈ (ps.map decodeNat).filter (fun a => decide (a ≠ 0)) :=
            List.mem_filter.mpr ⟨List.mem_map_of_mem hq'.1, decide_eq_true hqne⟩
          rw [hnil] at hmem
          simp at hmem
        simp [hpf] at hne_bits
      have hpos : ∀ a ∈ (ps.map decodeNat).filter (fun a => decide (a ≠ 0)), 0 < a := by
        intro a ha
        have := (List.mem_filter.mp ha).2
        simp only [decide_eq_true_eq] at this
        omega
      rw [Partition.partitionDec, hd, constrainedPartitionDec, decode_delimit_baseSuffix hdrop,
        Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq,
        and_iff_right (wellFormed_base hne hpos), feasible_base_iff,
        partitionFeasible_filter_ne_zero]

private theorem hardness : NPHard constrainedPartitionDec :=
  NPHard.of_polyManyOneRed Partition.partition_npComplete.2
    ⟨reduceHard, polyReduceHard, reduceHard_correct⟩

/-! ### Membership in NP -/

-- Canonicalize every natural-number payload in a framed list.
private def normList : List Bool → List Bool :=
  blocks [] (fun b => [true, b])
    (fun last => if last = some false then [true, true, false] else [false])

private theorem polyNormList : IsPolyTime normList := polyBlocks _ _ _

private theorem normList_frames (ps : List (List Bool)) :
    normList (ps.map delimit).flatten = bitEncode (ps.map decodeNat) := by
  rw [encode_decoded_nat_blocks]
  induction ps with
  | nil => exact blocks_nil _ _ _
  | cons p ps ih =>
    simp only [List.map_cons, List.flatten_cons]
    unfold normList at ih ⊢
    rw [blocks_frame, ih, Cslib.Complexity.FramedCNF.normalizeNat]
    cases h : p.getLast? with
    | none =>
      have : p = [] := List.getLast?_eq_none_iff.mp h
      subst this
      simp [delimit]
    | some b =>
      cases b with
      | false =>
        have hdel : p.flatMap (fun c => [true, c]) ++ [true, true, false] =
            delimit (p ++ [true]) := by
          simpa [delimit] using (FrameMap.delimit_append p [true]).symm
        simp only [↓reduceIte, List.nil_append, List.append_assoc]
        rw [← List.append_assoc, hdel]
      | true =>
        have hdel : p.flatMap (fun c => [true, c]) ++ [false] = delimit p := by
          simpa [delimit] using (FrameMap.delimit_append p []).symm
        simp only [Option.some.injEq, Bool.true_eq_false, ↓reduceIte, List.nil_append,
          List.append_assoc]
        rw [← List.append_assoc, hdel]

private theorem normList_of_decode {x : List Bool} {as : List ℕ}
    (h : bitDecode (α := List ℕ) x = some as) : normList x = bitEncode as := by
  rw [decode_list_nat] at h
  obtain ⟨ps, hps, rfl⟩ := Option.map_eq_some_iff.mp h
  rw [blocks_decode_sound hps, normList_frames]

private theorem encode_of_decode_list_bool {x : List Bool} {m : List Bool}
    (h : bitDecode (α := List Bool) x = some m) : x = bitEncode m := by
  change (undelimitBlocks x).bind (List.mapM (bitDecode (α := Bool))) = some m at h
  obtain ⟨bs, hbs, hm⟩ := Option.bind_eq_some_iff.mp h
  have hfa := List.mapM_eq_some_iff_forall₂.mp hm
  have hbm : bs = m.map bitEncode := by
    clear h hbs hm
    induction hfa with
    | nil => rfl
    | cons hba _ ih =>
      rw [List.map_cons, ih, bool_eq_of_decode hba]
      rfl
  rw [blocks_decode_sound hbs, hbm]
  rfl

private theorem headD_frameAt_list_bool {x : List Bool} {m : List Bool}
    (hm : bitDecode (α := List Bool) x = some m) (j : List Bool) :
    (frameAt j x).headD false = m.getD (decodeNat j) false := by
  rw [encode_of_decode_list_bool hm]
  change (frameAt j ((m.map fun b => [b]).map delimit).flatten).headD false = _
  simp only [frameAt, undelimitBlocks_flatten_delimit]
  clear hm
  generalize decodeNat j = n
  induction m generalizing n with
  | nil => simp
  | cons b m ih =>
    cases n with
    | zero => rfl
    | succ n => simpa using ih n

private theorem countCheck_normList_iff {x : List Bool} {T : List ℕ}
    (hT : bitDecode (α := List ℕ) x = some T) :
    FrameCount.countCheck false (normList x) [true, true] = true ↔ T.Nodup := by
  rw [normList_of_decode hT]
  change FrameCount.countCheck false ((T.map encodeNat).map delimit).flatten [true, true] = true ↔
    _
  simp only [FrameCount.countCheck, undelimitBlocks_flatten_delimit, List.all_eq_true,
    List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, List.length_cons,
    List.length_nil, Nat.zero_add, Nat.reduceAdd, beq_false, Bool.not_eq_true',
    decide_eq_false_iff_not, not_le]
  have hinj : Function.Injective encodeNat := fun a b h => by
    have := congrArg decodeNat h
    simpa only [decode_encodeNat] using this
  simp only [List.count_map_of_injective T encodeNat hinj]
  rw [List.nodup_iff_count_le_one]
  constructor
  · intro h a
    by_cases ha : a ∈ T
    · exact Nat.lt_succ_iff.mp (h a ha)
    · simp [List.count_eq_zero.mpr ha]
  · intro h a _
    exact Nat.lt_succ_of_le (h a)

-- Projections out of the raw input-witness pair `s = delimit x ++ w`.
private def fldA (s : List Bool) : List Bool := firstFrame (firstFrame s)
private def fldA0 (s : List Bool) : List Bool := firstFrame (afterFrame (firstFrame s))
private def fldS (s : List Bool) : List Bool :=
  firstFrame (afterFrame (afterFrame (firstFrame s)))
private def fldK (s : List Bool) : List Bool :=
  afterFrame (afterFrame (afterFrame (firstFrame s)))
private def witM (s : List Bool) : List Bool := firstFrame (afterFrame s)
private def witT (s : List Bool) : List Bool := afterFrame (afterFrame s)

private theorem polyFldA : IsPolyTime fldA := polyFirstFrame.comp polyFirstFrame
private theorem polyFldA0 : IsPolyTime fldA0 :=
  (polyFirstFrame.comp polyAfterFrame).comp polyFirstFrame
private theorem polyFldS : IsPolyTime fldS :=
  ((polyFirstFrame.comp polyAfterFrame).comp polyAfterFrame).comp polyFirstFrame
private theorem polyFldK : IsPolyTime fldK :=
  ((polyFirstFrame.comp polyAfterFrame).comp polyAfterFrame).comp polyAfterFrame
private theorem polyWitM : IsPolyTime witM := polyAfterFrame.comp polyFirstFrame
private theorem polyWitT : IsPolyTime witT := polyAfterFrame.comp polyAfterFrame

private def decOk (s : List Bool) : Bool :=
  (bitDecode (α := ConstrainedPartitionInstance) (firstFrame s)).isSome &&
    (bitDecode (α := List Bool × List ℕ) (afterFrame s)).isSome

private def wfOk (s : List Bool) : Bool :=
  allF (fun _ a => !a.isEmpty) [] (fldA s) &&
    frameLt (fldA0 s) (fldA s) &&
    allF (fun xA a => frameLt a xA) (fldA s) (fldS s) &&
    !(fldK s).isEmpty

private def partOk (s : List Bool) : Bool :=
  SSVerify.ssCheck (Partition.reduceToSubsetSum (fldA s)) (unframeBits (witM s))

private def sideOk (s : List Bool) : Bool :=
  frameCountEq (fldK s) (witT s) &&
    allF (fun xS t => anyF (fun t' b => decide (decodeNat t' = decodeNat b)) t xS)
      (fldS s) (witT s) &&
    allF (fun ctx t =>
      (frameAt t (afterFrame ctx)).headD false == (firstFrame ctx).headD false)
      (delimit (frameAt (fldA0 s) (witM s)) ++ witM s) (witT s) &&
    FrameCount.countCheck false (normList (witT s)) [true, true]

private def verifyRaw (s : List Bool) : Bool :=
  decOk s && wfOk s && partOk s && sideOk s

private def verify (q : List Bool × List Bool) : Bool :=
  verifyRaw (delimit q.1 ++ q.2)

private theorem polyDecOk : IsPolyTime decOk := by
  have hInst : PolyDecodable ConstrainedPartitionInstance :=
    polyDecodable_prod (polyDecodable_list polyDecodable_nat)
      (polyDecodable_prod polyDecodable_nat
        (polyDecodable_prod (polyDecodable_list polyDecodable_nat) polyDecodable_nat))
  have hWit : PolyDecodable (List Bool × List ℕ) :=
    polyDecodable_prod (polyDecodable_list polyDecodable_bool)
      (polyDecodable_list polyDecodable_nat)
  exact combine Bool.and (hInst firstFrame polyFirstFrame) (hWit afterFrame polyAfterFrame)

private theorem polyWfOk : IsPolyTime wfOk := by
  have h1 : IsPolyTime fun s => allF (fun _ a => !a.isEmpty) [] (fldA s) :=
    polyAllF (polyNotB (polyAfterFrame.comp polyIsEmpty)) (polyConst []) polyFldA
  have h2 : IsPolyTime fun s => frameLt (fldA0 s) (fldA s) :=
    polyFrameLt polyFldA0 polyFldA
  have h3 : IsPolyTime fun s => allF (fun xA a => frameLt a xA) (fldA s) (fldS s) :=
    polyAllF (P := fun xA a => frameLt a xA) (polyFrameLt polyAfterFrame polyFirstFrame)
      polyFldA polyFldS
  have h4 : IsPolyTime fun s => !(fldK s).isEmpty :=
    polyNotB (polyFldK.comp polyIsEmpty)
  exact combine Bool.and (combine Bool.and (combine Bool.and h1 h2) h3) h4

private theorem polyPartOk : IsPolyTime partOk :=
  (polyPair (polyFldA.comp Partition.MembershipMachine.isPolyTime_reduceToSubsetSum)
    (polyWitM.comp (polyBlocks _ _ _))).comp isPolyTime_ssCheck

private theorem polySideOk : IsPolyTime sideOk := by
  have h1 : IsPolyTime fun s => frameCountEq (fldK s) (witT s) :=
    polyFrameCountEq polyFldK polyWitT
  have hEq : IsPolyTime fun u => decide (decodeNat (firstFrame u) = decodeNat (afterFrame u)) :=
    polyNatEq polyFirstFrame polyAfterFrame
  have hMem : IsPolyTime fun u =>
      anyF (fun t' b => decide (decodeNat t' = decodeNat b)) (afterFrame u) (firstFrame u) :=
    polyAnyF hEq polyAfterFrame polyFirstFrame
  have h2 : IsPolyTime fun s =>
      allF (fun xS t => anyF (fun t' b => decide (decodeNat t' = decodeNat b)) t xS)
        (fldS s) (witT s) :=
    polyAllF hMem polyFldS polyWitT
  have hSame : IsPolyTime fun u =>
      (frameAt (afterFrame u) (afterFrame (firstFrame u))).headD false ==
        (firstFrame (firstFrame u)).headD false :=
    combine (· == ·)
      (polyHead (polyFrameAt polyAfterFrame (polyFirstFrame.comp polyAfterFrame)))
      (polyHead (polyFirstFrame.comp polyFirstFrame))
  have h3 : IsPolyTime fun s =>
      allF (fun ctx t =>
        (frameAt t (afterFrame ctx)).headD false == (firstFrame ctx).headD false)
        (delimit (frameAt (fldA0 s) (witM s)) ++ witM s) (witT s) :=
    polyAllF hSame (polyPack (polyFrameAt polyFldA0 polyWitM) polyWitM) polyWitT
  have h4 : IsPolyTime fun s =>
      FrameCount.countCheck false (normList (witT s)) [true, true] :=
    (polyPair (polyWitT.comp polyNormList) (polyConst [true, true])).comp
      (FrameCount.isPolyTime_countCheck false)
  exact combine Bool.and (combine Bool.and (combine Bool.and h1 h2) h3) h4

private theorem polyVerifyRaw : IsPolyTime verifyRaw :=
  combine Bool.and (combine Bool.and (combine Bool.and polyDecOk polyWfOk) polyPartOk) polySideOk

private theorem polyVerify : IsPolyTime verify := by
  let unpack (u : List Bool) :=
    delimit (unframeBits (firstFrame u)) ++ unframeBits (afterFrame u)
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hUnpack : IsPolyTime unpack := polyPack (polyFirstFrame.comp hu) (polyAfterFrame.comp hu)
  have hRaw : IsPolyTime fun u => [verifyRaw (unpack u)] :=
    (hUnpack.comp polyVerifyRaw).comp isPolyTime_singleton
  refine polyEncoded hRaw ?_
  rintro ⟨x, w⟩
  change [verifyRaw (delimit (unframeBits (firstFrame (delimit (bitEncode x) ++ bitEncode w))) ++
    unframeBits (afterFrame (delimit (bitEncode x) ++ bitEncode w)))] = [verify (x, w)]
  simp [firstFrame_delimit, afterFrame_delimit, unframeBits_encode, verify]

private theorem verify_decoded {x w : List Bool} {A : PartitionInstance} {a₀ : ℕ}
    {S : List ℕ} {K : ℕ} {m : List Bool} {T : List ℕ}
    (hx : bitDecode (α := ConstrainedPartitionInstance) x = some (A, a₀, S, K))
    (hw : bitDecode (α := List Bool × List ℕ) w = some (m, T)) :
    verify (x, w) = true ↔
      WellFormed (A, a₀, S, K) ∧
      (SSVerify.pick A m).sum * 2 = A.sum ∧
      T.length = K ∧
      (∀ t ∈ T, t ∈ S) ∧
      (∀ t ∈ T, m.getD t false = m.getD a₀ false) ∧
      T.Nodup := by
  obtain ⟨hxA, hr1⟩ := decode_pair_fields hx
  obtain ⟨hxa0, hr2⟩ := decode_pair_fields hr1
  obtain ⟨hxS, hxK⟩ := decode_pair_fields hr2
  obtain ⟨hwM, hwT⟩ := decode_pair_fields hw
  have ha0 : decodeNat (firstFrame (afterFrame x)) = a₀ := Option.some.inj hxa0
  have hK : decodeNat (afterFrame (afterFrame (afterFrame x))) = K := Option.some.inj hxK
  have hdec : decOk (delimit x ++ w) = true := by
    simp [decOk, hx, hw]
  have hpos (p : List Bool) : (!p.isEmpty) = true ↔ 0 < decodeNat p := by
    cases p with
    | nil => simp [decodeNat_eq_zero_iff]
    | cons b p =>
      have hne : decodeNat (b :: p) ≠ 0 :=
        mt (decodeNat_eq_zero_iff (b :: p)).mp (List.cons_ne_nil b p)
      simp only [List.isEmpty_cons, Bool.not_false, true_iff]
      omega
  have hwf : wfOk (delimit x ++ w) = true ↔ WellFormed (A, a₀, S, K) := by
    have h1 : allF (fun _ a => !a.isEmpty) [] (firstFrame x) =
        A.all fun a => decide (0 < a) := by
      refine allF_decode hxA fun b a hb => ?_
      have hba : decodeNat b = a := Option.some.inj hb
      rw [Bool.eq_iff_iff, hpos, hba, decide_eq_true_eq]
    have h2 : frameLt (firstFrame (afterFrame x)) (firstFrame x) = decide (a₀ < A.length) := by
      rw [frameLt_decode hxA, ha0]
    have h3 : allF (fun xA a => frameLt a xA) (firstFrame x)
        (firstFrame (afterFrame (afterFrame x))) = S.all fun a => decide (a < A.length) := by
      refine allF_decode hxS fun b a hb => ?_
      have hba : decodeNat b = a := Option.some.inj hb
      rw [frameLt_decode hxA, hba]
    have h4 : (!(afterFrame (afterFrame (afterFrame x))).isEmpty) = true ↔ 0 < K := by
      rw [hpos, hK]
    simp only [wfOk, fldA, fldA0, fldS, fldK, firstFrame_delimit, Bool.and_eq_true,
      h1, h2, h3, h4, List.all_eq_true, decide_eq_true_eq, WellFormed, and_assoc]
  have hpart : partOk (delimit x ++ w) = true ↔ (SSVerify.pick A m).sum * 2 = A.sum := by
    have h2 : unframeBits (firstFrame w) = m := by
      rw [encode_of_decode_list_bool hwM, unframeBits_encode]
    simp only [partOk, fldA, witM, firstFrame_delimit, afterFrame_delimit, h2,
      Partition.reduceToSubsetSum, hxA, SSVerify.ssCheck_encode, sum_pick_double]
  have hside : sideOk (delimit x ++ w) = true ↔
      T.length = K ∧ (∀ t ∈ T, t ∈ S) ∧
        (∀ t ∈ T, m.getD t false = m.getD a₀ false) ∧ T.Nodup := by
    have h1 : frameCountEq (afterFrame (afterFrame (afterFrame x))) (afterFrame w) =
        decide (T.length = K) := by
      rw [frameCountEq_decode hwT, hK]
    have h2 : allF (fun xS t => anyF (fun t' b => decide (decodeNat t' = decodeNat b)) t xS)
        (firstFrame (afterFrame (afterFrame x))) (afterFrame w) =
        T.all fun t => S.any fun s => decide (t = s) := by
      refine allF_decode hwT fun b t hb => ?_
      have hbt : decodeNat b = t := Option.some.inj hb
      refine anyF_decode hxS fun c s hc => ?_
      have hcs : decodeNat c = s := Option.some.inj hc
      rw [hbt, hcs]
    have h2' : (∀ t ∈ T, ∃ s ∈ S, t = s) ↔ (∀ t ∈ T, t ∈ S) := by
      constructor
      · intro h t ht
        obtain ⟨s, hs, rfl⟩ := h t ht
        exact hs
      · intro h t ht
        exact ⟨t, h t ht, rfl⟩
    have h3 : allF (fun ctx t =>
        (frameAt t (afterFrame ctx)).headD false == (firstFrame ctx).headD false)
        (delimit (frameAt (firstFrame (afterFrame x)) (firstFrame w)) ++ firstFrame w)
        (afterFrame w) = T.all fun t => m.getD t false == m.getD a₀ false := by
      refine allF_decode hwT fun b t hb => ?_
      have hbt : decodeNat b = t := Option.some.inj hb
      simp only [firstFrame_delimit, afterFrame_delimit, headD_frameAt_list_bool hwM, hbt, ha0]
    have h4 := countCheck_normList_iff hwT
    simp only [sideOk, fldK, fldS, fldA0, witM, witT, firstFrame_delimit,
      afterFrame_delimit, Bool.and_eq_true, h1, h2, h3, h4, decide_eq_true_eq,
      List.all_eq_true, List.any_eq_true, beq_iff_eq, h2', and_assoc]
  simp only [verify, verifyRaw, Bool.and_eq_true, hdec, true_and, hwf, hpart, hside, and_assoc]

private theorem decoded_lengths_le {x : List Bool} {A : PartitionInstance} {a₀ : ℕ}
    {S : List ℕ} {K : ℕ}
    (hx : bitDecode (α := ConstrainedPartitionInstance) x = some (A, a₀, S, K)) :
    A.length ≤ x.length ∧ S.length ≤ x.length := by
  obtain ⟨pA, r1, hx1, hpA, hr1⟩ := decoded_pair_parts hx
  obtain ⟨pa0, r2, hr1e, -, hr2⟩ := decoded_pair_parts hr1
  obtain ⟨pS, pK, hr2e, hpS, -⟩ := decoded_pair_parts hr2
  have hA := decoded_list_length_le hpA
  have hS := decoded_list_length_le hpS
  have hlen1 := congrArg List.length hx1
  have hlen2 := congrArg List.length hr1e
  have hlen3 := congrArg List.length hr2e
  simp only [List.length_append, length_delimit] at hlen1 hlen2 hlen3
  omega

private theorem membership : constrainedPartitionDec ∈ NP := by
  classical
  refine ⟨Polynomial.C 2 * Polynomial.X ^ 2 + Polynomial.C 7 * Polynomial.X + Polynomial.C 1,
    verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := ConstrainedPartitionInstance) x with
  | none =>
    simp only [constrainedPartitionDec, hx, Bool.false_eq_true, false_iff]
    rintro ⟨w, -, hvw⟩
    simp [verify, verifyRaw, decOk, hx] at hvw
  | some i =>
    rcases i with ⟨A, a₀, S, K⟩
    simp only [constrainedPartitionDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hwf, A', hA', hbal, hcard⟩
      have hlen := decoded_lengths_le hx
      let F := S.toFinset.filter fun a => (a ∈ A' ↔ a₀ ∈ A')
      let m := setMask A.length A'
      let T := F.toList.take K
      have hcard' : K ≤ F.card := hcard
      have hTlen : T.length = K := by simp [T, hcard']
      have hTnodup : T.Nodup := (Finset.nodup_toList F).take
      have hTmem : ∀ t ∈ T, t ∈ S ∧ (t ∈ A' ↔ a₀ ∈ A') := by
        intro t ht
        have h1 : t ∈ F := Finset.mem_toList.mp (List.mem_of_mem_take ht)
        simpa [F, Finset.mem_filter, List.mem_toFinset] using h1
      have hTle : T.length ≤ x.length := by
        calc T.length = K := hTlen
          _ ≤ F.card := hcard
          _ ≤ S.toFinset.card := Finset.card_le_card (Finset.filter_subset _ _)
          _ ≤ S.length := List.toFinset_card_le S
          _ ≤ x.length := hlen.2
      have hTlt : ∀ t ∈ T, t < x.length := fun t ht =>
        (hwf.2.2.1 t (hTmem t ht).1).trans_le hlen.1
      refine ⟨bitEncode (m, T), ?_, ?_⟩
      · have hbm : (bitEncode m).length = 3 * A.length := by
          rw [length_bitEncode_bits, length_setMask]
        have hbT : (bitEncode T).length ≤ x.length * (2 * x.length + 1) :=
          bounded_nat_list_encode_length_le T x.length hTle hTlt
        change (delimit (bitEncode m) ++ bitEncode T).length ≤ _
        simp only [List.length_append, length_delimit, hbm, Polynomial.eval_add,
          Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
        nlinarith [hlen.1]
      · rw [verify_decoded hx (bitDecode_bitEncode (m, T))]
        refine ⟨hwf, ?_, hTlen, fun t ht => (hTmem t ht).1, ?_, hTnodup⟩
        · rw [sum_pick_eq_sum_maskSet, maskSet_setMask hA']
          exact (sum_eq_sdiff_iff A hA').mp hbal
        · intro t ht
          have htA : t < A.length := hwf.2.2.1 t (hTmem t ht).1
          rw [getD_setMask A' htA, getD_setMask A' hwf.2.1, decide_eq_decide]
          exact (hTmem t ht).2
    · rintro ⟨w, -, hvw⟩
      cases hw : bitDecode (α := List Bool × List ℕ) w with
      | none =>
        simp [verify, verifyRaw, decOk, hw] at hvw
      | some mt =>
        rcases mt with ⟨m, T⟩
        rw [verify_decoded hx hw] at hvw
        obtain ⟨hwf, hbal, hTlen, hTsub, hTsame, hTnodup⟩ := hvw
        refine ⟨hwf, maskSet A.length m, maskSet_subset _ _, ?_, ?_⟩
        · rw [sum_eq_sdiff_iff A (maskSet_subset _ _), ← sum_pick_eq_sum_maskSet]
          exact hbal
        · have hsub : T.toFinset ⊆
              S.toFinset.filter fun a =>
                (a ∈ maskSet A.length m ↔ a₀ ∈ maskSet A.length m) := by
            intro t ht
            have htT : t ∈ T := List.mem_toFinset.mp ht
            have htS : t ∈ S := hTsub t htT
            have htA : t < A.length := hwf.2.2.1 t htS
            simp only [Finset.mem_filter, List.mem_toFinset, maskSet, Finset.mem_range,
              htS, htA, hwf.2.1, true_and]
            rw [hTsame t htT]
          calc K = T.length := hTlen.symm
            _ = T.toFinset.card := (List.toFinset_card_of_nodup hTnodup).symm
            _ ≤ _ := Finset.card_le_card hsub

/-- **CONSTRAINED PARTITION is NP-complete.** Source: Crescenzi and Kann, MAXIMUM CONSTRAINED
PARTITION; Zuckerman (1996), problem 20. The special case `a₀ ∈ S`, `K = 1` is PARTITION, Garey
and Johnson (1979), [SP12]. -/
public theorem constrainedPartition_npComplete :
    constrainedPartitionDec ∈ MetaMathlibExt.ComplexityTheory.NP ∧
      ∀ L : MetaMathlibExt.ComplexityTheory.DecisionProblem,
        L ∈ MetaMathlibExt.ComplexityTheory.NP →
          Cslib.CookLevin.PolyManyOneRed L constrainedPartitionDec :=
  ⟨membership, hardness⟩

end MetaMathlibExt.Complexity.NPComplete.ConstrainedPartition
