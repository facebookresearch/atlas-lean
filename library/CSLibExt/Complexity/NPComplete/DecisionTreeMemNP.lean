/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.DecisionTreeDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# DECISION TREE belongs to NP

This module proves `decisionTree_mem_NP`. An instance `(n, T, K)` has the objects
`0, …, n - 1`, the tests `T` (test `t` sends object `x` to entry `x` of the `t`-th listed
Boolean vector) and a bound `K`. A certificate describes a decision tree as a table of nodes
`0, …, N - 1`, with the root at node `0`. Node by node it lists whether the node is a leaf, its
label (its object for a leaf, its test otherwise), its two children, its depth and its set of
objects as a mask with one Boolean for each object. It also holds the lists `0, …, N - 1` and
`0, …, n - 1`, each checked as a list that starts at `0`, goes up by one at each step and is
followed by its length, and a slack.

The check asks that the root has depth `0` and selects every object, and that every node `k`
passes its own check (`nodeOk`): a leaf's mask selects exactly its object; an internal node has
a listed test `t` and two children of larger index, one level deeper, whose masks select the
objects of its own mask with `t` false and with `t` true. The depths of the leaves and the slack
add up to `K`.

`check_sound` unfolds the table into a tree from the root, which identifies the objects of each
node's mask; each object reaches a leaf labelled by itself, at most one object per leaf, so the
external path length is at most the sum of the depths of the leaves. `check_complete` lists the
subtrees of a decision tree in preorder (`flat`): a tree that identifies a set has one leaf for
each of its objects, so `2n - 1` nodes. With no test, only a leaf identifies a set, so then
`n = 1`; otherwise `n` is the length of a test. A yes-instance `x` therefore has a certificate of
at most `200 (|x| + 1)²` bits.

`checkRaw` reads the check on raw bit strings with the loops over frames of
`Cslib.Complexity.PolynomialEncoding.FrameLoop` and its lookup `frameAt`; it reads consecutive
entries of the two lists of indices in lockstep by pairing a list with itself shifted by one
entry. The sum of the depths of the leaves and the slack is checked by the SUBSET-SUM verifier
`Cslib.Complexity.Karp.SSVerify.ssCheck` on the list of depths followed by the slack, the target
`K` and the mask that selects the leaves and the slack; each step of a list of indices and each
child's depth `a + 1 = b` go through the same verifier.

The helpers in the section of helpers adapted from other modules, and some of the checks on lists,
restate private declarations of
`CSLibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraphMemNP`,
`CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop`,
`CSLibExt.Complexity.NPComplete.EnvyFreeAllocation.Membership` (whose `normList` follows
`CSLibExt.Computability.Complexity.Karp.CardinalitySubsetSum`),
`CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`,
`CSLibExt.Complexity.Parameterized.PermutationConsensusBlockMedian.Internal.Certificate`,
`MathlibExt.Combinatorics.Coding.CycleShannonBoundsBpz2026CycleNineteenConstruction` and
`CSLibExt.Complexity.NPComplete.FlowShopScheduling.Membership`; each one names its source.

Source: derived here.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.DecisionTree

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.Karp.SSVerify (pick ssCheck)
open Cslib.Complexity.FramedCNF (normalizeNat)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open Cslib.Complexity.PolynomialEncoding.StreamScan (blocks blocks_frame unframeBits)

/-! ### Helpers adapted from other modules

Each of these restates, or closely adapts, a private declaration of another module, named in its
note.
-/

-- Copy of the private `frames_of_decode` of
-- `CSLibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraphMemNP`, which adapts the private
-- `blocks_of_decode` of `CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop`.
private theorem frames_of_decode {α : Type} [BitstringEncoding α] {w : List Bool} {C : List α}
    (h : bitDecode (α := List α) w = some C) :
    ∃ bs : List (List Bool), w = (bs.map delimit).flatten ∧
      List.Forall₂ (fun b a => bitDecode (α := α) b = some a) bs C := by
  change (undelimitBlocks w).bind (List.mapM bitDecode) = some C at h
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨bs, Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hb,
    List.mapM_eq_some_iff_forall₂.mp hm⟩

-- The converse of `frames_of_decode`.
private theorem decode_frames {α : Type} [BitstringEncoding α] {bs : List (List Bool)} {C : List α}
    (h : List.Forall₂ (fun b a => bitDecode (α := α) b = some a) bs C) :
    bitDecode (α := List α) (bs.map delimit).flatten = some C := by
  change (undelimitBlocks (bs.map delimit).flatten).bind (List.mapM bitDecode) = some C
  rw [undelimitBlocks_flatten_delimit, Option.bind_some]
  exact List.mapM_eq_some_iff_forall₂.mpr h

-- The private `decodeNat_eq_of_decode` of
-- `CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`.
private theorem nat_decode {p : List Bool} {a : ℕ} (h : bitDecode (α := ℕ) p = some a) :
    decodeNat p = a := Option.some.inj h

-- Copy of the private `size_decodeNat_le` of
-- `CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`.
private theorem size_decodeNat_le (p : List Bool) : (decodeNat p).size ≤ p.length + 1 := by
  rw [← BinaryNatEncoding.length_encodeNat,
    ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
  exact Cslib.Complexity.FramedCNF.length_normalizeNat_le p

-- Copy of the private `length_encode_list_le` of
-- `CSLibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraphMemNP`; the private
-- `list_encode_le` of
-- `CSLibExt.Complexity.Parameterized.PermutationConsensusBlockMedian.Internal.Certificate` has
-- the same statement.
private theorem length_encode_list_le {α : Type} [BitstringEncoding α] (m : ℕ) :
    ∀ C : List α, (∀ e ∈ C, (bitEncode e).length ≤ m) →
      (bitEncode C).length ≤ C.length * (2 * m + 1)
  | [], _ => by simp only [List.length_nil, Nat.zero_mul]; rfl
  | e :: C, h => by
    have he := h e List.mem_cons_self
    have hC := length_encode_list_le m C fun f hf => h f (List.mem_cons_of_mem _ hf)
    change (delimit (bitEncode e) ++ bitEncode C).length ≤ _
    simp only [List.length_append, length_delimit, List.length_cons, Nat.add_mul]
    omega

-- Normalize every framed binary payload of a raw list. Copy of the private `normList` of
-- `CSLibExt.Complexity.NPComplete.EnvyFreeAllocation.Membership`, which follows the private
-- `normList` of `CSLibExt.Computability.Complexity.Karp.CardinalitySubsetSum`.
private def normList : List Bool → List Bool :=
  blocks [] (fun b => [true, b]) (fun l => if l = some false then [true, true, false] else [false])

-- The private `polyNormList` of `CSLibExt.Complexity.NPComplete.EnvyFreeAllocation.Membership`.
private theorem polyNormList : IsPolyTime normList :=
  Cslib.Complexity.PolynomialEncoding.StreamScan.polyBlocks _ _ _

-- Adapted from the private `normList_frames` of
-- `CSLibExt.Complexity.NPComplete.EnvyFreeAllocation.Membership`.
private theorem normList_frames (ps : List (List Bool)) :
    normList (ps.map delimit).flatten =
      ((ps.map Cslib.Complexity.FramedCNF.normalizeNat).map delimit).flatten := by
  induction ps with
  | nil => simp [normList]
  | cons p ps ih =>
    unfold normList at ih ⊢
    simp only [List.map_cons, List.flatten_cons]
    rw [blocks_frame, ih, List.nil_append]
    congr 1
    unfold Cslib.Complexity.FramedCNF.normalizeNat
    split <;> simp_all [Cslib.Complexity.DenseSAT.Converter.delimit_eq]

/-! ### Checks on lists

General checks on lists: consecutive entries, the list `0, 1, …, m - 1`, and masked sums.
-/

/-- On two lists of equal length, a test holds on every pair of their zip exactly when it holds on
the entries at every position, read with `List.getD` and any defaults. -/
private theorem all_zip_eq_true_iff {α β : Type*} {f : α × β → Bool} {L : List α} {M : List β}
    (a : α) (b : β) (hl : L.length = M.length) :
    (L.zip M).all f = true ↔ ∀ k < L.length, f (L.getD k a, M.getD k b) = true := by
  rw [List.all_eq_true]
  constructor
  · intro h k hk
    have hm := h _ (List.getElem_mem (by simp; omega : k < (L.zip M).length))
    rw [List.getD_eq_getElem _ _ hk, List.getD_eq_getElem _ _ (by omega)]
    simpa using hm
  · intro h q hq
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hq
    simp only [List.length_zip] at hk
    have := h k (by omega)
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at this
    simpa using this

-- Same statement as the private `getD_map_of_lt` of
-- `MathlibExt.Combinatorics.Coding.CycleShannonBoundsBpz2026CycleNineteenConstruction`.
/-- Below the length of a list, reading an entry of the mapped list is mapping the entry, whatever
the defaults. -/
private theorem getD_map_of_lt {α β : Type*} {L : List α} {g : α → β} {k : ℕ} (hk : k < L.length)
    (a : α) (b : β) : (L.map g).getD k b = g (L.getD k a) := by
  rw [List.getD_eq_getElem _ _ (by simpa using hk), List.getD_eq_getElem _ _ hk]
  simp

/-- **Consecutive entries of a list.** `chainTo Q L z` says that `L` is not empty and that `Q`
holds on every two consecutive entries of `L` followed by `z`: on `(L₀, L₁)`, …,
`(L_{k-2}, L_{k-1})` and `(L_{k-1}, z)` for `L = [L₀, …, L_{k-1}]`. It is written as the test of
the zip of `L` with `L` shifted by one entry, as `chainToRaw` reads it on frames. -/
private def chainTo {α : Type*} (Q : α → α → Bool) (L : List α) (z : α) : Bool :=
  decide (L.length = (L.tail ++ [z]).length) && (L.zip (L.tail ++ [z])).all fun q => Q q.1 q.2

/-- `chainTo Q L z` holds exactly when `L` is not empty and `Q` holds on the entries of `L`
followed by `z` at every two consecutive positions. -/
private theorem chainTo_eq_true_iff {α : Type*} {Q : α → α → Bool} {L : List α} {z : α} (d : α) :
    chainTo Q L z = true ↔
      L ≠ [] ∧ ∀ k < L.length, Q (L.getD k d) ((L ++ [z]).getD (k + 1) d) = true := by
  cases L with
  | nil => simp [chainTo]
  | cons a L =>
    have hl : (a :: L).length = ((a :: L).tail ++ [z]).length := by simp
    rw [chainTo, decide_eq_true hl, Bool.true_and, all_zip_eq_true_iff d d hl]
    simp only [ne_eq, reduceCtorEq, not_false_eq_true, true_and]
    refine forall_congr' fun k => imp_congr_right fun hk => ?_
    rw [List.tail_cons, List.cons_append, List.getD_cons_succ]

/-- **The list `0, 1, …, m - 1`.** `isRange L m` says that `L` starts at `0`, goes up by one at
each step and is followed by `m`. -/
private def isRange (L : List ℕ) (m : ℕ) : Bool :=
  decide (L.headD 0 = 0) && chainTo (fun a b => decide (a + 1 = b)) L m

/-- `isRange L m` holds exactly when `m` is positive and `L` is `0, 1, …, m - 1`. -/
private theorem isRange_eq_true_iff {L : List ℕ} {m : ℕ} :
    isRange L m = true ↔ 0 < m ∧ L = List.range m := by
  constructor
  · intro h
    simp only [isRange, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨h₀, h⟩ := h
    obtain ⟨hne, hstep⟩ := (chainTo_eq_true_iff 0).mp h
    have hpos := List.length_pos_of_ne_nil hne
    have hval : ∀ k < L.length, L.getD k 0 = k := by
      intro k hk
      induction k with
      | zero =>
        cases L with
        | nil => exact absurd rfl hne
        | cons a L => simpa using h₀
      | succ k ih =>
        have hs := hstep k (by omega)
        rw [List.getD_append _ _ _ _ (by omega)] at hs
        simp only [decide_eq_true_eq] at hs
        rw [← hs, ih (by omega)]
    have hlast := hstep (L.length - 1) (by omega)
    rw [List.getD_append_right _ _ _ _ (by omega), hval _ (by omega)] at hlast
    simp only [Nat.sub_add_cancel hpos, Nat.sub_self, List.getD_cons_zero,
      decide_eq_true_eq] at hlast
    refine ⟨by omega, List.ext_getElem (by simp; omega) fun k hk _ => ?_⟩
    have := hval k hk
    rw [List.getD_eq_getElem _ _ hk] at this
    simp [this]
  · rintro ⟨hm, rfl⟩
    simp only [isRange, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨by cases m <;> simp [List.range_succ_eq_map], (chainTo_eq_true_iff 0).mpr
      ⟨by simp; omega, fun k hk => ?_⟩⟩
    simp only [List.length_range] at hk
    rw [List.getD_eq_getElem _ _ (by simpa using hk)]
    by_cases hk' : k + 1 < m
    · rw [List.getD_append _ _ _ _ (by simpa using hk'),
        List.getD_eq_getElem _ _ (by simpa using hk')]
      simp
    · rw [List.getD_append_right _ _ _ _ (by simp; omega)]
      simp only [List.length_range, show k + 1 - m = 0 by omega, List.getD_cons_zero,
        List.getElem_range, decide_eq_true_eq]
      omega

/-- The numbers of `L` that the mask `m` selects add up to the sum, over the positions of `L`, of
the entries whose mask bit is `true`; positions beyond the end of `m` count as `false`. -/
private theorem sum_pick_eq_sum_range : ∀ (L : List ℕ) (m : List Bool),
    (pick L m).sum = ∑ i ∈ Finset.range L.length, if m.getD i false then L.getD i 0 else 0
  | [], _ => by simp [pick]
  | a :: L, m => by
    rw [Cslib.Complexity.Karp.SSVerify.sum_pick_cons, sum_pick_eq_sum_range L m.tail,
      List.length_cons, Finset.sum_range_succ']
    cases m <;> simp [add_comm]

-- Same statement as the private `encodeSS_eq` of
-- `CSLibExt.Complexity.NPComplete.EnvyFreeAllocation.Membership`, proved from the public
-- `Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap`.
/-- The SUBSET-SUM encoding of the numbers `as` and the target `t` is the self-delimiting form of
the binary code of `t` followed by the encoding of `as`. -/
private theorem encodeSS_eq_delimit_append (as : List ℕ) (t : ℕ) :
    Cslib.Complexity.Karp.encodeSS as t = delimit (encodeNat t) ++ bitEncode as := by
  rw [Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap]
  rfl

/-- **The SUBSET-SUM verifier on a raw target and encoded numbers.** On the self-delimiting form
of the normalized raw target `t` followed by the encoding of the numbers `L`, the SUBSET-SUM
verifier accepts the mask `w` exactly when the numbers of `L` that `w` selects add up to the value
of `t`. -/
private theorem ssCheck_delimit_normalizeNat_append (t : List Bool) (L : List ℕ) (w : List Bool) :
    ssCheck (delimit (normalizeNat t) ++ bitEncode L) w =
      decide ((pick L w).sum = decodeNat t) := by
  have hd : Cslib.Complexity.Karp.SSVerify.decodeSS (delimit (normalizeNat t) ++ bitEncode L) =
      some (L, decodeNat t) := by
    rw [Cslib.Complexity.Karp.SSVerify.decodeSS_eq_some, encodeSS_eq_delimit_append,
      Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
  unfold ssCheck
  rw [hd]
  exact beq_eq_decide _ _

-- Adapted from the private `polyNatAdd` of
-- `CSLibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraphMemNP`.
/-- **`a + b = c` on raw numbers is polynomial-time.** It is decided by the SUBSET-SUM verifier on
the numbers `a` and `b`, the target `c` and the mask that selects both numbers. -/
private theorem polyNatAddEq {a b c : List Bool → List Bool} (ha : IsPolyTime a) (hb : IsPolyTime b)
    (hc : IsPolyTime c) :
    IsPolyTime fun s => decide (decodeNat (a s) + decodeNat (b s) = decodeNat (c s)) := by
  have hn := Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat
  have hin : IsPolyTime fun s => delimit (normalizeNat (c s)) ++
      (delimit (normalizeNat (a s)) ++ delimit (normalizeNat (b s))) :=
    polyPack (hc.comp hn) (polyPack (ha.comp hn)
      ((hb.comp hn).comp Cslib.Complexity.PolynomialEncoding.StreamScan.polyDelimit))
  have h := (Cslib.Complexity.PolynomialEncoding.StreamScan.polyPair hin
    (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst [true, true])).comp
      Cslib.Complexity.Karp.isPolyTime_ssCheck
  convert h using 1
  funext s
  have he : delimit (normalizeNat (a s)) ++ delimit (normalizeNat (b s)) =
      bitEncode [decodeNat (a s), decodeNat (b s)] := by
    rw [Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap]
    simp [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
      BinaryNatEncoding.bitEncode_nat]
  simp only [Function.comp_apply, he, ssCheck_delimit_normalizeNat_append]
  simp [pick]

/-- **`a + 1 = b` on raw numbers is polynomial-time**, by `polyNatAddEq`. -/
private theorem polyNatSuccEq {a b : List Bool → List Bool} (ha : IsPolyTime a)
    (hb : IsPolyTime b) :
    IsPolyTime fun s => decide (decodeNat (a s) + 1 = decodeNat (b s)) := by
  have h := polyNatAddEq ha (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst [true]) hb
  have h₁ : decodeNat [true] = 1 := rfl
  simpa [h₁] using h

-- Same statement as the private `dec_eq_nil` of
-- `CSLibExt.Complexity.NPComplete.FlowShopScheduling.Membership`, with another proof.
/-- A raw list that decodes to the empty list is empty. -/
private theorem eq_nil_of_bitDecode_eq_nil {α : Type} [BitstringEncoding α] {xs : List Bool}
    (h : bitDecode (α := List α) xs = some []) : xs = [] := by
  obtain ⟨bs, rfl, hf⟩ := frames_of_decode h
  cases hf
  rfl

/-- The first frame of a raw list that decodes to `a :: L` decodes to `a`. -/
private theorem bitDecode_firstFrame_of_bitDecode_eq_cons {α : Type} [BitstringEncoding α]
    {xs : List Bool} {a : α} {L : List α} (h : bitDecode (α := List α) xs = some (a :: L)) :
    bitDecode (firstFrame xs) = some a := by
  obtain ⟨bs, rfl, hf⟩ := frames_of_decode h
  cases hf with
  | cons hb _ => rwa [List.map_cons, List.flatten_cons, firstFrame_delimit]

/-- The first frame of a raw list of numbers has the value of the first number of the decoded
list, and `0` when that list is empty. -/
private theorem decodeNat_firstFrame {xs : List Bool} {L : List ℕ} (h : bitDecode xs = some L) :
    decodeNat (firstFrame xs) = L.headD 0 := by
  cases L with
  | nil => rw [eq_nil_of_bitDecode_eq_nil h]; rfl
  | cons a L => exact Option.some.inj (bitDecode_firstFrame_of_bitDecode_eq_cons h)

/-- **Consecutive frames of a raw list.** `chainToRaw P c xs z` runs the test `P`, with the
context `c`, on every two consecutive frames of `xs` followed by the frame `z`: it runs the loop
over pairs of frames `all2` on `xs` and on `xs` shifted by one frame, followed by `z`. -/
private def chainToRaw (P : List Bool → List Bool → List Bool → Bool) (c xs z : List Bool) : Bool :=
  all2 P c xs (afterFrame xs ++ delimit z)

/-- On a raw list that decodes to `L` and a raw entry that decodes to `zv`, `chainToRaw` with a
test that reads `Q` on decoded entries is `chainTo Q L zv`. -/
private theorem chainToRaw_eq {α : Type} [BitstringEncoding α]
    {P : List Bool → List Bool → List Bool → Bool} {Q : α → α → Bool} {c xs z : List Bool}
    {L : List α} {zv : α} (hxs : bitDecode (α := List α) xs = some L)
    (hz : bitDecode (α := α) z = some zv)
    (hPQ : ∀ b b' a a', bitDecode (α := α) b = some a → bitDecode (α := α) b' = some a' →
      P c b b' = Q a a') :
    chainToRaw P c xs z = chainTo Q L zv := by
  obtain ⟨bs, rfl, hf⟩ := frames_of_decode hxs
  have hshift : afterFrame (bs.map delimit).flatten ++ delimit z =
      ((bs.tail ++ [z]).map delimit).flatten := by
    cases bs <;> simp
  have hft : List.Forall₂ (fun b a => bitDecode (α := α) b = some a) (bs.tail ++ [z])
      (L.tail ++ [zv]) := by
    refine List.rel_append ?_ (List.Forall₂.cons hz List.Forall₂.nil)
    cases hf with
    | nil => exact List.Forall₂.nil
    | cons _ h => exact h
  rw [chainToRaw, hshift, all2_decode (decode_frames hf) (decode_frames hft) fun x y a b hx hy =>
    hPQ x y a b hx hy]
  rfl

/-- `chainToRaw` is polynomial-time when its test is, read on `delimit c ++ delimit x ++ y`. -/
private theorem polyChainToRaw {P : List Bool → List Bool → List Bool → Bool}
    (hP : IsPolyTime fun s =>
      P (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)))
    {C X Z : List Bool → List Bool} (hC : IsPolyTime C) (hX : IsPolyTime X) (hZ : IsPolyTime Z) :
    IsPolyTime fun s => chainToRaw P (C s) (X s) (Z s) :=
  polyAll2 hP hC hX (Cslib.Complexity.PolynomialEncoding.StreamScan.polyAppend
    (hX.comp polyAfterFrame) (hZ.comp Cslib.Complexity.PolynomialEncoding.StreamScan.polyDelimit))

/-- **The list `0, 1, …, m - 1` on raw bit strings.** `isRangeRaw L m` says that the first frame of
`L` has value `0` and that every two consecutive frames of `L` followed by `m` have values `a` and
`a + 1`. -/
private def isRangeRaw (L m : List Bool) : Bool :=
  decide (decodeNat (firstFrame L) = 0) &&
    chainToRaw (fun _ a b => decide (decodeNat a + 1 = decodeNat b)) [] L m

/-- On a raw list of numbers that decodes to `Ll` and a raw number that decodes to `mv`,
`isRangeRaw` is `isRange Ll mv`. -/
private theorem isRangeRaw_eq {L m : List Bool} {Ll : List ℕ} {mv : ℕ} (hL : bitDecode L = some Ll)
    (hm : bitDecode (α := ℕ) m = some mv) : isRangeRaw L m = isRange Ll mv := by
  rw [isRangeRaw, isRange, decodeNat_firstFrame hL,
    chainToRaw_eq (Q := fun a b => decide (a + 1 = b)) hL hm fun b b' a a' hb hb' => by
      rw [Option.some.inj hb, Option.some.inj hb']]

/-- `isRangeRaw` is polynomial-time. -/
private theorem polyIsRangeRaw {L m : List Bool → List Bool} (hL : IsPolyTime L)
    (hm : IsPolyTime m) :
    IsPolyTime fun s => isRangeRaw (L s) (m s) :=
  combine Bool.and
    (polyNatEq (hL.comp polyFirstFrame)
      (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst []))
    (polyChainToRaw (polyNatSuccEq (polyAfterFrame.comp polyFirstFrame)
      (polyAfterFrame.comp polyAfterFrame))
      (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst []) hL hm)

/-! ### Other helpers -/

private theorem size_le_self (a : ℕ) : a.size ≤ a := Nat.size_le.mpr Nat.lt_two_pow_self

/-! ### The check on decoded instances -/

-- A certificate: the number `N` of nodes, the lists `0, …, N - 1` of nodes and `0, …, n - 1` of
-- objects, and, node by node, whether it is a leaf, its label (its object for a leaf, its test
-- otherwise), its children, its depth and its set of objects as a mask; last, a slack.
private abbrev Certificate :=
  ℕ × List ℕ × List ℕ × List Bool × List ℕ × List (ℕ × ℕ) × List ℕ × List (List Bool) × ℕ

-- The check of node `k`. A leaf's mask selects exactly its object. An internal node has a listed
-- test, two children of larger index below `N`, one level deeper, whose masks select the objects
-- of its own mask that fail and that pass the test.
private def nodeOk (i : DecisionTreeInstance) (N : ℕ) (J : List ℕ) (leafs : List Bool)
    (labs : List ℕ) (kids : List (ℕ × ℕ)) (ds : List ℕ) (masks : List (List Bool)) (k : ℕ) :
    Bool :=
  if leafs.getD k false then
    decide (labs.getD k 0 < i.1) &&
      J.all fun j => (masks.getD k []).getD j false == decide (j = labs.getD k 0)
  else
    decide (labs.getD k 0 < i.2.1.length) && decide (k < (kids.getD k (0, 0)).1) &&
      decide (k < (kids.getD k (0, 0)).2) && decide ((kids.getD k (0, 0)).1 < N) &&
      decide ((kids.getD k (0, 0)).2 < N) &&
      decide (ds.getD k 0 + 1 = ds.getD (kids.getD k (0, 0)).1 0) &&
      decide (ds.getD k 0 + 1 = ds.getD (kids.getD k (0, 0)).2 0) &&
      J.all fun j =>
        ((masks.getD (kids.getD k (0, 0)).1 []).getD j false ==
          ((masks.getD k []).getD j false && !test i (labs.getD k 0) j)) &&
        ((masks.getD (kids.getD k (0, 0)).2 []).getD j false ==
          ((masks.getD k []).getD j false && test i (labs.getD k 0) j))

-- The check of a certificate against a decoded instance `(n, T, K)`.
private def check (i : DecisionTreeInstance) : Certificate → Bool
  | (N, I, J, leafs, labs, kids, ds, masks, s) =>
    i.2.1.all (fun T => decide (T.length = i.1)) && decide (0 < i.2.2) && isRange J i.1 &&
      isRange I N && decide (ds.getD 0 0 = 0) &&
      J.all (fun j => (masks.getD 0 []).getD j false) &&
      I.all (nodeOk i N J leafs labs kids ds masks) &&
      decide ((pick (ds ++ [s]) (leafs ++ [true])).sum = i.2.2)

/-! ### Soundness -/

-- The tree the certificate describes below node `k`, unfolded `f` levels deep.
private def unfold (leafs : List Bool) (labs : List ℕ) (kids : List (ℕ × ℕ)) : ℕ → ℕ → Tree
  | 0, _ => .leaf 0
  | f + 1, k =>
    if leafs.getD k false then .leaf (labs.getD k 0)
    else .node (labs.getD k 0) (unfold leafs labs kids f (kids.getD k (0, 0)).1)
      (unfold leafs labs kids f (kids.getD k (0, 0)).2)

-- The node that object `x` reaches from node `k`, following at most `f` tests.
private def route (i : DecisionTreeInstance) (leafs : List Bool) (labs : List ℕ)
    (kids : List (ℕ × ℕ)) (x : ℕ) : ℕ → ℕ → ℕ
  | 0, k => k
  | f + 1, k =>
    if leafs.getD k false then k
    else route i leafs labs kids x f
      (if test i (labs.getD k 0) x then (kids.getD k (0, 0)).2 else (kids.getD k (0, 0)).1)

-- The objects below `n` that a mask selects.
private def maskSet (n : ℕ) (m : List Bool) : Finset ℕ :=
  (Finset.range n).filter fun j => m.getD j false = true

-- Below a node that passes, the unfolded tree identifies the objects of its mask, its external
-- path length is the sum of the depths of the leaves the objects reach, and each object reaches
-- a leaf labelled by itself.
private theorem sound_aux {i : DecisionTreeInstance} {N : ℕ} {leafs : List Bool} {labs : List ℕ}
    {kids : List (ℕ × ℕ)} {ds : List ℕ} {masks : List (List Bool)}
    (hnode : ∀ k < N, nodeOk i N (List.range i.1) leafs labs kids ds masks k = true) :
    ∀ f k, k < N → N ≤ k + f →
      Identifies i (maskSet i.1 (masks.getD k [])) (unfold leafs labs kids f k) ∧
      externalPathLength (ds.getD k 0) (unfold leafs labs kids f k) =
        ∑ x ∈ maskSet i.1 (masks.getD k []), ds.getD (route i leafs labs kids x f k) 0 ∧
      ∀ x ∈ maskSet i.1 (masks.getD k []), route i leafs labs kids x f k < N ∧
        leafs.getD (route i leafs labs kids x f k) false = true ∧
        labs.getD (route i leafs labs kids x f k) 0 = x := by
  intro f
  induction f with
  | zero => intro k hk hN; omega
  | succ f ih =>
    intro k hk hN
    have h := hnode k hk
    unfold nodeOk at h
    by_cases hl : leafs.getD k false = true
    · -- A leaf: its mask selects exactly its object.
      simp only [hl, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
        List.mem_range, beq_iff_eq] at h
      obtain ⟨ha, hm⟩ := h
      have hS : maskSet i.1 (masks.getD k []) = {labs.getD k 0} := by
        ext j
        simp only [maskSet, Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
        constructor
        · rintro ⟨hj, hj'⟩
          have := hm j hj
          rw [hj'] at this
          exact decide_eq_true_iff.mp this.symm
        · rintro rfl
          exact ⟨ha, by simpa using hm _ ha⟩
      have hu : unfold leafs labs kids (f + 1) k = .leaf (labs.getD k 0) := by
        simp only [unfold, hl, ↓reduceIte]
      have hr : ∀ x, route i leafs labs kids x (f + 1) k = k := by
        intro x
        simp only [route, hl, ↓reduceIte]
      rw [hu, hS]
      refine ⟨rfl, by simp [hr, externalPathLength], fun x hx => ?_⟩
      rw [Finset.mem_singleton] at hx
      subst hx
      rw [hr]
      exact ⟨hk, hl, rfl⟩
    · -- An internal node: its children split its objects by the test.
      simp only [Bool.not_eq_true] at hl
      simp only [hl, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
        List.all_eq_true, List.mem_range, beq_iff_eq] at h
      obtain ⟨⟨⟨⟨⟨⟨⟨hta, hk₀⟩, hk₁⟩, hc₀⟩, hc₁⟩, hd₀⟩, hd₁⟩, hm⟩ := h
      have hS₀ : maskSet i.1 (masks.getD (kids.getD k (0, 0)).1 []) =
          (maskSet i.1 (masks.getD k [])).filter fun x => test i (labs.getD k 0) x = false := by
        ext j
        simp only [maskSet, Finset.mem_filter, Finset.mem_range]
        constructor
        · rintro ⟨hj, hj'⟩
          rw [(hm j hj).1] at hj'
          cases ht : test i (labs.getD k 0) j <;> cases hmj : (masks.getD k []).getD j false <;>
            simp_all
        · rintro ⟨⟨hj, hj'⟩, ht⟩
          rw [(hm j hj).1, hj', ht]
          exact ⟨hj, rfl⟩
      have hS₁ : maskSet i.1 (masks.getD (kids.getD k (0, 0)).2 []) =
          (maskSet i.1 (masks.getD k [])).filter fun x => test i (labs.getD k 0) x = true := by
        ext j
        simp only [maskSet, Finset.mem_filter, Finset.mem_range]
        constructor
        · rintro ⟨hj, hj'⟩
          rw [(hm j hj).2] at hj'
          cases ht : test i (labs.getD k 0) j <;> cases hmj : (masks.getD k []).getD j false <;>
            simp_all
        · rintro ⟨⟨hj, hj'⟩, ht⟩
          rw [(hm j hj).2, hj', ht]
          exact ⟨hj, rfl⟩
      obtain ⟨hid₀, hepl₀, hr₀⟩ := ih _ hc₀ (by omega)
      obtain ⟨hid₁, hepl₁, hr₁⟩ := ih _ hc₁ (by omega)
      rw [hS₀] at hid₀ hepl₀ hr₀
      rw [hS₁] at hid₁ hepl₁ hr₁
      rw [← hd₀] at hepl₀
      rw [← hd₁] at hepl₁
      have hu : unfold leafs labs kids (f + 1) k = .node (labs.getD k 0)
          (unfold leafs labs kids f (kids.getD k (0, 0)).1)
          (unfold leafs labs kids f (kids.getD k (0, 0)).2) := by
        simp only [unfold, hl, Bool.false_eq_true, ↓reduceIte]
      have hroute : ∀ x, route i leafs labs kids x (f + 1) k =
          route i leafs labs kids x f (if test i (labs.getD k 0) x then (kids.getD k (0, 0)).2
            else (kids.getD k (0, 0)).1) := by
        intro x
        simp only [route, hl, Bool.false_eq_true, ↓reduceIte]
      have hsplit : ∀ g : ℕ → ℕ, ∑ x ∈ maskSet i.1 (masks.getD k []), g x =
          ∑ x ∈ (maskSet i.1 (masks.getD k [])).filter
            (fun x => test i (labs.getD k 0) x = false), g x +
          ∑ x ∈ (maskSet i.1 (masks.getD k [])).filter
            (fun x => test i (labs.getD k 0) x = true), g x := by
        intro g
        rw [add_comm, ← Finset.sum_filter_add_sum_filter_not _
          (fun x => test i (labs.getD k 0) x = true)]
        congr 1
      rw [hu]
      refine ⟨⟨hta, hid₀, hid₁⟩, ?_, fun x hx => ?_⟩
      · rw [externalPathLength, hepl₀, hepl₁, hsplit]
        congr 1
        · refine Finset.sum_congr rfl fun x hx => ?_
          simp only [Finset.mem_filter] at hx
          rw [hroute]
          simp only [hx.2, Bool.false_eq_true, ↓reduceIte]
        · refine Finset.sum_congr rfl fun x hx => ?_
          simp only [Finset.mem_filter] at hx
          rw [hroute]
          simp only [hx.2, ↓reduceIte]
      · rw [hroute]
        cases ht : test i (labs.getD k 0) x
        · simpa using hr₀ x (Finset.mem_filter.mpr ⟨hx, ht⟩)
        · simpa using hr₁ x (Finset.mem_filter.mpr ⟨hx, ht⟩)

/-- **Soundness.** A passing certificate gives a well-formed instance and a decision tree that
identifies all objects, with total external path length at most `K`. -/
private theorem check_sound {i : DecisionTreeInstance} {C : Certificate} (h : check i C = true) :
    WellFormed i ∧ DecisionTreeFeasible i := by
  obtain ⟨N, I, J, leafs, labs, kids, ds, masks, s⟩ := C
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hT, hK⟩, hJ⟩, hI⟩, hd₀⟩, hroot⟩, hnodes⟩, hsum⟩ := h
  obtain ⟨hN, hIr⟩ := isRange_eq_true_iff.mp hI
  rw [(isRange_eq_true_iff.mp hJ).2] at hroot hnodes
  rw [hIr] at hnodes
  have hnode : ∀ k < N, nodeOk i N (List.range i.1) leafs labs kids ds masks k = true :=
    fun k hk => hnodes k (List.mem_range.mpr hk)
  obtain ⟨hid, hepl, hroute⟩ := sound_aux hnode N 0 hN (by omega)
  have hS : maskSet i.1 (masks.getD 0 []) = Finset.range i.1 := by
    ext j
    simp only [maskSet, Finset.mem_filter, Finset.mem_range, and_iff_left_iff_imp]
    exact fun hj => hroot j (List.mem_range.mpr hj)
  rw [hS] at hid hepl hroute
  rw [hd₀] at hepl
  refine ⟨⟨hT, hK⟩, unfold leafs labs kids N 0, hid, ?_⟩
  rw [hepl]
  -- Distinct objects reach distinct leaves, so the sum is at most that over all leaves.
  have hinj : Set.InjOn (fun x => route i leafs labs kids x N 0) (Finset.range i.1 : Set ℕ) := by
    intro x hx y hy hxy
    have h₁ := (hroute x hx).2.2
    have h₂ := (hroute y hy).2.2
    simp only at hxy
    rw [hxy] at h₁
    exact h₁.symm.trans h₂
  rw [← Finset.sum_image (f := fun k => ds.getD k 0) hinj]
  calc ∑ k ∈ (Finset.range i.1).image fun x => route i leafs labs kids x N 0, ds.getD k 0
      ≤ ∑ k ∈ (Finset.range N).filter fun k => leafs.getD k false = true, ds.getD k 0 := by
        refine Finset.sum_le_sum_of_subset fun k hk => ?_
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hk
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hroute x hx).1, (hroute x hx).2.1⟩
    _ = ∑ k ∈ Finset.range N, if leafs.getD k false then ds.getD k 0 else 0 := by
        rw [Finset.sum_filter]
    _ ≤ ∑ k ∈ Finset.range N,
          if (leafs ++ [true]).getD k false then (ds ++ [s]).getD k 0 else 0 := by
        refine Finset.sum_le_sum fun k _ => ?_
        by_cases hk : k < ds.length
        · by_cases hl : leafs.getD k false = true
          · have hkl : k < leafs.length := by
              by_contra hc
              rw [List.getD_eq_default _ _ (by omega)] at hl
              exact absurd hl (by decide)
            rw [List.getD_append _ _ _ _ hkl, List.getD_append _ _ _ _ hk]
          · simp only [Bool.not_eq_true] at hl
            simp only [hl, Bool.false_eq_true, ↓reduceIte]
            exact Nat.zero_le _
        · rw [List.getD_eq_default _ _ (by omega : ds.length ≤ k)]
          simp
    _ ≤ ∑ k ∈ Finset.range (N + ds.length + 1),
          if (leafs ++ [true]).getD k false then (ds ++ [s]).getD k 0 else 0 :=
        Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr (by omega))
    _ = ∑ k ∈ Finset.range (ds ++ [s]).length,
          if (leafs ++ [true]).getD k false then (ds ++ [s]).getD k 0 else 0 := by
        symm
        refine Finset.sum_subset (Finset.range_subset_range.mpr
          (by rw [List.length_append, List.length_singleton]; omega)) fun k _ hk => ?_
        simp only [Finset.mem_range, not_lt] at hk
        rw [List.getD_eq_default _ _ hk]
        simp
    _ = i.2.2 := by rw [← sum_pick_eq_sum_range, hsum]

/-! ### Completeness -/

-- The number of nodes of a tree.
private def size : Tree → ℕ
  | .leaf _ => 1
  | .node _ z o => size z + size o + 1

-- The labels of the leaves of a tree.
private def leafSet : Tree → Finset ℕ
  | .leaf x => {x}
  | .node _ z o => leafSet z ∪ leafSet o

-- The subtrees of a tree whose root is at depth `d`, with their depths, in preorder.
private def flat : Tree → ℕ → List (Tree × ℕ)
  | .leaf x, d => [(.leaf x, d)]
  | .node t z o, d => (.node t z o, d) :: (flat z (d + 1) ++ flat o (d + 1))

private def isLeaf : Tree → Bool
  | .leaf _ => true
  | .node _ _ _ => false

private def label : Tree → ℕ
  | .leaf x => x
  | .node t _ _ => t

-- The children of a subtree at index `k` of a preorder list: the next index, and the index after
-- the `0`-subtree.
private def kidsOf (k : ℕ) : Tree → ℕ × ℕ
  | .leaf _ => (0, 0)
  | .node _ z _ => (k + 1, k + 1 + size z)

-- The mask of a set of objects below `n`.
private def maskOf (n : ℕ) (S : Finset ℕ) : List Bool := (List.range n).map fun j => decide (j ∈ S)

-- The certificate of a tree: its subtrees in preorder, with the slack `K` minus its external path
-- length.
private def certOf (n K : ℕ) (tr : Tree) : Certificate :=
  ((flat tr 0).length, List.range (flat tr 0).length, List.range n,
    (flat tr 0).map (fun p => isLeaf p.1), (flat tr 0).map (fun p => label p.1),
    (List.range (flat tr 0).length).map (fun k => kidsOf k ((flat tr 0).getD k (.leaf 0, 0)).1),
    (flat tr 0).map (fun p => p.2), (flat tr 0).map (fun p => maskOf n (leafSet p.1)),
    K - externalPathLength 0 tr)

private theorem length_flat (tr : Tree) (d : ℕ) : (flat tr d).length = size tr := by
  induction tr generalizing d with
  | leaf x => rfl
  | node t z o ihz iho => simp [flat, size, ihz, iho]

private theorem size_pos (tr : Tree) : 0 < size tr := by
  cases tr <;> simp [size]

private theorem flat_getD_zero (tr : Tree) (d : ℕ) : (flat tr d).getD 0 (.leaf 0, 0) = (tr, d) := by
  cases tr <;> rfl

-- The subtree at index `k` of the preorder list occupies the indices from `k` on, in preorder.
private theorem flat_sub (tr : Tree) (d k : ℕ) (hk : k < size tr) :
    k + size ((flat tr d).getD k (.leaf 0, 0)).1 ≤ size tr ∧
      ∀ j < size ((flat tr d).getD k (.leaf 0, 0)).1,
        (flat tr d).getD (k + j) (.leaf 0, 0) =
          (flat ((flat tr d).getD k (.leaf 0, 0)).1 ((flat tr d).getD k (.leaf 0, 0)).2).getD j
            (.leaf 0, 0) := by
  induction tr generalizing d k with
  | leaf x =>
    simp only [size] at hk
    obtain rfl : k = 0 := by omega
    simp [flat, size]
  | node t z o ihz iho =>
    cases k with
    | zero =>
      rw [flat_getD_zero]
      exact ⟨by simp, fun j _ => by simp⟩
    | succ k =>
      simp only [flat, List.getD_cons_succ]
      by_cases hkz : k < size z
      · have hz := ihz (d + 1) k hkz
        rw [List.getD_append _ _ _ _ (by rw [length_flat]; exact hkz)]
        refine ⟨by simp only [size]; omega, fun j hj => ?_⟩
        rw [show k + 1 + j = (k + j) + 1 by omega, List.getD_cons_succ,
          List.getD_append _ _ _ _ (by rw [length_flat]; omega), hz.2 j hj]
      · have hko : k - size z < size o := by simp only [size] at hk; omega
        have ho := iho (d + 1) (k - size z) hko
        rw [List.getD_append_right _ _ _ _ (by rw [length_flat]; omega), length_flat]
        refine ⟨by simp only [size]; omega, fun j hj => ?_⟩
        rw [show k + 1 + j = (k + j) + 1 by omega, List.getD_cons_succ,
          List.getD_append_right _ _ _ _ (by rw [length_flat]; omega), length_flat,
          show k + j - size z = k - size z + j by omega, ho.2 j hj]

-- The children of an internal subtree in the preorder list.
private theorem flat_kids {tr : Tree} {d k : ℕ} (hk : k < size tr) {t : ℕ} {z o : Tree} {e : ℕ}
    (h : (flat tr d).getD k (.leaf 0, 0) = (.node t z o, e)) :
    (flat tr d).getD (k + 1) (.leaf 0, 0) = (z, e + 1) ∧
      (flat tr d).getD (k + 1 + size z) (.leaf 0, 0) = (o, e + 1) ∧
      k + 1 + size z + size o ≤ size tr := by
  have hs := flat_sub tr d k hk
  rw [h] at hs
  obtain ⟨hle, hj⟩ := hs
  simp only [size] at hle hj
  have hz := size_pos z
  have ho := size_pos o
  refine ⟨?_, ?_, by omega⟩
  · rw [hj 1 (by omega)]
    simp only [flat, List.getD_cons_succ]
    rw [List.getD_append _ _ _ _ (by rw [length_flat]; exact hz), flat_getD_zero]
  · rw [show k + 1 + size z = k + (size z + 1) by omega, hj (size z + 1) (by omega)]
    simp only [flat, List.getD_cons_succ]
    rw [List.getD_append_right _ _ _ _ (by rw [length_flat]), length_flat, Nat.sub_self,
      flat_getD_zero]

-- The set a tree identifies is the set of its leaves.
private theorem ident_leafSet {i : DecisionTreeInstance} :
    ∀ {S : Finset ℕ} {tr : Tree}, Identifies i S tr → S = leafSet tr
  | _, .leaf _, h => h
  | S, .node t _ _, h => by
    obtain ⟨-, hz, ho⟩ := h
    rw [leafSet, ← ident_leafSet hz, ← ident_leafSet ho]
    ext x
    simp only [Finset.mem_union, Finset.mem_filter]
    cases test i t x <;> simp

-- Every subtree identifies the set of its leaves.
private theorem ident_sub {i : DecisionTreeInstance} :
    ∀ {S : Finset ℕ} {tr : Tree} {d : ℕ}, Identifies i S tr →
      ∀ p ∈ flat tr d, Identifies i (leafSet p.1) p.1
  | _, .leaf x, _, h, p, hp => by
    simp only [flat, List.mem_singleton] at hp
    subst hp
    rfl
  | _, .node _ _ _, _, h, p, hp => by
    simp only [flat, List.mem_cons, List.mem_append] at hp
    rcases hp with rfl | hp | hp
    · rw [← ident_leafSet h]
      exact h
    · exact ident_sub h.2.1 p hp
    · exact ident_sub h.2.2 p hp

private theorem leafSet_sub : ∀ (tr : Tree) (d : ℕ), ∀ p ∈ flat tr d, leafSet p.1 ⊆ leafSet tr
  | .leaf x, d, p, hp => by
    simp only [flat, List.mem_singleton] at hp
    subst hp
    exact subset_rfl
  | .node t z o, d, p, hp => by
    simp only [flat, List.mem_cons, List.mem_append] at hp
    rcases hp with rfl | hp | hp
    · exact subset_rfl
    · exact (leafSet_sub z _ p hp).trans Finset.subset_union_left
    · exact (leafSet_sub o _ p hp).trans Finset.subset_union_right

private theorem leafSet_nonempty : ∀ tr : Tree, (leafSet tr).Nonempty
  | .leaf x => ⟨x, by simp [leafSet]⟩
  | .node _ z _ => (leafSet_nonempty z).mono Finset.subset_union_left

-- The external path length is the sum of the depths of the leaves in the preorder list.
private theorem epl_flat : ∀ (tr : Tree) (d : ℕ),
    ((flat tr d).map fun p => if isLeaf p.1 then p.2 else 0).sum = externalPathLength d tr
  | .leaf x, d => by simp [flat, isLeaf, externalPathLength]
  | .node t z o, d => by
    rw [flat, List.map_cons, List.map_append, List.sum_cons, List.sum_append, epl_flat z,
      epl_flat o]
    simp [isLeaf, externalPathLength]

private theorem pick_flat (F : List (Tree × ℕ)) (s : ℕ) :
    (pick (F.map (fun p => p.2) ++ [s]) (F.map (fun p => isLeaf p.1) ++ [true])).sum =
      (F.map fun p => if isLeaf p.1 then p.2 else 0).sum + s := by
  induction F with
  | nil => simp [pick]
  | cons p F ih =>
    rw [List.map_cons, List.map_cons, List.cons_append, List.cons_append,
      Cslib.Complexity.Karp.SSVerify.sum_pick_cons]
    simp only [List.headD_cons, List.tail_cons, ih, List.map_cons, List.sum_cons]
    cases isLeaf p.1 <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_assoc]

private theorem getD_maskOf {n j : ℕ} (hj : j < n) (S : Finset ℕ) :
    (maskOf n S).getD j false = decide (j ∈ S) := by
  rw [maskOf, getD_map_of_lt (by simpa using hj) 0, List.getD_eq_getElem _ _ (by simpa using hj)]
  simp

/-- **Completeness.** A decision tree that identifies all objects, with total external path
length at most `K`, gives a passing certificate: its subtrees in preorder. -/
private theorem check_complete {i : DecisionTreeInstance} (hw : WellFormed i) {tr : Tree}
    (hid : Identifies i (Finset.range i.1) tr) (hK : externalPathLength 0 tr ≤ i.2.2) :
    check i (certOf i.1 i.2.2 tr) = true := by
  obtain ⟨n, T, K⟩ := i
  obtain ⟨hT, hK₀⟩ := hw
  dsimp only at hT hK₀ hK hid ⊢
  have hS := ident_leafSet hid
  have hn : 0 < n := by
    obtain ⟨x, hx⟩ := leafSet_nonempty tr
    rw [← hS, Finset.mem_range] at hx
    omega
  have hN : (flat tr 0).length = size tr := length_flat tr 0
  have hN₀ : 0 < (flat tr 0).length := hN ▸ size_pos tr
  unfold check certOf
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨⟨⟨⟨⟨⟨hT, hK₀⟩, isRange_eq_true_iff.mpr ⟨hn, rfl⟩⟩, isRange_eq_true_iff.mpr ⟨hN₀, rfl⟩⟩,
    ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · rw [getD_map_of_lt hN₀ (.leaf 0, 0), flat_getD_zero]
  · intro j hj
    rw [List.mem_range] at hj
    rw [getD_map_of_lt hN₀ (.leaf 0, 0), flat_getD_zero, getD_maskOf hj, ← hS]
    simpa using hj
  · intro k hk
    rw [List.mem_range] at hk
    have hmem : (flat tr 0).getD k (.leaf 0, 0) ∈ flat tr 0 := by
      rw [List.getD_eq_getElem _ _ hk]
      exact List.getElem_mem hk
    have hident := ident_sub hid _ hmem
    have hsub := leafSet_sub tr 0 _ hmem
    have hkid : ((List.range (flat tr 0).length).map fun k =>
        kidsOf k ((flat tr 0).getD k (.leaf 0, 0)).1).getD k (0, 0) =
          kidsOf k ((flat tr 0).getD k (.leaf 0, 0)).1 := by
      rw [getD_map_of_lt (by simpa using hk) 0, List.getD_eq_getElem _ _ (by simpa using hk)]
      simp
    have hleaf : ((flat tr 0).map fun p => isLeaf p.1).getD k false =
        isLeaf ((flat tr 0).getD k (.leaf 0, 0)).1 := getD_map_of_lt hk _ _
    have hlab : ((flat tr 0).map fun p => label p.1).getD k 0 =
        label ((flat tr 0).getD k (.leaf 0, 0)).1 := getD_map_of_lt hk _ _
    have hd : ((flat tr 0).map fun p => p.2).getD k 0 = ((flat tr 0).getD k (.leaf 0, 0)).2 :=
      getD_map_of_lt hk _ _
    have hmask : ((flat tr 0).map fun p => maskOf n (leafSet p.1)).getD k [] =
        maskOf n (leafSet ((flat tr 0).getD k (.leaf 0, 0)).1) := getD_map_of_lt hk _ _
    simp only [nodeOk, hkid, hleaf, hlab, hd, hmask]
    generalize hp : (flat tr 0).getD k (.leaf 0, 0) = p at hident hsub hmem
    obtain ⟨sub, e⟩ := p
    cases sub with
    | leaf x =>
      have hx : x < n := by
        have := hsub (by simp [leafSet] : x ∈ leafSet (.leaf x))
        rwa [← hS, Finset.mem_range] at this
      simp only [isLeaf, label, ↓reduceIte, Bool.and_eq_true, List.all_eq_true, List.mem_range,
        beq_iff_eq]
      refine ⟨decide_eq_true hx, fun j hj => ?_⟩
      rw [getD_maskOf hj]
      exact decide_eq_decide.mpr (by simp [leafSet])
    | node t z o =>
      obtain ⟨hz, ho, hle⟩ := flat_kids (hN ▸ hk) hp
      have hopos := size_pos o
      obtain ⟨ht, hidz, hido⟩ := hident
      have hLz := ident_leafSet hidz
      have hLo := ident_leafSet hido
      have e₁ : ((flat tr 0).map fun p => p.2).getD (k + 1) 0 = e + 1 := by
        rw [getD_map_of_lt (by omega) (.leaf 0, 0), hz]
      have e₂ : ((flat tr 0).map fun p => p.2).getD (k + 1 + size z) 0 = e + 1 := by
        rw [getD_map_of_lt (by omega) (.leaf 0, 0), ho]
      have m₁ : ((flat tr 0).map fun p => maskOf n (leafSet p.1)).getD (k + 1) [] =
          maskOf n (leafSet z) := by
        rw [getD_map_of_lt (by omega) (.leaf 0, 0), hz]
      have m₂ : ((flat tr 0).map fun p => maskOf n (leafSet p.1)).getD (k + 1 + size z) [] =
          maskOf n (leafSet o) := by
        rw [getD_map_of_lt (by omega) (.leaf 0, 0), ho]
      simp only [isLeaf, label, kidsOf, Bool.false_eq_true, ↓reduceIte, e₁, e₂, m₁, m₂,
        Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq]
      refine ⟨⟨⟨⟨⟨⟨⟨decide_eq_true ht, decide_eq_true (by omega)⟩, decide_eq_true (by omega)⟩,
        decide_eq_true (by omega)⟩, decide_eq_true (by omega)⟩, rfl⟩, rfl⟩, fun j hj => ?_⟩
      rw [getD_maskOf hj, getD_maskOf hj, getD_maskOf hj, ← hLz, ← hLo]
      simp only [Finset.mem_filter]
      cases test (n, T, K) t j <;> simp
  · rw [pick_flat, epl_flat]
    omega

/-! ### The check on raw bit strings -/

-- A bit of a mask: the payload's first bit, `false` for a missing frame.
private def bit (j m : List Bool) : Bool := (frameAt j m).headD false

-- Object `j` of a leaf, on `ctx = delimit a ++ m` with the label `a` and the mask `m`.
private def leafBitRaw (ctx j : List Bool) : Bool :=
  bit j (afterFrame ctx) == decide (decodeNat j = decodeNat (firstFrame ctx))

-- Object `j` of an internal node, on `ctx = delimit m ++ delimit m₀ ++ delimit m₁ ++ T` with the
-- masks of the node and of its children and the test.
private def splitBitRaw (ctx j : List Bool) : Bool :=
  (bit j (firstFrame (afterFrame ctx)) ==
      (bit j (firstFrame ctx) && !bit j (afterFrame (afterFrame (afterFrame ctx))))) &&
    (bit j (firstFrame (afterFrame (afterFrame ctx))) ==
      (bit j (firstFrame ctx) && bit j (afterFrame (afterFrame (afterFrame ctx)))))

-- Node `k`, on `ctx = delimit x ++ w` with the raw instance `x` and the raw certificate `w`. Field
-- `i` of the raw tuple `w` is `firstFrame (afterFrame^[i] w)`.
private def nodeRaw (ctx k : List Bool) : Bool :=
  if bit k (firstFrame (afterFrame^[3] (afterFrame ctx))) then
    decide (decodeNat (frameAt k (firstFrame (afterFrame^[4] (afterFrame ctx)))) <
        decodeNat (firstFrame (firstFrame ctx))) &&
      allF leafBitRaw (delimit (frameAt k (firstFrame (afterFrame^[4] (afterFrame ctx)))) ++
          frameAt k (firstFrame (afterFrame^[7] (afterFrame ctx))))
        (firstFrame (afterFrame^[2] (afterFrame ctx)))
  else
    frameLt (frameAt k (firstFrame (afterFrame^[4] (afterFrame ctx))))
        (firstFrame (afterFrame (firstFrame ctx))) &&
      decide (decodeNat k <
        decodeNat (firstFrame (frameAt k (firstFrame (afterFrame^[5] (afterFrame ctx)))))) &&
      decide (decodeNat k <
        decodeNat (afterFrame (frameAt k (firstFrame (afterFrame^[5] (afterFrame ctx)))))) &&
      decide (decodeNat (firstFrame (frameAt k (firstFrame (afterFrame^[5] (afterFrame ctx))))) <
        decodeNat (firstFrame (afterFrame ctx))) &&
      decide (decodeNat (afterFrame (frameAt k (firstFrame (afterFrame^[5] (afterFrame ctx))))) <
        decodeNat (firstFrame (afterFrame ctx))) &&
      decide (decodeNat (frameAt k (firstFrame (afterFrame^[6] (afterFrame ctx)))) + 1 =
        decodeNat (frameAt (firstFrame (frameAt k (firstFrame (afterFrame^[5] (afterFrame ctx)))))
          (firstFrame (afterFrame^[6] (afterFrame ctx))))) &&
      decide (decodeNat (frameAt k (firstFrame (afterFrame^[6] (afterFrame ctx)))) + 1 =
        decodeNat (frameAt (afterFrame (frameAt k (firstFrame (afterFrame^[5] (afterFrame ctx)))))
          (firstFrame (afterFrame^[6] (afterFrame ctx))))) &&
      allF splitBitRaw
        (delimit (frameAt k (firstFrame (afterFrame^[7] (afterFrame ctx)))) ++
          (delimit (frameAt (firstFrame (frameAt k (firstFrame (afterFrame^[5] (afterFrame ctx)))))
            (firstFrame (afterFrame^[7] (afterFrame ctx)))) ++
          (delimit (frameAt (afterFrame (frameAt k (firstFrame (afterFrame^[5] (afterFrame ctx)))))
            (firstFrame (afterFrame^[7] (afterFrame ctx)))) ++
          frameAt (frameAt k (firstFrame (afterFrame^[4] (afterFrame ctx))))
            (firstFrame (afterFrame (firstFrame ctx))))))
        (firstFrame (afterFrame^[2] (afterFrame ctx)))

-- The check on a raw instance `x = (n, T, K)` and a raw certificate `w`: both decode, and the
-- check passes.
private def checkRaw (x w : List Bool) : Bool :=
  (bitDecode (α := DecisionTreeInstance) x).isSome && (bitDecode (α := Certificate) w).isSome &&
    allF (fun n row => frameCountEq n row) (firstFrame x) (firstFrame (afterFrame x)) &&
    decide (decodeNat [] < decodeNat (afterFrame (afterFrame x))) &&
    isRangeRaw (firstFrame (afterFrame^[2] w)) (firstFrame x) &&
    isRangeRaw (firstFrame (afterFrame w)) (firstFrame w) &&
    decide (decodeNat (frameAt [] (firstFrame (afterFrame^[6] w))) = 0) &&
    allF (fun m j => bit j m) (frameAt [] (firstFrame (afterFrame^[7] w)))
      (firstFrame (afterFrame^[2] w)) &&
    allF nodeRaw (delimit x ++ w) (firstFrame (afterFrame w)) &&
    Cslib.Complexity.Karp.SSVerify.ssCheck
      (delimit (Cslib.Complexity.FramedCNF.normalizeNat (afterFrame (afterFrame x))) ++
        normList (firstFrame (afterFrame^[6] w) ++ delimit (afterFrame^[8] w)))
      (unframeBits (firstFrame (afterFrame^[3] w)) ++ [true])

/-! ### The raw check reads the decoded check -/

-- A frame past the end of a decoded list is empty.
private theorem frameAt_eq_nil {α : Type} [BitstringEncoding α] {r : List Bool} {L : List α}
    (h : bitDecode (α := List α) r = some L) {j : List Bool} (hj : L.length ≤ decodeNat j) :
    frameAt j r = [] := by
  have hlt := frameLt_decode h j
  unfold frameLt at hlt
  unfold frameAt
  cases hb : undelimitBlocks r with
  | none => rfl
  | some bs =>
    simp only [hb] at hlt
    have hj' : bs.length ≤ decodeNat j := by
      by_contra hc
      have := hlt.symm.trans (decide_eq_true (by omega : decodeNat j < bs.length))
      simp only [decide_eq_true_eq] at this
      omega
    exact List.getD_eq_default _ _ hj'

private theorem frameAt_nat {r : List Bool} {L : List ℕ} (h : bitDecode r = some L)
    (j : List Bool) : decodeNat (frameAt j r) = L.getD (decodeNat j) 0 := by
  by_cases hj : decodeNat j < L.length
  · rw [nat_decode (frameAt_decode h hj), List.getD_eq_getElem _ _ hj]
  · rw [frameAt_eq_nil h (by omega), List.getD_eq_default _ _ (by omega)]
    rfl

private theorem frameAt_bit {r : List Bool} {L : List Bool} (h : bitDecode r = some L)
    (j : List Bool) : bit j r = L.getD (decodeNat j) false := by
  unfold bit
  by_cases hj : decodeNat j < L.length
  · rw [bool_eq_of_decode (frameAt_decode h hj), List.getD_eq_getElem _ _ hj]
    rfl
  · rw [frameAt_eq_nil h (by omega), List.getD_eq_default _ _ (by omega)]
    rfl

private theorem frameAt_list {β : Type} [BitstringEncoding β] {r : List Bool}
    {L : List (List β)} (h : bitDecode r = some L) (j : List Bool) :
    bitDecode (α := List β) (frameAt j r) = some (L.getD (decodeNat j) []) := by
  by_cases hj : decodeNat j < L.length
  · rw [frameAt_decode h hj, List.getD_eq_getElem _ _ hj]
  · rw [frameAt_eq_nil h (by omega), List.getD_eq_default _ _ (by omega)]
    rfl

private theorem frameAt_pair {r : List Bool} {L : List (ℕ × ℕ)} (h : bitDecode r = some L)
    (j : List Bool) :
    decodeNat (firstFrame (frameAt j r)) = (L.getD (decodeNat j) (0, 0)).1 ∧
      decodeNat (afterFrame (frameAt j r)) = (L.getD (decodeNat j) (0, 0)).2 := by
  by_cases hj : decodeNat j < L.length
  · rw [List.getD_eq_getElem _ _ hj]
    have hq := frameAt_decode h hj
    generalize L[decodeNat j] = q at hq
    obtain ⟨a, b⟩ := q
    exact ⟨nat_decode (decode_pair_fields hq).1, nat_decode (decode_pair_fields hq).2⟩
  · rw [frameAt_eq_nil h (by omega), List.getD_eq_default _ _ (by omega)]
    exact ⟨rfl, rfl⟩

private theorem cert_fields {w : List Bool} {C : Certificate} (h : bitDecode w = some C) :
    bitDecode (firstFrame w) = some C.1 ∧ bitDecode (firstFrame (afterFrame w)) = some C.2.1 ∧
      bitDecode (firstFrame (afterFrame^[2] w)) = some C.2.2.1 ∧
      bitDecode (firstFrame (afterFrame^[3] w)) = some C.2.2.2.1 ∧
      bitDecode (firstFrame (afterFrame^[4] w)) = some C.2.2.2.2.1 ∧
      bitDecode (firstFrame (afterFrame^[5] w)) = some C.2.2.2.2.2.1 ∧
      bitDecode (firstFrame (afterFrame^[6] w)) = some C.2.2.2.2.2.2.1 ∧
      bitDecode (firstFrame (afterFrame^[7] w)) = some C.2.2.2.2.2.2.2.1 ∧
      bitDecode (afterFrame^[8] w) = some C.2.2.2.2.2.2.2.2 := by
  obtain ⟨h₀, h⟩ := decode_pair_fields h
  obtain ⟨h₁, h⟩ := decode_pair_fields h
  obtain ⟨h₂, h⟩ := decode_pair_fields h
  obtain ⟨h₃, h⟩ := decode_pair_fields h
  obtain ⟨h₄, h⟩ := decode_pair_fields h
  obtain ⟨h₅, h⟩ := decode_pair_fields h
  obtain ⟨h₆, h⟩ := decode_pair_fields h
  obtain ⟨h₇, h₈⟩ := decode_pair_fields h
  exact ⟨h₀, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩

-- On a decoded instance and certificate, the raw check of node `k` is its check.
private theorem nodeRaw_eq {x w : List Bool} {i : DecisionTreeInstance} {C : Certificate}
    (hx : bitDecode x = some i) (hw : bitDecode w = some C) (k : List Bool) :
    nodeRaw (delimit x ++ w) k = nodeOk i C.1 C.2.2.1 C.2.2.2.1 C.2.2.2.2.1 C.2.2.2.2.2.1
      C.2.2.2.2.2.2.1 C.2.2.2.2.2.2.2.1 (decodeNat k) := by
  obtain ⟨n, T, K⟩ := i
  obtain ⟨N, I, J, leafs, labs, kids, ds, masks, s⟩ := C
  obtain ⟨hn, hx'⟩ := decode_pair_fields hx
  obtain ⟨hT, -⟩ := decode_pair_fields hx'
  obtain ⟨hN, -, hJ, hleafs, hlabs, hkids, hds, hmasks, -⟩ := cert_fields hw
  dsimp only at hn hT hN hJ hleafs hlabs hkids hds hmasks ⊢
  have hmk := frameAt_list hmasks k
  have hc₀ := (frameAt_pair hkids k).1
  have hc₁ := (frameAt_pair hkids k).2
  have hTa := frameAt_list hT (frameAt k (firstFrame (afterFrame^[4] w)))
  rw [frameAt_nat hlabs] at hTa
  have hm₀ := frameAt_list hmasks (firstFrame (frameAt k (firstFrame (afterFrame^[5] w))))
  have hm₁ := frameAt_list hmasks (afterFrame (frameAt k (firstFrame (afterFrame^[5] w))))
  rw [hc₀] at hm₀
  rw [hc₁] at hm₁
  unfold nodeRaw nodeOk
  simp only [afterFrame_delimit, firstFrame_delimit]
  rw [frameAt_bit hleafs]
  cases hl : leafs.getD (decodeNat k) false
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [frameLt_decode hT, frameAt_nat hlabs, frameAt_nat hds, frameAt_nat hds, frameAt_nat hds,
      hc₀, hc₁, nat_decode hN]
    congr 1
    refine allF_decode hJ fun b j hb => ?_
    simp only [splitBitRaw, firstFrame_delimit, afterFrame_delimit, frameAt_bit hmk,
      frameAt_bit hm₀, frameAt_bit hm₁, frameAt_bit hTa, nat_decode hb, test]
  · simp only [↓reduceIte]
    rw [frameAt_nat hlabs, nat_decode hn]
    congr 1
    refine allF_decode hJ fun b j hb => ?_
    simp only [leafBitRaw, afterFrame_delimit, firstFrame_delimit, frameAt_bit hmk,
      nat_decode hb, frameAt_nat hlabs]

-- A raw list of numbers followed by a raw number, normalized, is the encoding of the decoded
-- list followed by the decoded number.
private theorem normList_append {r t : List Bool} {L : List ℕ} (h : bitDecode r = some L) :
    normList (r ++ delimit t) = bitEncode (L ++ [decodeNat t]) := by
  obtain ⟨bs, rfl, hf⟩ := frames_of_decode h
  have hm : bs.map decodeNat = L := by
    clear h
    induction hf with
    | nil => rfl
    | cons hb _ ih => simp [nat_decode hb, ih]
  rw [show (bs.map delimit).flatten ++ delimit t = ((bs ++ [t]).map delimit).flatten by simp,
    normList_frames, ← hm,
    show bs.map decodeNat ++ [decodeNat t] = (bs ++ [t]).map decodeNat by simp,
    Cslib.Complexity.PolynomialEncoding.encode_decoded_nat_blocks]
  simp [List.map_map, Function.comp_def]

-- A raw list of Booleans that decodes is canonical.
private theorem eq_encode_of_decode {r : List Bool} {L : List Bool} (h : bitDecode r = some L) :
    r = bitEncode L := by
  obtain ⟨bs, rfl, hf⟩ := frames_of_decode h
  change _ = ((L.map bitEncode).map delimit).flatten
  clear h
  induction hf with
  | nil => rfl
  | cons hb _ ih =>
    rw [List.map_cons, List.flatten_cons, ih, bool_eq_of_decode hb]
    rfl

/-- On a decoded instance and certificate, the raw check is the check. -/
private theorem checkRaw_eq {x w : List Bool} {i : DecisionTreeInstance} {C : Certificate}
    (hx : bitDecode x = some i) (hw : bitDecode w = some C) : checkRaw x w = check i C := by
  have hnode := nodeRaw_eq hx hw
  obtain ⟨n, T, K⟩ := i
  obtain ⟨N, I, J, leafs, labs, kids, ds, masks, s⟩ := C
  obtain ⟨hn, hx'⟩ := decode_pair_fields hx
  obtain ⟨hT, hK⟩ := decode_pair_fields hx'
  obtain ⟨hN, hI, hJ, hleafs, hlabs, hkids, hds, hmasks, hs⟩ := cert_fields hw
  dsimp only at hn hT hK hN hI hJ hleafs hlabs hkids hds hmasks hs hnode ⊢
  unfold checkRaw check
  simp only [hx, hw, Option.isSome_some, Bool.true_and]
  rw [allF_decode hT (Q := fun row => decide (row.length = n)) fun b row hb => by
      rw [frameCountEq_decode hb, nat_decode hn],
    isRangeRaw_eq hJ hn, isRangeRaw_eq hI hN, frameAt_nat hds,
    allF_decode hJ (Q := fun j => (masks.getD 0 []).getD j false) fun b j hb => by
      rw [frameAt_bit (frameAt_list hmasks []), nat_decode hb]; rfl,
    allF_decode hI fun b k hb => by rw [hnode, nat_decode hb],
    normList_append hds, eq_encode_of_decode hleafs,
    Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits_encode,
    ssCheck_delimit_normalizeNat_append,
    nat_decode hs, nat_decode hK]
  rfl

-- A passing raw certificate decodes.
private theorem decode_of_checkRaw {x w : List Bool} (h : checkRaw x w = true) :
    (bitDecode (α := Certificate) w).isSome = true := by
  cases hb : (bitDecode (α := Certificate) w).isSome
  · simp [checkRaw, hb] at h
  · rfl

/-! ### The raw check is polynomial-time -/

private theorem polyMaskBit {j m : List Bool → List Bool} (hj : IsPolyTime j)
    (hm : IsPolyTime m) :
    IsPolyTime fun s => bit (j s) (m s) :=
  polyHead (polyFrameAt hj hm)

private theorem polyLeafBitRaw : IsPolyTime fun s => leafBitRaw (firstFrame s) (afterFrame s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  exact combine (fun a b => a == b) (polyMaskBit hA (hF.comp hA)) (polyNatEq hA (hF.comp hF))

private theorem polySplitBitRaw :
    IsPolyTime fun s => splitBitRaw (firstFrame s) (afterFrame s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have b₀ := polyMaskBit hA (hF.comp hF)
  have b₁ := polyMaskBit hA ((hF.comp hA).comp hF)
  have b₂ := polyMaskBit hA (((hF.comp hA).comp hA).comp hF)
  have bT := polyMaskBit hA (((hF.comp hA).comp hA).comp hA)
  exact combine Bool.and (combine (fun a b => a == b) b₁ (combine Bool.and b₀ (polyNotB bT)))
    (combine (fun a b => a == b) b₂ (combine Bool.and b₀ bT))

private theorem polyNodeRaw : IsPolyTime fun s => nodeRaw (firstFrame s) (afterFrame s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hI : ∀ i, IsPolyTime (afterFrame^[i + 1]) := fun i => by
    induction i with
    | zero => exact hA
    | succ i ih => rw [Function.iterate_succ]; exact hA.comp ih
  -- The instance `x` and the certificate `w` of the context `delimit x ++ w`, and their fields.
  have hX := hF.comp hF
  have hW := hF.comp hA
  have hk := hA
  have ha := polyFrameAt hk ((hW.comp (hI 3)).comp hF)
  have hm := polyFrameAt hk ((hW.comp (hI 6)).comp hF)
  have hkid := polyFrameAt hk ((hW.comp (hI 4)).comp hF)
  have hc₀ := hkid.comp hF
  have hc₁ := hkid.comp hA
  have hd := polyFrameAt hk ((hW.comp (hI 5)).comp hF)
  have hd₀ := polyFrameAt hc₀ ((hW.comp (hI 5)).comp hF)
  have hd₁ := polyFrameAt hc₁ ((hW.comp (hI 5)).comp hF)
  have hm₀ := polyFrameAt hc₀ ((hW.comp (hI 6)).comp hF)
  have hm₁ := polyFrameAt hc₁ ((hW.comp (hI 6)).comp hF)
  have hT := polyFrameAt ha ((hX.comp hA).comp hF)
  have hleaf := combine Bool.and (polyNatLt ha (hX.comp hF))
    (polyAllF polyLeafBitRaw (polyPack ha hm) ((hW.comp (hI 1)).comp hF))
  have hinner := combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (combine Bool.and (combine Bool.and
      (polyFrameLt ha ((hX.comp hA).comp hF)) (polyNatLt hk hc₀)) (polyNatLt hk hc₁))
      (polyNatLt hc₀ (hW.comp hF))) (polyNatLt hc₁ (hW.comp hF)))
      (polyNatSuccEq hd hd₀)) (polyNatSuccEq hd hd₁))
    (polyAllF polySplitBitRaw (polyPack hm (polyPack hm₀ (polyPack hm₁ hT)))
      ((hW.comp (hI 1)).comp hF))
  exact polyIteB (polyMaskBit hk ((hW.comp (hI 2)).comp hF)) hleaf hinner

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hc := MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst
  have hlen : IsPolyTime fun s =>
      (fun n row => frameCountEq n row) (firstFrame s) (afterFrame s) :=
    polyFrameCountEq hF hA
  have hroot : IsPolyTime fun s => (fun m j => bit j m) (firstFrame s) (afterFrame s) :=
    polyMaskBit hA hF
  have hI : ∀ i, IsPolyTime (afterFrame^[i + 1]) := fun i => by
    induction i with
    | zero => exact hA
    | succ i ih => rw [Function.iterate_succ]; exact hA.comp ih
  have hu : IsPolyTime unframeBits :=
    Cslib.Complexity.PolynomialEncoding.StreamScan.polyBlocks _ _ _
  have hn := polyDecodable_nat
  have hl := polyDecodable_list polyDecodable_nat
  have hinst : PolyDecodable DecisionTreeInstance :=
    polyDecodable_prod hn (polyDecodable_prod (polyDecodable_list (polyDecodable_list
      polyDecodable_bool)) hn)
  have hcert : PolyDecodable Certificate :=
    polyDecodable_prod hn (polyDecodable_prod hl (polyDecodable_prod hl (polyDecodable_prod
      (polyDecodable_list polyDecodable_bool) (polyDecodable_prod hl (polyDecodable_prod
        (polyDecodable_list (polyDecodable_prod hn hn)) (polyDecodable_prod hl
          (polyDecodable_prod (polyDecodable_list (polyDecodable_list polyDecodable_bool))
            hn)))))))
  have hss := (Cslib.Complexity.PolynomialEncoding.StreamScan.polyPair
    (polyPack (((hX.comp hA).comp hA).comp
        Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat)
      ((Cslib.Complexity.PolynomialEncoding.StreamScan.polyAppend ((hW.comp (hI 5)).comp hF)
        ((hW.comp (hI 7)).comp
          Cslib.Complexity.PolynomialEncoding.StreamScan.polyDelimit)).comp polyNormList))
    (Cslib.Complexity.PolynomialEncoding.StreamScan.polyAppend
      (((hW.comp (hI 2)).comp hF).comp hu) (hc [true]))).comp
    Cslib.Complexity.Karp.isPolyTime_ssCheck
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
      (hinst _ hX) (hcert _ hW))
      (polyAllF hlen (hX.comp hF) ((hX.comp hA).comp hF)))
      (polyNatLt (hc []) ((hX.comp hA).comp hA)))
      (polyIsRangeRaw ((hW.comp (hI 1)).comp hF) (hX.comp hF)))
      (polyIsRangeRaw ((hW.comp hA).comp hF) (hW.comp hF)))
      (polyNatEq (polyFrameAt (hc []) ((hW.comp (hI 5)).comp hF)) (hc [])))
      (polyAllF hroot (polyFrameAt (hc []) ((hW.comp (hI 6)).comp hF))
        ((hW.comp (hI 1)).comp hF)))
      (polyAllF polyNodeRaw (polyPack hX hW) ((hW.comp hA).comp hF)))
    hss

-- The verifier: the raw check on the instance and the certificate.
private theorem polyCheck : IsPolyTime fun q : List Bool × List Bool => checkRaw q.1 q.2 := by
  have hu : IsPolyTime unframeBits :=
    Cslib.Complexity.PolynomialEncoding.StreamScan.polyBlocks _ _ _
  have h := polyCheckRaw (polyFirstFrame.comp hu) (polyAfterFrame.comp hu)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits_encode]

/-! ### The certificate is short -/

-- A tree that identifies a set has twice as many nodes as the set has objects, less one.
private theorem size_ident {i : DecisionTreeInstance} :
    ∀ {S : Finset ℕ} {tr : Tree}, Identifies i S tr → size tr + 1 = 2 * S.card
  | _, .leaf _, h => by rw [h]; simp [size]
  | S, .node t _ _, h => by
    obtain ⟨-, hz, ho⟩ := h
    have h₁ := size_ident hz
    have h₂ := size_ident ho
    have hsplit := Finset.card_filter_add_card_filter_not (s := S)
      (fun x => test i t x = false)
    have hfilt : S.filter (fun x => ¬test i t x = false) = S.filter (fun x => test i t x = true) :=
      Finset.filter_congr fun x _ => by simp
    rw [hfilt] at hsplit
    simp only [size]
    omega

-- Depths in the preorder list are below the depth of the root plus the number of nodes.
private theorem flat_depth : ∀ (tr : Tree) (d : ℕ), ∀ p ∈ flat tr d, p.2 < d + size tr
  | .leaf x, d, p, hp => by
    simp only [flat, List.mem_singleton] at hp
    subst hp
    simp [size]
  | .node t z o, d, p, hp => by
    simp only [flat, List.mem_cons, List.mem_append] at hp
    rcases hp with rfl | hp | hp
    · simp [size]
    · have := flat_depth z (d + 1) p hp
      simp only [size]
      omega
    · have := flat_depth o (d + 1) p hp
      simp only [size]
      omega

-- The certificate of a tree that identifies all `n` objects has at most `200 L²` bits when `n`,
-- the number of tests and the number of bits of `K` are at most `L`.
private theorem length_certOf_le {n K L : ℕ} {T : List (List Bool)} {tr : Tree}
    (hid : Identifies (n, T, K) (Finset.range n) tr) (hn : n ≤ L) (hT : T.length ≤ L)
    (hK : K.size ≤ L) : (bitEncode (certOf n K tr)).length ≤ 200 * L ^ 2 := by
  have hS := ident_leafSet hid
  have hsz := size_ident hid
  rw [Finset.card_range] at hsz
  have hN : (flat tr 0).length = size tr := length_flat tr 0
  set N := (flat tr 0).length
  have hNL : N ≤ 2 * L := by omega
  -- Bounds on the entries of the lists.
  have hlab : ∀ p ∈ flat tr 0, label p.1 ≤ L := by
    intro p hp
    have hid' := ident_sub hid p hp
    have hsub := leafSet_sub tr 0 p hp
    obtain ⟨sub, e⟩ := p
    cases sub with
    | leaf x =>
      have := hsub (by simp [leafSet] : x ∈ leafSet (.leaf x))
      rw [← hS, Finset.mem_range] at this
      simp only [label]
      omega
    | node t z o =>
      have := hid'.1
      simp only [label]
      dsimp only at this
      omega
  have hkid : ∀ q ∈ (List.range N).map (fun k => kidsOf k ((flat tr 0).getD k (.leaf 0, 0)).1),
      q.1 ≤ N ∧ q.2 ≤ N := by
    intro q hq
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hq
    rw [List.mem_range] at hk
    generalize hp : (flat tr 0).getD k (.leaf 0, 0) = p
    obtain ⟨sub, e⟩ := p
    cases sub with
    | leaf x => simp [kidsOf]
    | node t z o =>
      obtain ⟨-, -, hle⟩ := flat_kids (hN ▸ hk) hp
      have := size_pos o
      simp only [kidsOf]
      omega
  have hdep : ∀ p ∈ flat tr 0, p.2 ≤ N := fun p hp => by
    have := flat_depth tr 0 p hp
    omega
  -- The lengths of the encodings of the fields.
  have e₀ : (bitEncode N).length ≤ 2 * L := by
    rw [BinaryNatEncoding.length_bitEncode]
    exact (size_le_self N).trans hNL
  have e₁ := Cslib.Complexity.PolynomialEncoding.list_nat_encode_length_le (List.range N) N
    fun k hk => (size_le_self k).trans (List.mem_range.mp hk).le
  have e₂ := Cslib.Complexity.PolynomialEncoding.list_nat_encode_length_le (List.range n) n
    fun k hk => (size_le_self k).trans (List.mem_range.mp hk).le
  have e₃ := length_encode_list_le 1 ((flat tr 0).map fun p => isLeaf p.1) fun b _ => le_of_eq rfl
  have e₄ := Cslib.Complexity.PolynomialEncoding.list_nat_encode_length_le
    ((flat tr 0).map fun p => label p.1) L fun a ha => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
      exact (size_le_self _).trans (hlab p hp)
  have e₅ := length_encode_list_le (3 * N + 1)
    ((List.range N).map fun k => kidsOf k ((flat tr 0).getD k (.leaf 0, 0)).1) fun q hq => by
      obtain ⟨h₁, h₂⟩ := hkid q hq
      change (delimit (bitEncode q.1) ++ bitEncode q.2).length ≤ _
      simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
      have := (size_le_self q.1).trans h₁
      have := (size_le_self q.2).trans h₂
      omega
  have e₆ := Cslib.Complexity.PolynomialEncoding.list_nat_encode_length_le
    ((flat tr 0).map fun p => p.2) N fun a ha => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
      exact (size_le_self _).trans (hdep p hp)
  have e₇ := length_encode_list_le (3 * n) ((flat tr 0).map fun p => maskOf n (leafSet p.1))
    fun m hm => by
      obtain ⟨p, -, rfl⟩ := List.mem_map.mp hm
      have := length_encode_list_le 1 (maskOf n (leafSet p.1)) fun b _ => le_of_eq rfl
      simp only [maskOf, List.length_map, List.length_range] at this ⊢
      omega
  have e₈ : (bitEncode (K - externalPathLength 0 tr)).length ≤ L := by
    rw [BinaryNatEncoding.length_bitEncode]
    exact (Nat.size_le_size (Nat.sub_le _ _)).trans hK
  simp only [List.length_map, List.length_range] at e₁ e₂ e₃ e₄ e₅ e₆ e₇
  change (delimit (bitEncode N) ++ (delimit (bitEncode (List.range N)) ++
    (delimit (bitEncode (List.range n)) ++
    (delimit (bitEncode ((flat tr 0).map fun p => isLeaf p.1)) ++
    (delimit (bitEncode ((flat tr 0).map fun p => label p.1)) ++
    (delimit (bitEncode ((List.range N).map fun k =>
      kidsOf k ((flat tr 0).getD k (.leaf 0, 0)).1)) ++
    (delimit (bitEncode ((flat tr 0).map fun p => p.2)) ++
    (delimit (bitEncode ((flat tr 0).map fun p => maskOf n (leafSet p.1))) ++
    bitEncode (K - externalPathLength 0 tr))))))))).length ≤ _
  simp only [List.length_append, length_delimit]
  nlinarith

-- On a well-formed yes-instance, the number of objects is at most `|x| + 1`: with no test, only a
-- leaf identifies a set, so `n = 1`; otherwise `n` is the length of a test.
private theorem n_le {x : List Bool} {n K : ℕ} {T : List (List Bool)}
    (hx : bitDecode x = some (n, T, K)) (hw : WellFormed (n, T, K)) {tr : Tree}
    (hid : Identifies (n, T, K) (Finset.range n) tr) : n ≤ x.length + 1 := by
  obtain ⟨-, hx'⟩ := decode_pair_fields hx
  obtain ⟨hT, -⟩ := decode_pair_fields hx'
  have f₁ := length_frames x
  have f₂ := length_frames (afterFrame x)
  have hl : (firstFrame (afterFrame x)).length ≤ x.length := by omega
  cases T with
  | nil =>
    cases tr with
    | leaf a =>
      have : Finset.range n = {a} := hid
      have := congrArg Finset.card this
      simp at this
      omega
    | node t z o => exact absurd hid.1 (by simp)
  | cons T₀ T' =>
    have h₀ := hw.1 T₀ List.mem_cons_self
    have hs := sum_le_of_decode (fun row : List Bool => row.length)
      (fun q row hq => Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hq) hT
    simp only [List.map_cons, List.sum_cons] at hs
    dsimp only at h₀
    omega

/-- **DECISION TREE belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem decisionTree_mem_NP : decisionTreeDec ∈ Cslib.Complexity.NP := by
  refine ⟨Polynomial.C 200 * (Polynomial.X + 1) ^ 2, fun q => checkRaw q.1 q.2, polyCheck,
    fun x => ?_⟩
  cases hx : bitDecode (α := DecisionTreeInstance) x with
  | none => simp [decisionTreeDec, hx, checkRaw]
  | some i =>
    obtain ⟨n, T, K⟩ := i
    simp only [decisionTreeDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, tr, hid, hK⟩
      refine ⟨bitEncode (certOf n K tr), ?_, ?_⟩
      · obtain ⟨-, hx'⟩ := decode_pair_fields hx
        obtain ⟨hT, hK'⟩ := decode_pair_fields hx'
        have f₁ := length_frames x
        have f₂ := length_frames (afterFrame x)
        have hTL : T.length ≤ x.length + 1 := by
          have := Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hT
          omega
        have hKL : K.size ≤ x.length + 1 := by
          have := size_decodeNat_le (afterFrame (afterFrame x))
          rw [nat_decode hK'] at this
          omega
        have h := length_certOf_le hid (n_le hx hw hid) hTL hKL
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
          Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
        exact h
      · rw [checkRaw_eq hx (bitDecode_bitEncode _)]
        exact check_complete hw hid hK
    · rintro ⟨w, -, hv⟩
      obtain ⟨C, hC⟩ := Option.isSome_iff_exists.1 (decode_of_checkRaw hv)
      rw [checkRaw_eq hx hC] at hv
      exact check_sound hv

end MetaMathlibExt.Complexity.NPComplete.DecisionTree
