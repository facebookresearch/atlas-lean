/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ArrayPartitionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListChecks
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# ARRAY PARTITION belongs to NP

This module proves `arrayPartition_mem_NP`. An instance `(A, p, K)` is an `n × n` array `A` of
natural numbers, a positive number `p` of parts and a bound `K`. It is a yes-instance when dividers
`0 = h₀ < h₁ < ⋯ < h_p = n` of the rows and `0 = v₀ < v₁ < ⋯ < v_p = n` of the columns cut `A`
into `p²` blocks whose sums are all at most `K`. A certificate `(n, J, R)` has three parts.

* The size `n` of the array.
* The list `J = [0, 1, …, n - 1]`, checked with
  `Cslib.Complexity.PolynomialEncoding.ListChecks.isRange` as a list that starts at `0`, goes up
  by one at each step and is followed by `n`.
* One record for each index `a < p`: the row interval `(h_a, h_{a+1})`, the column interval
  `(v_a, v_{a+1})`, and for each `b < p` the total and the mask of block `(a, b)`. The mask has
  one Boolean for each entry of the array; checked entry by entry against `J`, it selects exactly
  the entries of the rows `[h_a, h_{a+1})` and the columns `[v_b, v_{b+1})`. The intervals are
  nonempty, the first ones start at `0`, each one ends where the next record's starts, and the
  last ones end at `n` (`ListChecks.chainTo`).

The check asks that the selected entries of each block add up to its total and that the total
is at most `K`. `check_sound` and `check_complete` relate the check to the problem on decoded
instances: the masked sum is the block sum (`sum_blockMask`), and the dividers are the starts of
the intervals, followed by `n`. `checkRaw` reads the check on raw bit strings with the loops over
frames of `Cslib.Complexity.PolynomialEncoding.FrameLoop` and the raw list checks of
`ListChecks`, which read consecutive records, and consecutive entries of `J`, in lockstep. Each
sum is checked by the SUBSET-SUM verifier `Cslib.Complexity.Karp.SSVerify.ssCheck` on the
flattened array, the total and the flattened mask, and each step of `J` by the same verifier
(`ListChecks.polyNatSuccEq`). A yes-instance `x` has a certificate of at most `100 (|x| + 1)²`
bits.

The helpers in the section of helpers adapted from other modules restate private declarations of
`CSLibExt.Complexity.NPComplete.EnvyFreeAllocation.Membership` (whose `normList` follows
`CSLibExt.Computability.Complexity.Karp.CardinalitySubsetSum`),
`CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop`,
`CSLibExt.Complexity.NPComplete.KAnonymityMemNP`,
`CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP` and
`CSLibExt.Complexity.Parameterized.PermutationConsensusBlockMedian.Internal.Certificate`; each one
names its source.

Source: derived here.
-/

public section

namespace MetaMathlibExt.Complexity.NPComplete.ArrayPartition

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.ListChecks
open Cslib.Complexity.Karp.SSVerify (pick)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open Cslib.Complexity.PolynomialEncoding.StreamScan (blocks blocks_frame unframeBits)

/-! ### Certificates -/

-- The cell of a block: its total and its mask, one Boolean for each entry of the array, row by
-- row.
private abbrev Cell := ℕ × List (List Bool)

-- The record of an index `a`: the row interval `(h_a, h_{a+1})`, the column interval
-- `(v_a, v_{a+1})`, and the cells of the blocks `(a, b)` for `b < p`.
private abbrev Record := (ℕ × ℕ) × (ℕ × ℕ) × List Cell

-- The certificate: the size `n` of the array, the list `0, 1, …, n - 1`, and the records.
private abbrev Certificate := ℕ × List ℕ × List Record

/-! ### Helpers adapted from other modules

Each of these restates, or closely adapts, a private declaration of another module, named in its
note.
-/

-- Adapted from the private `blocks_of_decode` of
-- `CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop`.
private theorem frames_of_decode {α : Type} [BitstringEncoding α] {w : List Bool} {C : List α}
    (h : bitDecode (α := List α) w = some C) :
    ∃ bs : List (List Bool), w = (bs.map delimit).flatten ∧
      List.Forall₂ (fun b a => bitDecode (α := α) b = some a) bs C := by
  change (undelimitBlocks w).bind (List.mapM bitDecode) = some C at h
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨bs, Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hb,
    List.mapM_eq_some_iff_forall₂.mp hm⟩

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

-- Adapted from the private `unframeBits_frames` of
-- `CSLibExt.Complexity.NPComplete.KAnonymityMemNP`.
private theorem unframeBits_frames (ps : List (List Bool)) :
    unframeBits (ps.map delimit).flatten = ps.flatten := by
  induction ps with
  | nil => simp [unframeBits]
  | cons p ps ih =>
    unfold unframeBits at ih ⊢
    simp only [List.map_cons, List.flatten_cons]
    rw [blocks_frame, ih]
    simp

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

-- Same statement as the private `list_encode_le` of
-- `CSLibExt.Complexity.Parameterized.PermutationConsensusBlockMedian.Internal.Certificate`.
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

-- Adapted from the private `verify` of
-- `CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`: the instance and the certificate
-- decode, and the raw check `R` passes.
private def verify (R : List Bool → List Bool → Bool) (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := ArrayPartitionInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && R q.1 q.2

-- Adapted from the private `polyVerify` of
-- `CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`.
private theorem polyVerify {R : List Bool → List Bool → Bool}
    (hR : ∀ {X W : List Bool → List Bool}, IsPolyTime X → IsPolyTime W →
      IsPolyTime fun s => R (X s) (W s)) : IsPolyTime (verify R) := by
  have hu : IsPolyTime unframeBits :=
    Cslib.Complexity.PolynomialEncoding.StreamScan.polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hpair : PolyDecodable (ℕ × ℕ) := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have hinst : PolyDecodable ArrayPartitionInstance :=
    polyDecodable_prod (polyDecodable_list (polyDecodable_list polyDecodable_nat)) hpair
  have hcert : PolyDecodable Certificate :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod (polyDecodable_list polyDecodable_nat)
      (polyDecodable_list (polyDecodable_prod hpair (polyDecodable_prod hpair
        (polyDecodable_list (polyDecodable_prod polyDecodable_nat
          (polyDecodable_list (polyDecodable_list polyDecodable_bool))))))))
  have h := combine Bool.and (combine Bool.and (hinst _ hX) (hcert _ hW)) (hR hX hW)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits_encode, verify]

/-! ### The check on decoded instances -/

-- The row `r` lies in `[l, u)` and the column `c` in `[l', u')`.
private def inBlock (l u l' u' r c : ℕ) : Bool :=
  (!decide (r < l) && decide (r < u)) && (!decide (c < l') && decide (c < u'))

-- The mask `M` has a row for each index of `J` and an entry for each index of `J` in each row,
-- and selects the entries of the rows `[l, u)` and the columns `[l', u')`.
private def maskOk (J : List ℕ) (l u l' u' : ℕ) (M : List (List Bool)) : Bool :=
  decide (J.length = M.length) && (J.zip M).all fun q =>
    decide (J.length = q.2.length) && (J.zip q.2).all fun e => e.2 == inBlock l u l' u' q.1 e.1

-- The cell `q` of the block with the rows `[l, u)` and the columns of the record `f`: its mask
-- selects that block, the selected entries of the array add up to its total, and the total is
-- at most `K`.
private def cellOk (A : List (List ℕ)) (J : List ℕ) (K l u : ℕ) (f : Record) (q : Cell) : Bool :=
  maskOk J l u f.2.1.1 f.2.1.2 q.2 && decide ((pick A.flatten q.2.flatten).sum = q.1) &&
    !decide (K < q.1)

-- The record `e`: nonempty intervals, and one valid cell for each record `f` of `R`.
private def recOk (A : List (List ℕ)) (J : List ℕ) (K : ℕ) (R : List Record) (e : Record) : Bool :=
  decide (e.1.1 < e.1.2) && decide (e.2.1.1 < e.2.1.2) &&
    (decide (R.length = e.2.2.length) &&
      (R.zip e.2.2).all fun q => cellOk A J K e.1.1 e.1.2 q.1 q.2)

-- The check of a certificate `(n, J, R)` against a decoded instance `(A, p, K)`.
private def check (i : ArrayPartitionInstance) (C : Certificate) : Bool :=
  decide (i.1.length = C.1) && i.1.all (fun row => decide (row.length = C.1)) &&
    decide (0 < i.2.1) && isRange C.2.1 C.1 && decide (C.2.2.length = i.2.1) &&
    decide ((C.2.2.headD default).1.1 = 0) && decide ((C.2.2.headD default).2.1.1 = 0) &&
    chainTo (fun e f => decide (e.1.2 = f.1.1) && decide (e.2.1.2 = f.2.1.1)) C.2.2
      ((C.1, 0), (C.1, 0), []) &&
    C.2.2.all (recOk i.1 C.2.1 i.2.2 C.2.2)

/-! ### Sums over masks -/

private theorem pick_flatten : ∀ (A : List (List ℕ)) (M : List (List Bool)),
    A.length = M.length → (∀ k < A.length, (A.getD k []).length = (M.getD k []).length) →
      (pick A.flatten M.flatten).sum =
        ∑ k ∈ Finset.range A.length, (pick (A.getD k []) (M.getD k [])).sum
  | [], [], _, _ => by simp [pick]
  | row :: A, m :: M, hl, hk => by
    have h₀ := hk 0 (by simp)
    simp only [List.getD_cons_zero] at h₀
    rw [List.flatten_cons, List.flatten_cons, sum_pick_append _ _ _ h₀.symm,
      pick_flatten A M (by simpa using hl) fun k hk' => by
        simpa using hk (k + 1) (by simp; omega),
      List.length_cons, Finset.sum_range_succ']
    simp [add_comm]
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl

-- The mask of the block with the rows `[l, u)` and the columns `[l', u')` of an `n × n` array.
private def blockMask (n l u l' u' : ℕ) : List (List Bool) :=
  (List.range n).map fun r => (List.range n).map fun c => inBlock l u l' u' r c

private theorem getD_blockMask {n l u l' u' r c : ℕ} (hr : r < n) (hc : c < n) :
    ((blockMask n l u l' u').getD r []).getD c false = inBlock l u l' u' r c := by
  have hb : (blockMask n l u l' u').getD r [] =
      (List.range n).map fun c => inBlock l u l' u' r c := by
    rw [blockMask, List.getD_eq_getElem _ _ (by simpa using hr)]
    simp
  rw [hb, List.getD_eq_getElem _ _ (by simpa using hc)]
  simp

-- A sum over `Finset.Ico l u` of a function that vanishes from `n` on is a sum over
-- `Finset.range n`.
private theorem sum_Ico_eq {f : ℕ → ℕ} {n : ℕ} (hf : ∀ r, n ≤ r → f r = 0) (l u : ℕ) :
    ∑ r ∈ Finset.Ico l u, f r =
      ∑ r ∈ Finset.range n, if !decide (r < l) && decide (r < u) then f r else 0 := by
  rw [← Finset.sum_filter]
  have hsplit : ∑ r ∈ Finset.Ico l u, f r = ∑ r ∈ (Finset.Ico l u).filter (· < n), f r := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun r _ => ?_
    split_ifs with h
    · rfl
    · exact hf r (not_lt.mp h)
  rw [hsplit]
  congr 1
  ext r
  simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_range, Bool.and_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not, not_lt, decide_eq_true_eq]
  omega

-- On a square array, the masked sum is the block sum.
private theorem sum_blockMask {A : List (List ℕ)} {n : ℕ} (hn : A.length = n)
    (hrow : ∀ row ∈ A, row.length = n) (l u l' u' : ℕ) :
    (pick A.flatten (blockMask n l u l' u').flatten).sum =
      ∑ r ∈ Finset.Ico l u, ∑ c ∈ Finset.Ico l' u', entry A r c := by
  have hlen : ∀ k < A.length,
      (A.getD k []).length = ((blockMask n l u l' u').getD k []).length := by
    intro k hk
    rw [List.getD_eq_getElem _ _ hk, hrow _ (List.getElem_mem hk), blockMask,
      List.getD_eq_getElem _ _ (by simp; omega)]
    simp
  rw [pick_flatten A _ (by simp [blockMask, hn]) hlen, hn]
  -- Each row sum of the selected entries.
  have hrowsum : ∀ r < n, (pick (A.getD r []) ((blockMask n l u l' u').getD r [])).sum =
      if !decide (r < l) && decide (r < u) then ∑ c ∈ Finset.Ico l' u', entry A r c else 0 := by
    intro r hr
    rw [sum_pick_eq_sum_range, List.getD_eq_getElem _ _ (by omega : r < A.length),
      hrow _ (List.getElem_mem (by omega : r < A.length))]
    rw [Finset.sum_congr rfl fun c hc => by rw [getD_blockMask hr (Finset.mem_range.mp hc)]]
    have hent : ∀ c, n ≤ c → entry A r c = 0 := by
      intro c hc
      simp only [entry, List.getD_eq_getElem _ _ (by omega : r < A.length)]
      rw [List.getD_eq_default _ _ (by rw [hrow _ (List.getElem_mem _)]; exact hc)]
    rw [sum_Ico_eq hent l' u']
    split_ifs with hrow'
    · refine Finset.sum_congr rfl fun c _ => ?_
      simp only [inBlock, hrow', Bool.true_and, entry,
        List.getD_eq_getElem _ _ (by omega : r < A.length)]
    · refine Finset.sum_eq_zero fun c _ => ?_
      simp only [Bool.not_eq_true] at hrow'
      simp [inBlock, hrow']
  rw [Finset.sum_congr rfl fun r hr => hrowsum r (Finset.mem_range.mp hr)]
  have hrowz : ∀ r, n ≤ r → (∑ c ∈ Finset.Ico l' u', entry A r c) = 0 := by
    intro r hr
    refine Finset.sum_eq_zero fun c _ => ?_
    simp only [entry]
    rw [List.getD_eq_default _ _ (by omega : A.length ≤ r)]
    simp
  rw [sum_Ico_eq hrowz l u]

/-! ### Masks -/

-- The mask condition, entry by entry.
private theorem maskOk_iff {n l u l' u' : ℕ} {M : List (List Bool)} :
    maskOk (List.range n) l u l' u' M = true ↔ M.length = n ∧ ∀ r < n,
      (M.getD r []).length = n ∧ ∀ c < n, (M.getD r []).getD c false = inBlock l u l' u' r c := by
  rw [maskOk, Bool.and_eq_true, decide_eq_true_eq, List.length_range]
  constructor
  · rintro ⟨hl, h⟩
    rw [all_zip_eq_true_iff 0 [] (by simpa using hl)] at h
    refine ⟨hl.symm, fun r hr => ?_⟩
    have hr' := h r (by simpa using hr)
    rw [List.getD_eq_getElem _ _ (by simpa using hr)] at hr'
    simp only [List.getElem_range, Bool.and_eq_true, decide_eq_true_eq] at hr'
    obtain ⟨hrl, hent⟩ := hr'
    rw [all_zip_eq_true_iff 0 false (by simpa using hrl)] at hent
    refine ⟨hrl.symm, fun c hc => ?_⟩
    have := hent c (by simpa using hc)
    rw [List.getD_eq_getElem _ _ (by simpa using hc)] at this
    simpa using this
  · rintro ⟨hl, h⟩
    refine ⟨hl.symm, (all_zip_eq_true_iff 0 [] (by simpa using hl.symm)).mpr fun r hr => ?_⟩
    simp only [List.length_range] at hr
    obtain ⟨hrl, hent⟩ := h r hr
    rw [List.getD_eq_getElem _ _ (by simpa using hr)]
    simp only [List.getElem_range, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨hrl.symm, (all_zip_eq_true_iff 0 false (by simpa using hrl.symm)).mpr fun c hc => ?_⟩
    simp only [List.length_range] at hc
    rw [List.getD_eq_getElem _ _ (by simpa using hc)]
    simpa using hent c hc

private theorem maskOk_blockMask (n l u l' u' : ℕ) :
    maskOk (List.range n) l u l' u' (blockMask n l u l' u') = true := by
  refine maskOk_iff.mpr ⟨by simp [blockMask], fun r hr => ⟨?_, fun c hc => getD_blockMask hr hc⟩⟩
  rw [blockMask, List.getD_eq_getElem _ _ (by simpa using hr)]
  simp

-- A passing mask is the mask of its block.
private theorem eq_blockMask {n l u l' u' : ℕ} {M : List (List Bool)}
    (h : maskOk (List.range n) l u l' u' M = true) : M = blockMask n l u l' u' := by
  obtain ⟨hl, h⟩ := maskOk_iff.mp h
  apply List.ext_getElem (by simp [blockMask, hl])
  intro r hr _
  have hr' : r < n := by omega
  obtain ⟨hrl, hent⟩ := h r hr'
  rw [List.getD_eq_getElem _ _ hr] at hrl hent
  have hb : (blockMask n l u l' u')[r]'(by simpa [blockMask] using hr') =
      (List.range n).map fun c => inBlock l u l' u' r c := by
    simp [blockMask]
  rw [hb]
  apply List.ext_getElem (by simp [hrl])
  intro c hc _
  have := hent c (by omega)
  rw [List.getD_eq_getElem _ _ hc] at this
  simp [this]

/-! ### Soundness and completeness -/

-- Dividers from the records: the lower ends of the intervals of the records, then `n`.
private def rowDividers (n : ℕ) (R : List Record) : List ℕ := R.map (fun e => e.1.1) ++ [n]

private def colDividers (n : ℕ) (R : List Record) : List ℕ := R.map (fun e => e.2.1.1) ++ [n]

private theorem getD_dividers {n : ℕ} {R : List Record} {k : ℕ} (hk : k < R.length) :
    (rowDividers n R).getD k 0 = (R.getD k default).1.1 ∧
      (colDividers n R).getD k 0 = (R.getD k default).2.1.1 := by
  have h₁ : k < (R.map fun e : Record => e.1.1).length := by simpa using hk
  have h₂ : k < (R.map fun e : Record => e.2.1.1).length := by simpa using hk
  simp only [rowDividers, colDividers, List.getD_append _ _ _ _ h₁, List.getD_append _ _ _ _ h₂,
    List.getD_eq_getElem _ _ h₁, List.getD_eq_getElem _ _ h₂, List.getD_eq_getElem _ _ hk,
    List.getElem_map, and_self]

private theorem getD_dividers_last {n : ℕ} {R : List Record} :
    (rowDividers n R).getD R.length 0 = n ∧ (colDividers n R).getD R.length 0 = n := by
  simp only [rowDividers, colDividers]
  rw [List.getD_append_right _ _ _ _ (by simp), List.getD_append_right _ _ _ _ (by simp)]
  simp

/-- **Soundness.** A passing certificate gives a well-formed instance and dividers whose blocks
all have sums at most `K`. -/
private theorem check_sound {i : ArrayPartitionInstance} {C : Certificate}
    (h : check i C = true) : WellFormed i ∧ ArrayPartitionFeasible i := by
  obtain ⟨A, p, K⟩ := i
  obtain ⟨n, J, R⟩ := C
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hn, hrow⟩, hp⟩, hJ⟩, hRp⟩, hR0h⟩, hR0v⟩, hRl⟩, hrec⟩ := h
  obtain ⟨-, rfl⟩ := isRange_eq_true_iff.mp hJ
  obtain ⟨hRne, hchain⟩ := (chainTo_eq_true_iff (default : Record)).mp hRl
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchain
  have hR0 : R.headD default = R.getD 0 default := by cases R <;> simp
  -- The upper ends of the intervals of record `k` are the next dividers.
  have hnext : ∀ k < R.length, (rowDividers n R).getD (k + 1) 0 = (R.getD k default).1.2 ∧
      (colDividers n R).getD (k + 1) 0 = (R.getD k default).2.1.2 := by
    intro k hk
    obtain ⟨hc₁, hc₂⟩ := hchain k hk
    by_cases hk' : k + 1 < R.length
    · rw [List.getD_append _ _ _ _ hk'] at hc₁ hc₂
      rw [(getD_dividers hk').1, (getD_dividers hk').2, hc₁, hc₂]
      exact ⟨rfl, rfl⟩
    · rw [List.getD_append_right _ _ _ _ (by omega)] at hc₁ hc₂
      simp only [show k + 1 - R.length = 0 by omega, List.getD_cons_zero] at hc₁ hc₂
      rw [show k + 1 = R.length by omega, getD_dividers_last.1, getD_dividers_last.2, hc₁, hc₂]
      exact ⟨rfl, rfl⟩
  -- The facts of each record.
  have hreck : ∀ k < R.length, recOk A (List.range n) K R (R.getD k default) = true := by
    intro k hk
    rw [List.getD_eq_getElem _ _ hk]
    exact hrec _ (List.getElem_mem _)
  refine ⟨⟨fun row hr => (hrow row hr).trans hn.symm, hp⟩, rowDividers n R, colDividers n R,
    ?_, ?_, ?_⟩
  all_goals dsimp only
  · refine ⟨by simp [rowDividers, hRp], by rw [(getD_dividers (by omega)).1, ← hR0, hR0h],
      by rw [← hRp, getD_dividers_last.1, hn], fun k hk => ?_⟩
    have := hreck k (by omega)
    simp only [recOk, Bool.and_eq_true, decide_eq_true_eq] at this
    rw [(getD_dividers (by omega)).1, (hnext k (by omega)).1]
    exact this.1.1
  · refine ⟨by simp [colDividers, hRp], by rw [(getD_dividers (by omega)).2, ← hR0, hR0v],
      by rw [← hRp, getD_dividers_last.2, hn], fun k hk => ?_⟩
    have := hreck k (by omega)
    simp only [recOk, Bool.and_eq_true, decide_eq_true_eq] at this
    rw [(getD_dividers (by omega)).2, (hnext k (by omega)).2]
    exact this.1.2
  · intro a ha b hb
    have := hreck a (by omega)
    simp only [recOk, Bool.and_eq_true, decide_eq_true_eq] at this
    obtain ⟨-, hlen, hcells⟩ := this
    have hq := (all_zip_eq_true_iff default default hlen).mp hcells b (by omega)
    simp only [cellOk, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      decide_eq_false_iff_not, not_lt] at hq
    obtain ⟨⟨hmask, hsum⟩, hK⟩ := hq
    rw [eq_blockMask hmask, sum_blockMask hn hrow] at hsum
    unfold blockSum
    rw [(getD_dividers (by omega)).1, (hnext a (by omega)).1, (getD_dividers (by omega)).2,
      (hnext b (by omega)).2, hsum]
    exact hK

-- Dividers increase from `0` to `n`, so the `k`-th lies in `[k, n]`.
private theorem dividers_bounds {n p : ℕ} {d : List ℕ} (hd : IsDividers n p d) {k : ℕ}
    (hk : k ≤ p) : k ≤ d.getD k 0 ∧ d.getD k 0 ≤ n := by
  obtain ⟨-, h0, hpn, hlt⟩ := hd
  have hup : ∀ j ≤ p, j ≤ d.getD j 0 := by
    intro j hj
    induction j with
    | zero => omega
    | succ j ih => have := hlt j (by omega); have := ih (by omega); omega
  have hdown : ∀ j ≤ p, d.getD (p - j) 0 + j ≤ n := by
    intro j hj
    induction j with
    | zero => simp only [Nat.sub_zero, Nat.add_zero, hpn, le_refl]
    | succ j ih =>
      have h₁ := hlt (p - (j + 1)) (by omega)
      rw [show p - (j + 1) + 1 = p - j by omega] at h₁
      have := ih (by omega)
      omega
  refine ⟨hup k hk, ?_⟩
  have := hdown (p - k) (by omega)
  rw [show p - (p - k) = k by omega] at this
  omega

-- The certificate built from dividers `hs` and `vs` of an `n × n` array.
private def certOf (A : List (List ℕ)) (p : ℕ) (hs vs : List ℕ) : Certificate :=
  (A.length, List.range A.length, (List.range p).map fun a =>
    ((hs.getD a 0, hs.getD (a + 1) 0), (vs.getD a 0, vs.getD (a + 1) 0), (List.range p).map fun b =>
      (blockSum A hs vs a b,
        blockMask A.length (hs.getD a 0) (hs.getD (a + 1) 0) (vs.getD b 0) (vs.getD (b + 1) 0))))

private theorem getD_range {m k : ℕ} (hk : k < m) : (List.range m).getD k 0 = k := by
  rw [List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_range]

/-- **Completeness.** Dividers whose blocks all have sums at most `K` give a passing certificate:
the size `n`, the list `0, 1, …, n - 1`, and for each index `a` the intervals of `a` and, for each
`b`, the sum and the mask of block `(a, b)`. -/
private theorem check_complete {A : List (List ℕ)} {p K : ℕ} {hs vs : List ℕ}
    (hrow : ∀ row ∈ A, row.length = A.length) (hp : 0 < p) (hh : IsDividers A.length p hs)
    (hv : IsDividers A.length p vs) (hblock : ∀ a < p, ∀ b < p, blockSum A hs vs a b ≤ K) :
    check (A, p, K) (certOf A p hs vs) = true := by
  have hpn : p ≤ A.length := (dividers_bounds hh le_rfl).1.trans (dividers_bounds hh le_rfl).2
  obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
  unfold check certOf
  simp only [Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨by simp, List.all_eq_true.mpr fun row hr => decide_eq_true (hrow row hr)⟩,
    decide_eq_true hp⟩, isRange_eq_true_iff.mpr ⟨by omega, rfl⟩⟩, by simp⟩, ?_⟩, ?_⟩, ?_⟩,
    List.all_eq_true.mpr ?_⟩
  · simpa [List.range_succ_eq_map] using hh.2.1
  · simpa [List.range_succ_eq_map] using hv.2.1
  · refine (chainTo_eq_true_iff (default : Record)).mpr ⟨by simp, fun k hk => ?_⟩
    simp only [List.length_map, List.length_range] at hk
    rw [getD_map_of_lt (by simpa using hk) 0, getD_range hk]
    by_cases hk' : k + 1 < p' + 1
    · rw [List.getD_append _ _ _ _ (by simpa using hk'), getD_map_of_lt (by simpa using hk') 0,
        getD_range hk']
      simp
    · rw [List.getD_append_right _ _ _ _ (by simp; omega)]
      simp only [List.length_map, List.length_range, show k + 1 - (p' + 1) = 0 by omega,
        List.getD_cons_zero, Bool.and_eq_true, decide_eq_true_eq]
      rw [show k + 1 = p' + 1 by omega]
      exact ⟨hh.2.2.1, hv.2.2.1⟩
  · intro e he
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp he
    simp only [List.mem_range] at ha
    simp only [recOk, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨hh.2.2.2 a ha, hv.2.2.2 a ha⟩, by simp, ?_⟩
    rw [all_zip_eq_true_iff default default (by simp)]
    intro b hb
    simp only [List.length_map, List.length_range] at hb
    rw [getD_map_of_lt (by simpa using hb) 0, getD_range hb, getD_map_of_lt (by simpa using hb) 0,
      getD_range hb]
    simp only [cellOk, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      decide_eq_false_iff_not, not_lt]
    refine ⟨⟨maskOk_blockMask _ _ _ _ _, ?_⟩, hblock a ha b hb⟩
    rw [sum_blockMask rfl (fun row hr => hrow row hr)]
    rfl

/-! ### The check on raw bit strings -/

-- `inBlock` on raw numbers.
private def inBlockRaw (l u l' u' r c : List Bool) : Bool :=
  (!decide (decodeNat r < decodeNat l) && decide (decodeNat r < decodeNat u)) &&
    (!decide (decodeNat c < decodeNat l') && decide (decodeNat c < decodeNat u'))

-- The fields of a raw tuple `delimit t₀ ++ delimit t₁ ++ delimit t₂ ++ delimit t₃ ++ t₄`.
private def fld₀ (q : List Bool) : List Bool := firstFrame q

private def fld₁ (q : List Bool) : List Bool := firstFrame (afterFrame q)

private def fld₂ (q : List Bool) : List Bool := firstFrame (afterFrame (afterFrame q))

private def fld₃ (q : List Bool) : List Bool := firstFrame (afterFrame (afterFrame (afterFrame q)))

private def fld₄ (q : List Bool) : List Bool := afterFrame (afterFrame (afterFrame (afterFrame q)))

-- One entry of a mask row: the bit `b` at the column `c`, read on `delimit ctx ++ delimit c ++ b`
-- with `ctx = (r, l, u, l', u')`.
private def bitRaw (ctx c b : List Bool) : Bool :=
  b.headD false == inBlockRaw (fld₁ ctx) (fld₂ ctx) (fld₃ ctx) (fld₄ ctx) (fld₀ ctx) c

-- One mask row `m` at the row `r`, with `ctx = (J, l, u, l', u')`.
private def rowRaw (ctx r m : List Bool) : Bool :=
  all2 bitRaw (delimit r ++ afterFrame ctx) (firstFrame ctx) m

-- A mask `M`, with `ctx = (J, l, u, l', u')`.
private def maskRaw (ctx M : List Bool) : Bool := all2 rowRaw ctx (firstFrame ctx) M

-- The cell `q = (t, M)` of the block with the rows of `ctx` and the columns of the record `f`,
-- with `ctx = (J, a, K, l, u)` and `a` the normalized flattened array.
private def cellRaw (ctx f q : List Bool) : Bool :=
  maskRaw (delimit (fld₀ ctx) ++ (delimit (fld₃ ctx) ++ (delimit (fld₄ ctx) ++
      (delimit (firstFrame (fld₁ f)) ++ afterFrame (fld₁ f))))) (afterFrame q) &&
    Cslib.Complexity.Karp.SSVerify.ssCheck
      (delimit (Cslib.Complexity.FramedCNF.normalizeNat (firstFrame q)) ++ fld₁ ctx)
      (unframeBits (unframeBits (afterFrame q))) &&
    !decide (decodeNat (fld₂ ctx) < decodeNat (firstFrame q))

-- The record `e`, with `ctx = (J, a, K, R)`.
private def recRaw (ctx e : List Bool) : Bool :=
  decide (decodeNat (firstFrame (fld₀ e)) < decodeNat (afterFrame (fld₀ e))) &&
    decide (decodeNat (firstFrame (fld₁ e)) < decodeNat (afterFrame (fld₁ e))) &&
    all2 cellRaw (delimit (fld₀ ctx) ++ (delimit (fld₁ ctx) ++ (delimit (fld₂ ctx) ++ fld₀ e)))
      (afterFrame (afterFrame (afterFrame ctx))) (afterFrame (afterFrame e))

-- Consecutive records `e` and `f`: the intervals of `e` end where those of `f` start.
private def linkRaw (_ e f : List Bool) : Bool :=
  decide (decodeNat (afterFrame (fld₀ e)) = decodeNat (firstFrame (fld₀ f))) &&
    decide (decodeNat (afterFrame (fld₁ e)) = decodeNat (firstFrame (fld₁ f)))

-- The entry after the last record: both intervals start at `n`.
private def padRaw (n : List Bool) : List Bool := delimit (delimit n) ++ delimit (delimit n)

-- The check on a raw instance `x = (A, p, K)` and a raw certificate `w = (n, J, R)`.
private def checkRaw (x w : List Bool) : Bool :=
  frameCountEq (fld₀ w) (fld₀ x) && allF (fun n row => frameCountEq n row) (fld₀ w) (fld₀ x) &&
    decide (decodeNat [] < decodeNat (fld₁ x)) && isRangeRaw (fld₁ w) (fld₀ w) &&
    frameCountEq (fld₁ x) (afterFrame (afterFrame w)) &&
    decide (decodeNat (firstFrame (fld₀ (firstFrame (afterFrame (afterFrame w))))) = 0) &&
    decide (decodeNat (firstFrame (fld₁ (firstFrame (afterFrame (afterFrame w))))) = 0) &&
    chainToRaw linkRaw [] (afterFrame (afterFrame w)) (padRaw (fld₀ w)) &&
    allF recRaw (delimit (fld₁ w) ++ (delimit (normList (unframeBits (fld₀ x))) ++
      (delimit (afterFrame (afterFrame x)) ++ afterFrame (afterFrame w))))
      (afterFrame (afterFrame w))

/-! ### The raw check reads the decoded check -/

private theorem pair_fields {q : List Bool} {a b : ℕ} (h : bitDecode q = some (a, b)) :
    decodeNat (firstFrame q) = a ∧ decodeNat (afterFrame q) = b :=
  ⟨nat_decode (decode_pair_fields h).1, nat_decode (decode_pair_fields h).2⟩

private theorem record_fields {e : List Bool} {r : Record} (h : bitDecode e = some r) :
    bitDecode (fld₀ e) = some r.1 ∧ bitDecode (fld₁ e) = some r.2.1 ∧
      bitDecode (afterFrame (afterFrame e)) = some r.2.2 := by
  obtain ⟨h₀, h'⟩ := decode_pair_fields h
  obtain ⟨h₁, h₂⟩ := decode_pair_fields h'
  exact ⟨h₀, h₁, h₂⟩

-- The raw array, flattened and normalized, is the encoding of the flattened decoded array.
private theorem normList_flat {x : List Bool} {A : List (List ℕ)} (h : bitDecode x = some A) :
    normList (unframeBits x) = bitEncode A.flatten := by
  obtain ⟨bs, rfl, hf⟩ := frames_of_decode h
  rw [unframeBits_frames]
  -- Each row is the frames of its entries.
  have hrows : ∀ {bs : List (List Bool)} {A : List (List ℕ)},
      List.Forall₂ (fun b a => bitDecode (α := List ℕ) b = some a) bs A →
      ∃ es : List (List Bool), bs.flatten = (es.map delimit).flatten ∧
        es.map decodeNat = A.flatten := by
    intro bs A hf
    induction hf with
    | nil => exact ⟨[], rfl, rfl⟩
    | @cons b a bs A hba _ ih =>
      obtain ⟨es, hes, hmap⟩ := ih
      obtain ⟨es', rfl, hf'⟩ := frames_of_decode hba
      have hm' : es'.map decodeNat = a := by
        clear hba
        induction hf' with
        | nil => rfl
        | cons h _ ih' => simp [nat_decode h, ih']
      refine ⟨es' ++ es, ?_, ?_⟩
      · rw [List.flatten_cons, hes, List.map_append, List.flatten_append]
      · rw [List.map_append, hmap, hm', List.flatten_cons]
  obtain ⟨es, hes, hmap⟩ := hrows hf
  rw [hes, normList_frames, ← hmap, Cslib.Complexity.PolynomialEncoding.encode_decoded_nat_blocks]
  simp [List.map_map, Function.comp_def]

-- The raw mask, unframed twice, is the flattened decoded mask.
private theorem unframe_mask {m : List Bool} {M : List (List Bool)} (h : bitDecode m = some M) :
    unframeBits (unframeBits m) = M.flatten := by
  obtain ⟨bs, rfl, hf⟩ := frames_of_decode h
  clear h
  rw [unframeBits_frames]
  induction hf with
  | nil => simp [unframeBits]
  | @cons b row bs M hb _ ih =>
    obtain ⟨cs, rfl, hc⟩ := frames_of_decode hb
    have hcs : unframeBits ((cs.map delimit).flatten ++ bs.flatten) =
        row ++ unframeBits bs.flatten := by
      clear hb
      induction hc with
      | nil => rfl
      | @cons c bit cs row hcb _ ih' =>
        rw [List.map_cons, List.flatten_cons, List.append_assoc]
        unfold unframeBits at ih' ⊢
        rw [blocks_frame, ih', bool_eq_of_decode hcb]
        simp
    rw [List.flatten_cons, hcs, ih, List.flatten_cons]

private theorem maskRaw_eq {J m l u l' u' : List Bool} {Jl : List ℕ} {M : List (List Bool)}
    (hJ : bitDecode J = some Jl) (hm : bitDecode m = some M) :
    maskRaw (delimit J ++ (delimit l ++ (delimit u ++ (delimit l' ++ u')))) m =
      maskOk Jl (decodeNat l) (decodeNat u) (decodeNat l') (decodeNat u') M := by
  unfold maskOk
  simp only [maskRaw, firstFrame_delimit]
  refine all2_decode (Q := fun r mrow => decide (Jl.length = mrow.length) && (Jl.zip mrow).all
    fun e => e.2 == inBlock (decodeNat l) (decodeNat u) (decodeNat l') (decodeNat u') r e.1)
    hJ hm fun r row a mrow hr hrow => ?_
  simp only [rowRaw, afterFrame_delimit, firstFrame_delimit]
  refine all2_decode (Q := fun c bit => bit == inBlock (decodeNat l) (decodeNat u) (decodeNat l')
    (decodeNat u') a c) hJ hrow fun c b c' bit hc hb => ?_
  simp only [bitRaw, fld₀, fld₁, fld₂, fld₃, fld₄, firstFrame_delimit, afterFrame_delimit,
    bool_eq_of_decode hb, List.headD_cons, inBlockRaw, inBlock, nat_decode hr, nat_decode hc]

private theorem cellRaw_eq {J a k l u f q : List Bool} {Jl : List ℕ} {A : List (List ℕ)} {K : ℕ}
    {fr : Record} {qc : Cell} (hJ : bitDecode J = some Jl) (ha : a = bitEncode A.flatten)
    (hk : decodeNat k = K) (hf : bitDecode f = some fr) (hq : bitDecode q = some qc) :
    cellRaw (delimit J ++ (delimit a ++ (delimit k ++ (delimit l ++ u)))) f q =
      cellOk A Jl K (decodeNat l) (decodeNat u) fr qc := by
  obtain ⟨-, hv, -⟩ := record_fields hf
  obtain ⟨hlo, hhi⟩ := pair_fields hv
  obtain ⟨t, M⟩ := qc
  obtain ⟨ht, hM⟩ := decode_pair_fields hq
  simp only [cellRaw, fld₀, fld₁, fld₂, fld₃, fld₄, firstFrame_delimit, afterFrame_delimit]
  simp only [fld₁] at hlo hhi
  rw [maskRaw_eq hJ hM, ha, unframe_mask hM, ssCheck_delimit_normalizeNat_append, nat_decode ht,
    hlo, hhi, hk]
  rfl

private theorem recRaw_eq {J a k R e : List Bool} {Jl : List ℕ} {A : List (List ℕ)} {K : ℕ}
    {Rl : List Record} {er : Record} (hJ : bitDecode J = some Jl) (ha : a = bitEncode A.flatten)
    (hk : decodeNat k = K) (hR : bitDecode R = some Rl) (he : bitDecode e = some er) :
    recRaw (delimit J ++ (delimit a ++ (delimit k ++ R))) e = recOk A Jl K Rl er := by
  obtain ⟨hh, hv, hc⟩ := record_fields he
  obtain ⟨hl, hu⟩ := pair_fields hh
  obtain ⟨hl', hu'⟩ := pair_fields hv
  unfold recOk
  simp only [recRaw, fld₀, fld₁, fld₂, firstFrame_delimit, afterFrame_delimit]
  simp only [fld₀, fld₁] at hl hu hl' hu'
  simp only [hl, hu, hl', hu']
  congr 1
  have hfe : firstFrame e = delimit (firstFrame (firstFrame e)) ++ afterFrame (firstFrame e) := by
    obtain ⟨p, r, hpr, -, -⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hh
    simp only [fld₀] at hpr
    rw [hpr, firstFrame_delimit, afterFrame_delimit]
  rw [hfe]
  refine all2_decode hR hc fun f q fr qc hf hq => ?_
  rw [cellRaw_eq hJ ha hk hf hq, hl, hu]

private theorem padRaw_decode (n : List Bool) :
    bitDecode (α := Record) (padRaw n) = some ((decodeNat n, 0), (decodeNat n, 0), []) := by
  have h : ∀ p, undelimit (delimit p) = some (p, []) := fun p => by
    simpa using undelimit_delimit p []
  simp only [padRaw, Cslib.Complexity.Karp.ManipulationInstance.bitDecode_prod_eq,
    undelimit_delimit, h, Option.bind_some]
  rfl

/-- On a decoded instance and certificate, the raw check is the check. -/
private theorem checkRaw_eq {x w : List Bool} {i : ArrayPartitionInstance} {C : Certificate}
    (hx : bitDecode x = some i) (hw : bitDecode w = some C) : checkRaw x w = check i C := by
  obtain ⟨A, p, K⟩ := i
  obtain ⟨n, Jl, Rl⟩ := C
  obtain ⟨hA, hx'⟩ := decode_pair_fields hx
  obtain ⟨hp, hK⟩ := decode_pair_fields hx'
  obtain ⟨hn, hw'⟩ := decode_pair_fields hw
  obtain ⟨hJ, hR⟩ := decode_pair_fields hw'
  have hn' := nat_decode hn
  -- The heads of the records.
  have hR0 : decodeNat (firstFrame (fld₀ (firstFrame (afterFrame (afterFrame w))))) =
        (Rl.headD default).1.1 ∧
      decodeNat (firstFrame (fld₁ (firstFrame (afterFrame (afterFrame w))))) =
        (Rl.headD default).2.1.1 := by
    cases Rl with
    | nil =>
      simp only [fld₀, fld₁, eq_nil_of_bitDecode_eq_nil hR, firstFrame_nil, afterFrame_nil]
      exact ⟨rfl, rfl⟩
    | cons e L' =>
      obtain ⟨hh, hv, -⟩ := record_fields (bitDecode_firstFrame_of_bitDecode_eq_cons hR)
      exact ⟨(pair_fields hh).1, (pair_fields hv).1⟩
  unfold check checkRaw
  simp only [fld₀, fld₁] at hR0 ⊢
  rw [frameCountEq_decode hA,
    allF_decode hA (Q := fun row => decide (row.length = n)) fun b row hb => by
      rw [frameCountEq_decode hb, hn'],
    isRangeRaw_eq hJ hn,
    frameCountEq_decode hR,
    chainToRaw_eq (Q := fun e f => decide (e.1.2 = f.1.1) && decide (e.2.1.2 = f.2.1.1)) hR
      (padRaw_decode _) fun b b' a a' hb hb' => by
      obtain ⟨hh, hv, -⟩ := record_fields hb
      obtain ⟨hh', hv', -⟩ := record_fields hb'
      simp only [linkRaw, (pair_fields hh).2, (pair_fields hv).2, (pair_fields hh').1,
        (pair_fields hv').1],
    allF_decode hR fun e er he => recRaw_eq hJ (normList_flat hA) (nat_decode hK) hR he]
  simp only [hn', nat_decode hp, hR0.1, hR0.2, show decodeNat ([] : List Bool) = 0 from rfl]

/-! ### The raw check is polynomial-time -/

private theorem polyFld₀ : IsPolyTime fld₀ := polyFirstFrame

private theorem polyFld₁ : IsPolyTime fld₁ := polyAfterFrame.comp polyFirstFrame

private theorem polyFld₂ : IsPolyTime fld₂ :=
  (polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame

private theorem polyFld₃ : IsPolyTime fld₃ :=
  ((polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame).comp polyFirstFrame

private theorem polyFld₄ : IsPolyTime fld₄ :=
  ((polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame).comp polyAfterFrame

private theorem polyUnframe : IsPolyTime unframeBits :=
  Cslib.Complexity.PolynomialEncoding.StreamScan.polyBlocks _ _ _

private theorem polyInBlockRaw {l u l' u' r c : List Bool → List Bool} (hl : IsPolyTime l)
    (hu : IsPolyTime u) (hl' : IsPolyTime l') (hu' : IsPolyTime u') (hr : IsPolyTime r)
    (hc : IsPolyTime c) : IsPolyTime fun s => inBlockRaw (l s) (u s) (l' s) (u' s) (r s) (c s) :=
  combine Bool.and (combine Bool.and (polyNotB (polyNatLt hr hl)) (polyNatLt hr hu))
    (combine Bool.and (polyNotB (polyNatLt hc hl')) (polyNatLt hc hu'))

private theorem polyBitRaw : IsPolyTime fun s =>
    bitRaw (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  exact combine (fun a b => a == b) (polyHead (hA.comp hA))
    (polyInBlockRaw (hF.comp polyFld₁) (hF.comp polyFld₂) (hF.comp polyFld₃) (hF.comp polyFld₄)
      (hF.comp polyFld₀) (hA.comp hF))

private theorem polyRowRaw : IsPolyTime fun s =>
    rowRaw (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  exact polyAll2 polyBitRaw (polyPack (hA.comp hF) (hF.comp hA)) (hF.comp hF) (hA.comp hA)

private theorem polyMaskRaw {c M : List Bool → List Bool} (hc : IsPolyTime c)
    (hM : IsPolyTime M) : IsPolyTime fun s => maskRaw (c s) (M s) :=
  polyAll2 polyRowRaw hc (hc.comp polyFirstFrame) hM

private theorem polyCellRaw : IsPolyTime fun s =>
    cellRaw (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hctx := hF
  have hf := hA.comp hF
  have hq := hA.comp hA
  have hmask := polyMaskRaw (polyPack (hctx.comp polyFld₀) (polyPack (hctx.comp polyFld₃)
    (polyPack (hctx.comp polyFld₄) (polyPack ((hf.comp polyFld₁).comp hF)
      ((hf.comp polyFld₁).comp hA))))) (hq.comp hA)
  have hnorm := (hq.comp hF).comp
    Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat
  have hss := (Cslib.Complexity.PolynomialEncoding.StreamScan.polyPair
    (polyPack hnorm (hctx.comp polyFld₁)) (((hq.comp hA).comp polyUnframe).comp polyUnframe)).comp
    Cslib.Complexity.Karp.isPolyTime_ssCheck
  exact combine Bool.and (combine Bool.and hmask hss)
    (polyNotB (polyNatLt (hctx.comp polyFld₂) (hq.comp hF)))

private theorem polyRecRaw : IsPolyTime fun s => recRaw (firstFrame s) (afterFrame s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have he := hA
  exact combine Bool.and (combine Bool.and
    (polyNatLt ((he.comp polyFld₀).comp hF) ((he.comp polyFld₀).comp hA))
    (polyNatLt ((he.comp polyFld₁).comp hF) ((he.comp polyFld₁).comp hA)))
    (polyAll2 polyCellRaw (polyPack (hF.comp polyFld₀) (polyPack (hF.comp polyFld₁)
      (polyPack (hF.comp polyFld₂) (he.comp polyFld₀)))) (((hF.comp hA).comp hA).comp hA)
      ((he.comp hA).comp hA))

private theorem polyLinkRaw : IsPolyTime fun s =>
    linkRaw (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have he := hA.comp hF
  have hf := hA.comp hA
  exact combine Bool.and
    (polyNatEq ((he.comp polyFld₀).comp hA) ((hf.comp polyFld₀).comp hF))
    (polyNatEq ((he.comp polyFld₁).comp hA) ((hf.comp polyFld₁).comp hF))

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hn := hW.comp polyFld₀
  have hJ := hW.comp polyFld₁
  have hR := (hW.comp hA).comp hA
  have hAr := hX.comp polyFld₀
  have hp := hX.comp polyFld₁
  have hK := (hX.comp hA).comp hA
  have hlen : IsPolyTime fun s => (fun n row => frameCountEq n row) (firstFrame s) (afterFrame s) :=
    polyFrameCountEq hF hA
  have hR0 := hR.comp hF
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
      (polyFrameCountEq hn hAr) (polyAllF hlen hn hAr))
      (polyNatLt (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst []) hp))
      (polyIsRangeRaw hJ hn))
      (polyFrameCountEq hp hR))
      (polyNatEq ((hR0.comp polyFld₀).comp hF)
        (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst [])))
      (polyNatEq ((hR0.comp polyFld₁).comp hF)
        (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst [])))
    (polyChainToRaw polyLinkRaw (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst []) hR
      (polyPack (hn.comp Cslib.Complexity.PolynomialEncoding.StreamScan.polyDelimit)
        ((hn.comp Cslib.Complexity.PolynomialEncoding.StreamScan.polyDelimit).comp
          Cslib.Complexity.PolynomialEncoding.StreamScan.polyDelimit))))
    (polyAllF polyRecRaw (polyPack hJ (polyPack ((hAr.comp polyUnframe).comp polyNormList)
      (polyPack hK hR))) hR)

/-! ### The certificate is short -/

-- A mask of an `n × n` array has at most `n (6 n + 1)` bits.
private theorem length_blockMask_le (n l u l' u' : ℕ) :
    (bitEncode (blockMask n l u l' u')).length ≤ n * (6 * n + 1) := by
  have hrow : ∀ r ∈ blockMask n l u l' u', (bitEncode r).length ≤ 3 * n := by
    intro r hr
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hr
    have h := length_encode_list_le 1 ((List.range n).map fun c => inBlock l u l' u' i c)
      fun b _ => le_of_eq rfl
    simp only [List.length_map, List.length_range] at h
    omega
  have h := length_encode_list_le (3 * n) _ hrow
  have hl : (blockMask n l u l' u').length = n := by simp [blockMask]
  rw [hl] at h
  exact h.trans (le_of_eq (by ring))

-- The certificate built from dividers has at most `100 (|x| + 1)²` bits.
private theorem length_certOf_le {x : List Bool} {A : List (List ℕ)} {p K : ℕ} {hs vs : List ℕ}
    (hx : bitDecode x = some (A, p, K)) (hrow : ∀ row ∈ A, row.length = A.length)
    (hh : IsDividers A.length p hs) (hv : IsDividers A.length p vs)
    (hblock : ∀ a < p, ∀ b < p, blockSum A hs vs a b ≤ K) :
    (bitEncode (certOf A p hs vs)).length ≤ 100 * (x.length + 1) ^ 2 := by
  obtain ⟨hA, hx'⟩ := decode_pair_fields hx
  obtain ⟨-, hK⟩ := decode_pair_fields hx'
  have f₁ := length_frames x
  have f₂ := length_frames (afterFrame x)
  have hnL : A.length ≤ x.length :=
    (Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hA).trans (by omega)
  have hnn : A.length * A.length ≤ x.length := by
    have h := sum_le_of_decode (fun row : List ℕ => row.length)
      (fun q row hq => Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hq) hA
    rw [List.map_congr_left hrow] at h
    simp only [List.map_const', List.sum_replicate, smul_eq_mul] at h
    omega
  have hKs : K.size ≤ x.length + 1 := by
    have := size_decodeNat_le (afterFrame (afterFrame x))
    rw [nat_decode hK] at this
    omega
  have hpn : p ≤ A.length := (dividers_bounds hh le_rfl).1.trans (dividers_bounds hh le_rfl).2
  -- Write `n` for the size and `L` for the length of the input.
  set n := A.length
  generalize x.length = L at hnL hnn hKs ⊢
  have hsize : ∀ k ≤ n, k.size ≤ n := fun k hk =>
    (Nat.size_le_size hk).trans (Nat.size_le.mpr Nat.lt_two_pow_self)
  -- A cell, a record, the records, and the list of indices.
  have hcell : ∀ a < p, ∀ b < p, (bitEncode ((blockSum A hs vs a b, blockMask n (hs.getD a 0)
      (hs.getD (a + 1) 0) (vs.getD b 0) (vs.getD (b + 1) 0)) : Cell)).length ≤ 9 * L + 3 := by
    intro a ha b hb
    have hM := length_blockMask_le n (hs.getD a 0) (hs.getD (a + 1) 0) (vs.getD b 0)
      (vs.getD (b + 1) 0)
    have ht := (Nat.size_le_size (hblock a ha b hb)).trans hKs
    change (delimit (bitEncode (blockSum A hs vs a b)) ++ bitEncode (blockMask n (hs.getD a 0)
      (hs.getD (a + 1) 0) (vs.getD b 0) (vs.getD (b + 1) 0))).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
    nlinarith
  have hpair : ∀ (d : List ℕ), IsDividers n p d → ∀ a < p,
      (bitEncode (d.getD a 0, d.getD (a + 1) 0)).length ≤ 3 * n + 1 := by
    intro d hd a ha
    have h₁ := hsize _ (dividers_bounds hd (k := a) (by omega)).2
    have h₂ := hsize _ (dividers_bounds hd (k := a + 1) (by omega)).2
    change (delimit (bitEncode (d.getD a 0)) ++ bitEncode (d.getD (a + 1) 0)).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
    omega
  have hrec : ∀ e ∈ (certOf A p hs vs).2.2,
      (bitEncode e).length ≤ 12 * n + 6 + p * (18 * L + 7) := by
    intro e he
    simp only [certOf, List.mem_map, List.mem_range] at he
    obtain ⟨a, ha, rfl⟩ := he
    have hcells := length_encode_list_le (9 * L + 3) ((List.range p).map fun b =>
      ((blockSum A hs vs a b, blockMask n (hs.getD a 0) (hs.getD (a + 1) 0) (vs.getD b 0)
        (vs.getD (b + 1) 0)) : Cell)) fun q hq => by
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hq
      exact hcell a ha b (List.mem_range.mp hb)
    simp only [List.length_map, List.length_range] at hcells
    have h₁ := hpair hs hh a ha
    have h₂ := hpair vs hv a ha
    change (delimit (bitEncode (hs.getD a 0, hs.getD (a + 1) 0)) ++
      (delimit (bitEncode (vs.getD a 0, vs.getD (a + 1) 0)) ++
        bitEncode ((List.range p).map fun b => ((blockSum A hs vs a b, blockMask n (hs.getD a 0)
          (hs.getD (a + 1) 0) (vs.getD b 0) (vs.getD (b + 1) 0)) : Cell)))).length ≤ _
    simp only [List.length_append, length_delimit]
    nlinarith
  have hR := length_encode_list_le _ _ hrec
  have hJ := Cslib.Complexity.PolynomialEncoding.list_nat_encode_length_le (List.range n) n
    fun k hk => hsize k (List.mem_range.mp hk).le
  have hRl : (certOf A p hs vs).2.2.length = p := by simp [certOf]
  rw [hRl] at hR
  simp only [List.length_range] at hJ
  have h₁ : p * p ≤ L := (Nat.mul_le_mul hpn hpn).trans hnn
  have h₂ : p * n ≤ L := (Nat.mul_le_mul_right n hpn).trans hnn
  have h₃ : p * p * L ≤ L * L := Nat.mul_le_mul_right L h₁
  have hnn' := hsize n le_rfl
  change (delimit (bitEncode n) ++ (delimit (bitEncode (List.range n)) ++
    bitEncode (certOf A p hs vs).2.2)).length ≤ _
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
  nlinarith

/-- **ARRAY PARTITION belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem arrayPartition_mem_NP : arrayPartitionDec ∈ Cslib.Complexity.NP := by
  refine ⟨Polynomial.C 100 * (Polynomial.X + 1) ^ 2, verify checkRaw, polyVerify polyCheckRaw,
    fun x => ?_⟩
  cases hx : bitDecode (α := ArrayPartitionInstance) x with
  | none => simp [arrayPartitionDec, hx, verify]
  | some i =>
    obtain ⟨A, p, K⟩ := i
    simp only [arrayPartitionDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨hrow, hp⟩, hs, vs, hh, hv, hblock⟩
      refine ⟨bitEncode (certOf A p hs vs), ?_, ?_⟩
      · have h := length_certOf_le hx hrow hh hv hblock
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
          Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
        exact h
      · simp [verify, hx, checkRaw_eq hx (bitDecode_bitEncode _),
          check_complete hrow hp hh hv hblock]
    · rintro ⟨w, -, hv⟩
      simp only [verify, Bool.and_eq_true] at hv
      obtain ⟨⟨-, hwd⟩, hc⟩ := hv
      obtain ⟨C, hC⟩ := Option.isSome_iff_exists.1 hwd
      rw [checkRaw_eq hx hC] at hc
      exact check_sound hc

end MetaMathlibExt.Complexity.NPComplete.ArrayPartition
