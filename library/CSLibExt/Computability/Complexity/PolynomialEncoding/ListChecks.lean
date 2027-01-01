/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.FramedCNF.Normalize
public import CSLibExt.Computability.Complexity.Karp.SubsetSumVerify
public import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameDistinct
public import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Complexity.KeyTheorems.OWFImpliesPNeNP
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraphMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Checks on lists for polynomial-time verifiers

A verifier in a proof of membership in NP often reads a certificate as lists and checks:

* that every two consecutive entries of a list, the last one followed by a given entry, are related
  (`chainTo`). On raw bit strings, `chainToRaw` pairs the frames of a list with the same frames
  shifted by one, so the loop over pairs of frames
  `Cslib.Complexity.PolynomialEncoding.FrameLoop.all2` runs the check (`chainToRaw_eq`,
  `polyChainToRaw`);
* that a list is `0, 1, …, m - 1` (`isRange`, `isRange_eq_true_iff`), which lets a raw check range
  over indices that the certificate lists (`isRangeRaw`, `isRangeRaw_eq`, `polyIsRangeRaw`);
* that the numbers a mask selects add up to a target, with the SUBSET-SUM verifier
  `Cslib.Complexity.Karp.SSVerify.ssCheck` (`ssCheck_delimit_normalizeNat_append`, with
  `sum_pick_eq_sum_range` and `sum_pick_append` for the sum it checks), and that `a + 1 = b` on
  raw numbers (`polyNatSuccEq`, from the public
  `MetaMathlibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraph.polyNatAdd`).

It also holds lemmas on zips and lookups of lists and on the first frame of a decoded list.

`getD_map_of_lt` and `eq_nil_of_bitDecode_eq_nil` have the statements of private lemmas of
`MathlibExt.Combinatorics.Coding.CycleShannonBoundsBpz2026CycleNineteenConstruction` and
`CSLibExt.Complexity.NPComplete.FlowShopScheduling.Membership` respectively, and the two private
helpers `frames_of_decode` and `decode_frames` adapt a private lemma of
`CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop`.

Source: derived here.
-/

public section

namespace Cslib.Complexity.PolynomialEncoding.ListChecks

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.Karp.SSVerify (pick ssCheck)
open Cslib.Complexity.FramedCNF (normalizeNat)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

/-! ### Zips and lookups -/

/-- **A test on the zip of two lists of the same length.** Let $L = (\ell_0, \dots, \ell_{k-1})$ and
$M = (m_0, \dots, m_{k-1})$ be lists of the same length $k$ with entries in types $\alpha$ and
$\beta$, and let $f$ be a map from $\alpha \times \beta$ to the Booleans. Then $f$ takes the value
$\mathrm{true}$ on every pair of the zip $((\ell_0, m_0), \dots, (\ell_{k-1}, m_{k-1}))$ of $L$ and
$M$ exactly when $f(\ell_i, m_i) = \mathrm{true}$ for every $i < k$. The statement reads $\ell_i$
and $m_i$ with default values $a \in \alpha$ and $b \in \beta$ for positions past the end of the
lists, which the positions $i < k$ never reach.

Source: derived here. -/
theorem all_zip_eq_true_iff {α β : Type*} {f : α × β → Bool} {L : List α} {M : List β} (a : α)
    (b : β) (hl : L.length = M.length) :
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
/-- **An entry of a mapped list.** Let $L = (\ell_0, \dots, \ell_{n-1})$ be a list with entries in a
type $\alpha$, and let $g$ be a map from $\alpha$ to a type $\beta$. For every $k < n$, the entry at
position $k$, counted from $0$, of the list $(g(\ell_0), \dots, g(\ell_{n-1}))$ is $g(\ell_k)$. The
statement reads both entries with default values $a \in \alpha$ and $b \in \beta$ for positions past
the end of the lists, which the position $k$ never reaches.

Source: derived here. -/
theorem getD_map_of_lt {α β : Type*} {L : List α} {g : α → β} {k : ℕ} (hk : k < L.length)
    (a : α) (b : β) : (L.map g).getD k b = g (L.getD k a) := by
  rw [List.getD_eq_getElem _ _ (by simpa using hk), List.getD_eq_getElem _ _ hk]
  simp

/-! ### Distinct values on frames -/

-- From `CSLibExt.Complexity.NPComplete.DirectedHamiltonianPathMemNP` and `SnakeCubeMemNP`.
@[expose] def distinctBy {α : Type} [DecidableEq α] (f : List Bool → α) (xs : List Bool) : Bool :=
  distinctFrames xs &&
    allF (fun l a => allF (fun b c => !decide (f b = f c) || decide (b = c)) a l) xs xs

theorem distinctBy_iff {α : Type} [DecidableEq α] (f : List Bool → α)
    {xs : List Bool} {ps : List (List Bool)} (h : undelimitBlocks xs = some ps) :
    distinctBy f xs = true ↔ (ps.map f).Nodup := by
  rw [distinctBy, Bool.and_eq_true, distinctFrames_iff h]
  simp only [allF, h, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_eq, or_iff_not_imp_left, not_not]
  exact ⟨fun ⟨hd, hi⟩ => hd.map_on hi, fun hd => ⟨hd.of_map f, List.inj_on_of_nodup_map hd⟩⟩

open MetaMathlibExt.Complexity.KeyTheorems.OWFImpliesPNeNP (polyListEq) in
theorem polyDistinctBy {α : Type} [DecidableEq α] {f : List Bool → α}
    (hf : IsPolyTime fun s => decide (f (firstFrame s) = f (afterFrame s)))
    {xs : List Bool → List Bool} (hx : IsPolyTime xs) :
    IsPolyTime fun s => distinctBy f (xs s) := by
  have same := (StreamScan.polyPair polyFirstFrame polyAfterFrame).comp polyListEq
  have inner : IsPolyTime fun s => !decide (f (firstFrame s) = f (afterFrame s)) ||
      decide (firstFrame s = afterFrame s) := combine Bool.or (polyNotB hf) same
  exact combine Bool.and (polyDistinctFrames hx) (polyAllF (P := fun l a =>
    allF (fun b c => !decide (f b = f c) || decide (b = c)) a l)
    (polyAllF inner polyAfterFrame polyFirstFrame) hx hx)

/-! ### Consecutive entries -/

/-- **Consecutive entries of a list followed by one more entry.** Let $Q$ be a map from pairs of
elements of a type $\alpha$ to the Booleans, let $L = (\ell_0, \dots, \ell_{k-1})$ be a list with
entries in $\alpha$, and let $z \in \alpha$. Then $\mathrm{chainTo}_Q(L, z)$ is $\mathrm{true}$
exactly when $L$ and the list obtained from $L$ by removing its first entry, if any, and appending
$z$ have the same length and $Q$ takes the value $\mathrm{true}$ on every pair of their zip, that
is, exactly when $k \ge 1$ and $Q(\ell_0, \ell_1), \dots, Q(\ell_{k-2}, \ell_{k-1})$ and
$Q(\ell_{k-1}, z)$ are all $\mathrm{true}$; otherwise it is $\mathrm{false}$. In particular, it is
$\mathrm{false}$ for the empty list.

Source: derived here. -/
def chainTo {α : Type*} (Q : α → α → Bool) (L : List α) (z : α) : Bool :=
  decide (L.length = (L.tail ++ [z]).length) && (L.zip (L.tail ++ [z])).all fun q => Q q.1 q.2

-- Unfolds `chainTo`.
theorem chainTo_def {α : Type*} (Q : α → α → Bool) (L : List α) (z : α) :
    chainTo Q L z =
      (decide (L.length = (L.tail ++ [z]).length) &&
        (L.zip (L.tail ++ [z])).all fun q => Q q.1 q.2) := by
  rw [chainTo]

/-- **Consecutive entries of a list, position by position.** Let $Q$ be a map from pairs of elements
of a type $\alpha$ to the Booleans, let $L = (\ell_0, \dots, \ell_{k-1})$ be a list with entries in
$\alpha$, and let $z \in \alpha$. Let $\mathrm{chainTo}_Q(L, z)$ be $\mathrm{true}$ exactly when $L$
and the list obtained from $L$ by removing its first entry, if any, and appending $z$ have the same
length and $Q$ takes the value $\mathrm{true}$ on every pair of their zip. Then
$\mathrm{chainTo}_Q(L, z) = \mathrm{true}$ if and only if $L$ is not empty and
$Q(\ell_i, \ell_{i+1}) = \mathrm{true}$ for every $i < k$, where $\ell_k = z$. The statement reads
the entries of $(\ell_0, \dots, \ell_{k-1}, z)$ with a default value $d \in \alpha$ for positions
past its end, which the positions $i$ and $i + 1$ for $i < k$ never reach.

Source: derived here. -/
theorem chainTo_eq_true_iff {α : Type*} {Q : α → α → Bool} {L : List α} {z : α} (d : α) :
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

/-- **Checking that a list counts up from zero.** For a list $L = (\ell_0, \dots, \ell_{k-1})$ of
natural numbers and a natural number $m$, $\mathrm{isRange}(L, m)$ is $\mathrm{true}$ exactly when
$k \ge 1$, $\ell_0 = 0$, $\ell_i + 1 = \ell_{i+1}$ for $i + 1 < k$, and $\ell_{k-1} + 1 = m$;
otherwise it is $\mathrm{false}$. In particular, it is $\mathrm{false}$ for the empty list.

Source: derived here. -/
def isRange (L : List ℕ) (m : ℕ) : Bool :=
  decide (L.headD 0 = 0) && chainTo (fun a b => decide (a + 1 = b)) L m

-- Unfolds `isRange`.
theorem isRange_def (L : List ℕ) (m : ℕ) :
    isRange L m = (decide (L.headD 0 = 0) && chainTo (fun a b => decide (a + 1 = b)) L m) := by
  rw [isRange]

/-- **The lists that count up from zero.** For a list $L = (\ell_0, \dots, \ell_{k-1})$ of natural
numbers and a natural number $m$, let $\mathrm{isRange}(L, m)$ be $\mathrm{true}$ exactly when
$k \ge 1$, $\ell_0 = 0$, $\ell_i + 1 = \ell_{i+1}$ for $i + 1 < k$, and $\ell_{k-1} + 1 = m$, and
$\mathrm{false}$ otherwise. Then $\mathrm{isRange}(L, m) = \mathrm{true}$ if and only if $m > 0$ and
$L = (0, 1, \dots, m - 1)$.

Source: derived here. -/
theorem isRange_eq_true_iff {L : List ℕ} {m : ℕ} :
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

/-! ### Masked sums -/

/-- **A masked sum as a sum over positions.** For a list $L = (a_0, \dots, a_{k-1})$ of natural
numbers and a list $w = (w_0, w_1, \dots)$ of bits, let $\mathrm{pick}(L, w)$ be the list of those
$a_i$ with $w_i = \mathrm{true}$, in their original order, where positions beyond the end of $w$
count as $\mathrm{false}$. Then the sum of the entries of $\mathrm{pick}(L, w)$ is
$\sum_{i < k} [w_i]\, a_i$, where $[w_i]$ is $1$ when $w_i = \mathrm{true}$ and $0$ otherwise.

Source: derived here. -/
theorem sum_pick_eq_sum_range : ∀ (L : List ℕ) (m : List Bool),
    (pick L m).sum = ∑ i ∈ Finset.range L.length, if m.getD i false then L.getD i 0 else 0
  | [], _ => by simp [pick]
  | a :: L, m => by
    rw [Cslib.Complexity.Karp.SSVerify.sum_pick_cons, sum_pick_eq_sum_range L m.tail,
      List.length_cons, Finset.sum_range_succ']
    cases m <;> simp [add_comm]

/-- **A masked sum over two concatenated lists.** For a list $L = (a_0, \dots, a_{k-1})$ of natural
numbers and a list $w = (w_0, w_1, \dots)$ of bits, let $\sigma(L, w)$ be the sum of those $a_i$
with $w_i = \mathrm{true}$, where positions beyond the end of $w$ count as $\mathrm{false}$. For
lists $L_1$ and $L_2$ of natural numbers and lists $w_1$ and $w_2$ of bits such that $w_1$ has the
length of $L_1$, $\sigma(L_1 L_2, w_1 w_2) = \sigma(L_1, w_1) + \sigma(L_2, w_2)$, where $L_1 L_2$
and $w_1 w_2$ are the concatenated lists.

Source: derived here. -/
theorem sum_pick_append (l₁ l₂ : List ℕ) {w₁ : List Bool} (w₂ : List Bool)
    (h : w₁.length = l₁.length) :
    (pick (l₁ ++ l₂) (w₁ ++ w₂)).sum = (pick l₁ w₁).sum + (pick l₂ w₂).sum := by
  induction l₁ generalizing w₁ with
  | nil => simp [List.length_eq_zero_iff.mp h, pick]
  | cons a l₁ ih =>
    obtain ⟨c, w₁, rfl⟩ := List.exists_cons_of_length_eq_add_one h
    rw [List.cons_append, List.cons_append, Cslib.Complexity.Karp.SSVerify.sum_pick_cons,
      Cslib.Complexity.Karp.SSVerify.sum_pick_cons, List.tail_cons, List.tail_cons,
      List.headD_cons, List.headD_cons, ih (by simpa using h), Nat.add_assoc]

/-- **The SUBSET-SUM verifier on a raw target and an encoded list.** Write $uv$ for the
concatenation of bit strings $u$ and $v$, and
$\delta(p) = (\mathrm{true}, p_1, \dots, \mathrm{true}, p_n, \mathrm{false})$ for the
self-delimiting form of a bit string $p = (p_1, \dots, p_n)$. Write $\mathrm{val}(p)$ for the
natural number that the binary decoding of natural numbers assigns to a bit string $p$, canonical or
not: reading $\mathrm{true}$ as $1$ and $\mathrm{false}$ as $0$, the empty bit string has value $0$,
and $p = (p_0, \dots, p_m)$ has value $\sum_{i < m} p_i 2^i + 2^m$ if $p_m = 1$ and
$\sum_{i < m} p_i 2^i + 2^{m+1}$ if $p_m = 0$. Write $\mathrm{bin}(n)$ for the binary representation
of a natural number $n$, least significant bit first, empty for $n = 0$ and ending in
$\mathrm{true}$ otherwise; it is the canonical bitstring encoding of $n$. For a list
$L = (a_0, \dots, a_{k-1})$ of natural numbers and a list $w = (w_0, w_1, \dots)$ of bits, let
$\sigma(L, w)$ be the sum of those $a_i$ with $w_i = \mathrm{true}$, where positions beyond the end
of $w$ count as $\mathrm{false}$. The SUBSET-SUM verifier accepts a pair $(x, w)$ of bit strings
exactly when
$x = \delta(\mathrm{bin}(t)) \delta(\mathrm{bin}(a_1)) \cdots \delta(\mathrm{bin}(a_r))$ for some
natural numbers $t, a_1, \dots, a_r$ with $\sigma((a_1, \dots, a_r), w) = t$. For every bit string
$p$, list $L$ of natural numbers and list $w$ of bits, the verifier accepts the pair whose first
component is $\delta(\mathrm{bin}(\mathrm{val}(p)))$ followed by the canonical bitstring encoding of
$L$, and whose second component is $w$, exactly when $\sigma(L, w) = \mathrm{val}(p)$.

Source: derived here. -/
theorem ssCheck_delimit_normalizeNat_append (t : List Bool) (L : List ℕ) (w : List Bool) :
    ssCheck (delimit (normalizeNat t) ++ bitEncode L) w =
      decide ((pick L w).sum = decodeNat t) := by
  have hd : Cslib.Complexity.Karp.SSVerify.decodeSS (delimit (normalizeNat t) ++ bitEncode L) =
      some (L, decodeNat t) := by
    rw [Cslib.Complexity.Karp.SSVerify.decodeSS_eq_some,
      ← Cslib.Complexity.Karp.SSVerify.bitEncode_cons_eq_encodeSS,
      Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
    rfl
  unfold ssCheck
  rw [hd]
  exact beq_eq_decide _ _

-- From `CSLibExt.Complexity.NPComplete.ResourceConstrainedSchedulingMemNP`.
@[expose] def sumInstance (a b c : List Bool) : List Bool :=
  delimit (normalizeNat c) ++ (delimit (normalizeNat a) ++ delimit (normalizeNat b))

theorem ssCheck_sumInstance (a b c : List Bool) :
    ssCheck (sumInstance a b c) [true, true] =
      decide (decodeNat a + decodeNat b = decodeNat c) := by
  simpa [sumInstance, Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
    Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap, pick] using
    ssCheck_delimit_normalizeNat_append c [decodeNat a, decodeNat b] [true, true]

/-- **Checking a successor of binary naturals is polynomial-time.** Write $\mathrm{val}(p)$ for the
natural number that the binary decoding of natural numbers assigns to a bit string $p$, canonical or
not: reading $\mathrm{true}$ as $1$ and $\mathrm{false}$ as $0$, the empty bit string has value $0$,
and $p = (p_0, \dots, p_m)$ has value $\sum_{i < m} p_i 2^i + 2^m$ if $p_m = 1$ and
$\sum_{i < m} p_i 2^i + 2^{m+1}$ if $p_m = 0$. If $a$ and $b$ are polynomial-time computable maps
from bit strings to bit strings, then the test that sends a bit string $s$ to $\mathrm{true}$ when
$\mathrm{val}(a(s)) + 1 = \mathrm{val}(b(s))$ and to $\mathrm{false}$ otherwise is polynomial-time
computable. Polynomial-time computability refers to the canonical bitstring encodings of bit strings
and Booleans.

Source: derived here. -/
theorem polyNatSuccEq {a b : List Bool → List Bool} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun s => decide (decodeNat (a s) + 1 = decodeNat (b s)) := by
  have h := MetaMathlibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraph.polyNatAdd ha
    (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst [true]) hb
  have h₁ : decodeNat [true] = 1 := rfl
  simpa [h₁] using h

/-! ### Decoded lists -/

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

-- The converse of `frames_of_decode`.
private theorem decode_frames {α : Type} [BitstringEncoding α] {bs : List (List Bool)} {C : List α}
    (h : List.Forall₂ (fun b a => bitDecode (α := α) b = some a) bs C) :
    bitDecode (α := List α) (bs.map delimit).flatten = some C := by
  change (undelimitBlocks (bs.map delimit).flatten).bind (List.mapM bitDecode) = some C
  rw [undelimitBlocks_flatten_delimit, Option.bind_some]
  exact List.mapM_eq_some_iff_forall₂.mpr h

-- Same statement as the private `dec_eq_nil` of
-- `CSLibExt.Complexity.NPComplete.FlowShopScheduling.Membership`, with another proof.
/-- **Only the empty bit string decodes as the empty list.** Write $uv$ for the concatenation of bit
strings $u$ and $v$, and
$\delta(p) = (\mathrm{true}, p_1, \dots, \mathrm{true}, p_n, \mathrm{false})$ for the
self-delimiting form of a bit string $p = (p_1, \dots, p_n)$. Let $\alpha$ be a type with a
canonical bitstring encoding, and give lists over $\alpha$ their canonical encoding, which decodes a
bit string $x$ as the list $(a_1, \dots, a_k)$ exactly when $x = \delta(x_1) \cdots \delta(x_k)$ for
bit strings $x_1, \dots, x_k$ that decode as $a_1, \dots, a_k$. If a bit string $x$ decodes as the
empty list, then $x$ is empty.

Source: derived here. -/
theorem eq_nil_of_bitDecode_eq_nil {α : Type} [BitstringEncoding α] {xs : List Bool}
    (h : bitDecode (α := List α) xs = some []) : xs = [] := by
  obtain ⟨bs, rfl, hf⟩ := frames_of_decode h
  cases hf
  rfl

/-- **The first frame of a decoded nonempty list.** Write $uv$ for the concatenation of bit strings
$u$ and $v$, and $\delta(p) = (\mathrm{true}, p_1, \dots, \mathrm{true}, p_n, \mathrm{false})$ for
the self-delimiting form of a bit string $p = (p_1, \dots, p_n)$. A bit string
$\delta(x_1) \cdots \delta(x_k)$ consists of the $k$ frames $\delta(x_1), \dots, \delta(x_k)$, with
the payloads $x_1, \dots, x_k$. For a bit string $s$, $\mathrm{first}(s)$ is the payload of the
first self-delimiting frame of $s$: $\mathrm{first}(\delta(p) r) = p$ for all bit strings $p$ and
$r$, and when $s$ has no complete first frame, that is, when $s$ is
$(\mathrm{true}, q_1, \dots, \mathrm{true}, q_k)$ or
$(\mathrm{true}, q_1, \dots, \mathrm{true}, q_k, \mathrm{true})$ for some $k \ge 0$ and bits
$q_1, \dots, q_k$, $\mathrm{first}(s) = (q_1, \dots, q_k)$. Let $\alpha$ be a type with a canonical
bitstring encoding, and give lists over $\alpha$ their canonical encoding, which decodes a bit
string $x$ as the list $(a_1, \dots, a_k)$ exactly when $x = \delta(x_1) \cdots \delta(x_k)$ for bit
strings $x_1, \dots, x_k$ that decode as $a_1, \dots, a_k$. If a bit string $x$ decodes as a list
$(a_1, \dots, a_k)$ with $k \ge 1$, then $\mathrm{first}(x)$ decodes as $a_1$.

Source: derived here. -/
theorem bitDecode_firstFrame_of_bitDecode_eq_cons {α : Type} [BitstringEncoding α]
    {xs : List Bool} {a : α} {L : List α} (h : bitDecode (α := List α) xs = some (a :: L)) :
    bitDecode (firstFrame xs) = some a := by
  obtain ⟨bs, rfl, hf⟩ := frames_of_decode h
  cases hf with
  | cons hb _ => rwa [List.map_cons, List.flatten_cons, firstFrame_delimit]

/-- **The value of the first frame of a decoded list of numbers.** Write $uv$ for the concatenation
of bit strings $u$ and $v$, and
$\delta(p) = (\mathrm{true}, p_1, \dots, \mathrm{true}, p_n, \mathrm{false})$ for the
self-delimiting form of a bit string $p = (p_1, \dots, p_n)$. A bit string
$\delta(x_1) \cdots \delta(x_k)$ consists of the $k$ frames $\delta(x_1), \dots, \delta(x_k)$, with
the payloads $x_1, \dots, x_k$. Write $\mathrm{val}(p)$ for the natural number that the binary
decoding of natural numbers assigns to a bit string $p$, canonical or not: reading $\mathrm{true}$
as $1$ and $\mathrm{false}$ as $0$, the empty bit string has value $0$, and $p = (p_0, \dots, p_m)$
has value $\sum_{i < m} p_i 2^i + 2^m$ if $p_m = 1$ and $\sum_{i < m} p_i 2^i + 2^{m+1}$ if
$p_m = 0$. For a bit string $s$, $\mathrm{first}(s)$ is the payload of the first self-delimiting
frame of $s$: $\mathrm{first}(\delta(p) r) = p$ for all bit strings $p$ and $r$, and when $s$ has no
complete first frame, that is, when $s$ is $(\mathrm{true}, q_1, \dots, \mathrm{true}, q_k)$ or
$(\mathrm{true}, q_1, \dots, \mathrm{true}, q_k, \mathrm{true})$ for some $k \ge 0$ and bits
$q_1, \dots, q_k$, $\mathrm{first}(s) = (q_1, \dots, q_k)$. The canonical bitstring encoding of
natural numbers decodes every bit string $p$ as $\mathrm{val}(p)$, and that of lists of natural
numbers decodes a bit string $x$ as the list $(a_1, \dots, a_k)$ exactly when
$x = \delta(x_1) \cdots \delta(x_k)$ for bit strings $x_1, \dots, x_k$ with
$\mathrm{val}(x_i) = a_i$ for every $i$. If a bit string $x$ decodes as a list $(a_1, \dots, a_k)$
of natural numbers, then $\mathrm{val}(\mathrm{first}(x))$ is $a_1$ when $k \ge 1$ and $0$ when
$k = 0$.

Source: derived here. -/
theorem decodeNat_firstFrame {xs : List Bool} {L : List ℕ} (h : bitDecode xs = some L) :
    decodeNat (firstFrame xs) = L.headD 0 := by
  cases L with
  | nil => rw [eq_nil_of_bitDecode_eq_nil h]; rfl
  | cons a L => exact Option.some.inj (bitDecode_firstFrame_of_bitDecode_eq_cons h)

/-- **Consecutive frames of a bit string followed by one more frame.** Write $uv$ for the
concatenation of bit strings $u$ and $v$, and
$\delta(p) = (\mathrm{true}, p_1, \dots, \mathrm{true}, p_n, \mathrm{false})$ for the
self-delimiting form of a bit string $p = (p_1, \dots, p_n)$. A bit string
$\delta(x_1) \cdots \delta(x_k)$ consists of the $k$ frames $\delta(x_1), \dots, \delta(x_k)$, with
the payloads $x_1, \dots, x_k$. Let $P$ be a map from triples of bit strings to Booleans, and let
$c$, $x$ and $z$ be bit strings. Then $\mathrm{chainToRaw}_P(c, x, z)$ is $\mathrm{true}$ exactly
when $x = \delta(x_1) \cdots \delta(x_k)$ for some $k \ge 1$ and bit strings $x_1, \dots, x_k$ with
$P(c, x_i, x_{i+1}) = \mathrm{true}$ for $1 \le i \le k$, where $x_{k+1} = z$; otherwise it is
$\mathrm{false}$. In particular, it is $\mathrm{false}$ when $x$ is empty or is not a concatenation
of self-delimiting forms.

Source: derived here. -/
def chainToRaw (P : List Bool → List Bool → List Bool → Bool) (c xs z : List Bool) : Bool :=
  all2 P c xs (afterFrame xs ++ delimit z)

-- Unfolds `chainToRaw`.
theorem chainToRaw_def (P : List Bool → List Bool → List Bool → Bool) (c xs z : List Bool) :
    chainToRaw P c xs z = all2 P c xs (afterFrame xs ++ delimit z) := by
  rw [chainToRaw]

/-- **Consecutive frames of a decoded list.** Write $uv$ for the concatenation of bit strings $u$
and $v$, and $\delta(p) = (\mathrm{true}, p_1, \dots, \mathrm{true}, p_n, \mathrm{false})$ for the
self-delimiting form of a bit string $p = (p_1, \dots, p_n)$. A bit string
$\delta(x_1) \cdots \delta(x_k)$ consists of the $k$ frames $\delta(x_1), \dots, \delta(x_k)$, with
the payloads $x_1, \dots, x_k$. Let $\alpha$ be a type with a canonical bitstring encoding, and give
lists over $\alpha$ their canonical encoding, which decodes a bit string $x$ as the list
$(a_1, \dots, a_k)$ exactly when $x = \delta(x_1) \cdots \delta(x_k)$ for bit strings
$x_1, \dots, x_k$ that decode as $a_1, \dots, a_k$. Let $Q$ be a map from pairs of elements of
$\alpha$ to the Booleans, let $P$ be a map from triples of bit strings to Booleans, and let $c$ be a
bit string such that $P(c, b, b') = Q(a, a')$ whenever bit strings $b$ and $b'$ decode as $a$ and
$a'$. For bit strings $x$ and $z$, let $\mathrm{chainToRaw}_P(c, x, z)$ be $\mathrm{true}$ exactly
when $x = \delta(x_1) \cdots \delta(x_k)$ for some $k \ge 1$ and bit strings $x_1, \dots, x_k$ with
$P(c, x_i, x_{i+1}) = \mathrm{true}$ for $1 \le i \le k$, where $x_{k+1} = z$, and $\mathrm{false}$
otherwise; for a list $L = (\ell_0, \dots, \ell_{k-1})$ over $\alpha$ and $z' \in \alpha$, let
$\mathrm{chainTo}_Q(L, z')$ be $\mathrm{true}$ exactly when $L$ is not empty and
$Q(\ell_i, \ell_{i+1}) = \mathrm{true}$ for every $i < k$, where $\ell_k = z'$. If $x$ decodes as a
list $L$ over $\alpha$ and $z$ decodes as $z' \in \alpha$, then
$\mathrm{chainToRaw}_P(c, x, z) = \mathrm{chainTo}_Q(L, z')$.

Source: derived here. -/
theorem chainToRaw_eq {α : Type} [BitstringEncoding α]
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

/-- **The check on consecutive frames is polynomial-time.** Write $uv$ for the concatenation of bit
strings $u$ and $v$, and
$\delta(p) = (\mathrm{true}, p_1, \dots, \mathrm{true}, p_n, \mathrm{false})$ for the
self-delimiting form of a bit string $p = (p_1, \dots, p_n)$. A bit string
$\delta(x_1) \cdots \delta(x_k)$ consists of the $k$ frames $\delta(x_1), \dots, \delta(x_k)$, with
the payloads $x_1, \dots, x_k$. For a bit string $s$, let $\mathrm{first}(s)$ be the payload of the
first self-delimiting frame of $s$ and $\mathrm{after}(s)$ the bit string after that frame:
$\mathrm{first}(\delta(p) r) = p$ and $\mathrm{after}(\delta(p) r) = r$ for all bit strings $p$ and
$r$, and when $s$ has no complete first frame, that is, when $s$ is
$(\mathrm{true}, q_1, \dots, \mathrm{true}, q_k)$ or
$(\mathrm{true}, q_1, \dots, \mathrm{true}, q_k, \mathrm{true})$ for some $k \ge 0$ and bits
$q_1, \dots, q_k$, $\mathrm{first}(s) = (q_1, \dots, q_k)$ and $\mathrm{after}(s)$ is empty. Let $P$
be a map from triples of bit strings to Booleans, and for bit strings $c$, $x$ and $z$, let
$\mathrm{chainToRaw}_P(c, x, z)$ be $\mathrm{true}$ exactly when
$x = \delta(x_1) \cdots \delta(x_k)$ for some $k \ge 1$ and bit strings $x_1, \dots, x_k$ with
$P(c, x_i, x_{i+1}) = \mathrm{true}$ for $1 \le i \le k$, where $x_{k+1} = z$, and $\mathrm{false}$
otherwise. Suppose that the map that sends a bit string $s$ to
$P(\mathrm{first}(s), \mathrm{first}(s'), \mathrm{after}(s'))$, where $s' = \mathrm{after}(s)$, is
polynomial-time computable on all bit strings; on $s = \delta(c) \delta(x) y$ it takes the value
$P(c, x, y)$. If $C$, $X$ and $Z$ are polynomial-time computable maps from bit strings to bit
strings, then the map $s \mapsto \mathrm{chainToRaw}_P(C(s), X(s), Z(s))$ is polynomial-time
computable. Polynomial-time computability refers to the canonical bitstring encodings of bit strings
and Booleans.

Source: derived here. -/
theorem polyChainToRaw {P : List Bool → List Bool → List Bool → Bool}
    (hP : IsPolyTime fun s =>
      P (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)))
    {C X Z : List Bool → List Bool} (hC : IsPolyTime C) (hX : IsPolyTime X) (hZ : IsPolyTime Z) :
    IsPolyTime fun s => chainToRaw P (C s) (X s) (Z s) :=
  polyAll2 hP hC hX (Cslib.Complexity.PolynomialEncoding.StreamScan.polyAppend
    (hX.comp polyAfterFrame) (hZ.comp Cslib.Complexity.PolynomialEncoding.StreamScan.polyDelimit))

/-- **Checking that the frames of a bit string count up from zero.** Write $uv$ for the
concatenation of bit strings $u$ and $v$, and
$\delta(p) = (\mathrm{true}, p_1, \dots, \mathrm{true}, p_n, \mathrm{false})$ for the
self-delimiting form of a bit string $p = (p_1, \dots, p_n)$. A bit string
$\delta(x_1) \cdots \delta(x_k)$ consists of the $k$ frames $\delta(x_1), \dots, \delta(x_k)$, with
the payloads $x_1, \dots, x_k$. Write $\mathrm{val}(p)$ for the natural number that the binary
decoding of natural numbers assigns to a bit string $p$, canonical or not: reading $\mathrm{true}$
as $1$ and $\mathrm{false}$ as $0$, the empty bit string has value $0$, and $p = (p_0, \dots, p_m)$
has value $\sum_{i < m} p_i 2^i + 2^m$ if $p_m = 1$ and $\sum_{i < m} p_i 2^i + 2^{m+1}$ if
$p_m = 0$. For bit strings $x$ and $m$, $\mathrm{isRangeRaw}(x, m)$ is $\mathrm{true}$ exactly when
$x = \delta(x_1) \cdots \delta(x_k)$ for some $k \ge 1$ and bit strings $x_1, \dots, x_k$ with
$\mathrm{val}(x_1) = 0$ and $\mathrm{val}(x_i) + 1 = \mathrm{val}(x_{i+1})$ for $1 \le i \le k$,
where $x_{k+1} = m$; otherwise it is $\mathrm{false}$.

Source: derived here. -/
def isRangeRaw (L m : List Bool) : Bool :=
  decide (decodeNat (firstFrame L) = 0) &&
    chainToRaw (fun _ a b => decide (decodeNat a + 1 = decodeNat b)) [] L m

-- Unfolds `isRangeRaw`.
theorem isRangeRaw_def (L m : List Bool) :
    isRangeRaw L m = (decide (decodeNat (firstFrame L) = 0) &&
      chainToRaw (fun _ a b => decide (decodeNat a + 1 = decodeNat b)) [] L m) := by
  rw [isRangeRaw]

/-- **The raw count-up check on decoded numbers.** Write $uv$ for the concatenation of bit strings
$u$ and $v$, and $\delta(p) = (\mathrm{true}, p_1, \dots, \mathrm{true}, p_n, \mathrm{false})$ for
the self-delimiting form of a bit string $p = (p_1, \dots, p_n)$. A bit string
$\delta(x_1) \cdots \delta(x_k)$ consists of the $k$ frames $\delta(x_1), \dots, \delta(x_k)$, with
the payloads $x_1, \dots, x_k$. Write $\mathrm{val}(p)$ for the natural number that the binary
decoding of natural numbers assigns to a bit string $p$, canonical or not: reading $\mathrm{true}$
as $1$ and $\mathrm{false}$ as $0$, the empty bit string has value $0$, and $p = (p_0, \dots, p_m)$
has value $\sum_{i < m} p_i 2^i + 2^m$ if $p_m = 1$ and $\sum_{i < m} p_i 2^i + 2^{m+1}$ if
$p_m = 0$. The canonical bitstring encoding of natural numbers decodes every bit string $p$ as
$\mathrm{val}(p)$, and that of lists of natural numbers decodes a bit string $x$ as the list
$(a_1, \dots, a_k)$ exactly when $x = \delta(x_1) \cdots \delta(x_k)$ for bit strings
$x_1, \dots, x_k$ with $\mathrm{val}(x_i) = a_i$ for every $i$. For bit strings $x$ and $m$, let
$\mathrm{isRangeRaw}(x, m)$ be $\mathrm{true}$ exactly when $x = \delta(x_1) \cdots \delta(x_k)$ for
some $k \ge 1$ and bit strings $x_1, \dots, x_k$ with $\mathrm{val}(x_1) = 0$ and
$\mathrm{val}(x_i) + 1 = \mathrm{val}(x_{i+1})$ for $1 \le i \le k$, where $x_{k+1} = m$, and
$\mathrm{false}$ otherwise; for a list $L = (\ell_0, \dots, \ell_{k-1})$ of natural numbers and a
natural number $m'$, let $\mathrm{isRange}(L, m')$ be $\mathrm{true}$ exactly when $k \ge 1$,
$\ell_0 = 0$, $\ell_i + 1 = \ell_{i+1}$ for $i + 1 < k$, and $\ell_{k-1} + 1 = m'$, and
$\mathrm{false}$ otherwise. If $x$ decodes as a list $L$ of natural numbers and $m$ decodes as the
natural number $m'$, then $\mathrm{isRangeRaw}(x, m) = \mathrm{isRange}(L, m')$.

Source: derived here. -/
theorem isRangeRaw_eq {L m : List Bool} {Ll : List ℕ} {mv : ℕ} (hL : bitDecode L = some Ll)
    (hm : bitDecode (α := ℕ) m = some mv) : isRangeRaw L m = isRange Ll mv := by
  rw [isRangeRaw, isRange, decodeNat_firstFrame hL,
    chainToRaw_eq (Q := fun a b => decide (a + 1 = b)) hL hm fun b b' a a' hb hb' => by
      rw [Option.some.inj hb, Option.some.inj hb']]

/-- **The raw count-up check is polynomial-time.** Write $uv$ for the concatenation of bit strings
$u$ and $v$, and $\delta(p) = (\mathrm{true}, p_1, \dots, \mathrm{true}, p_n, \mathrm{false})$ for
the self-delimiting form of a bit string $p = (p_1, \dots, p_n)$. A bit string
$\delta(x_1) \cdots \delta(x_k)$ consists of the $k$ frames $\delta(x_1), \dots, \delta(x_k)$, with
the payloads $x_1, \dots, x_k$. Write $\mathrm{val}(p)$ for the natural number that the binary
decoding of natural numbers assigns to a bit string $p$, canonical or not: reading $\mathrm{true}$
as $1$ and $\mathrm{false}$ as $0$, the empty bit string has value $0$, and $p = (p_0, \dots, p_m)$
has value $\sum_{i < m} p_i 2^i + 2^m$ if $p_m = 1$ and $\sum_{i < m} p_i 2^i + 2^{m+1}$ if
$p_m = 0$. For bit strings $x$ and $m$, let $\mathrm{isRangeRaw}(x, m)$ be $\mathrm{true}$ exactly
when $x = \delta(x_1) \cdots \delta(x_k)$ for some $k \ge 1$ and bit strings $x_1, \dots, x_k$ with
$\mathrm{val}(x_1) = 0$ and $\mathrm{val}(x_i) + 1 = \mathrm{val}(x_{i+1})$ for $1 \le i \le k$,
where $x_{k+1} = m$, and $\mathrm{false}$ otherwise. If $X$ and $M$ are polynomial-time computable
maps from bit strings to bit strings, then the map $s \mapsto \mathrm{isRangeRaw}(X(s), M(s))$ is
polynomial-time computable. Polynomial-time computability refers to the canonical bitstring
encodings of bit strings and Booleans.

Source: derived here. -/
theorem polyIsRangeRaw {L m : List Bool → List Bool} (hL : IsPolyTime L) (hm : IsPolyTime m) :
    IsPolyTime fun s => isRangeRaw (L s) (m s) :=
  combine Bool.and
    (polyNatEq (hL.comp polyFirstFrame)
      (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst []))
    (polyChainToRaw (polyNatSuccEq (polyAfterFrame.comp polyFirstFrame)
      (polyAfterFrame.comp polyAfterFrame))
      (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst []) hL hm)

end Cslib.Complexity.PolynomialEncoding.ListChecks
