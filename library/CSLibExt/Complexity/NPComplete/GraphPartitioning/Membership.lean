/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.GraphPartitioningDefs
public import CSLibExt.Computability.Complexity.Defs

import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.BinaryCspVerify
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import MathlibExt.Computability.BinaryNatEncoding
import MathlibExt.Computability.TuringMachine.Iteration
import Mathlib.Tactic.Linarith

/-!
# GRAPH PARTITIONING belongs to NP

This module proves `graphPartitioning_mem_NP`: the decision problem `graphPartitioningDec` belongs
to `Cslib.Complexity.NP`.

An instance `(n, ws, es, K, J)` lists `n` vertex weights in `ws` and weighted edges `(u, v, l)` in
`es`, with all numbers encoded in binary. Because well-formedness requires `ws.length = n`, the
vertex count satisfies `n ≤ |x|` on any raw encoding `x`, while the weights, edge lengths and
bounds `K` and `J` may be exponentially large in `|x|`.

A certificate `(cs, sls, cutSl)` consists of:
* a block label list `cs : List ℕ` of length `n` with every entry below `n` (any feasible labelling
  is compressed by rank on `{0, ..., n - 1}` into `{0, ..., n - 1}`);
* a list `sls : List ℕ` of length `n` giving the slack `K - ∑_{v : c v = b} w(v)` for each block
  `b < n` (listed from `n - 1` down to `0`);
* a single slack `cutSl : ℕ` giving `J - ∑_{e cut} l(e)`.

Each label is below `n`, each block slack is at most `K`, and `cutSl ≤ J`, so the certificate has
at most `10 (|x| + 1)²` bits on any encoding `x`.

The verifier checks decodability, instance well-formedness (vertex count, positive weights, edge
lengths and bounds, endpoint bounds, no self-loops, and no repeated or reversed edges), and the
block and cut inequalities directly on raw bit strings using the frame loops and binary comparisons
of `CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop`, the framed finite-state scans
of `CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap` and `StreamScan`, and the
SUBSET-SUM verifier `Cslib.Complexity.Karp.SSVerify.ssCheck` from
`CSLibExt.Computability.Complexity.Karp.SubsetSumComplete`.

Helpers copied or closely adapted from other modules of this repository:
* `normList`, `polyNormList`, `normList_frames`, `bitEncode_natList`, `encodeSS_eq`,
  `pick_append` and the slack-augmented `ssCheck` pattern follow
  `CSLibExt.Complexity.NPComplete.EnvyFreeAllocation.Membership`;
* the rank compression of labels in `check_complete` follows
  `CSLibExt.Complexity.NPComplete.GraphColoring.Membership`;
* `blocks_of_decode`, `frames_cons_isEmpty`, `polyBit`, `encodeNat_isEmpty`, and the `decStep` scan
  for `CspVerify.decBits` (`scan_decStep`, `polyDecBits`, `length_decBits_le`) are copied from
  private declarations of `CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop`;
* the `FrameLoop`-based raw/decoded verifier structure, `decodeNat_eq_of_decode`,
  `size_decodeNat_le` and the `polyFromRaw` wrapper follow
  `CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.GraphPartitioning

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.FrameMap
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.FramedCNF (normalizeNat normalizeNat_eq_encode_decode length_normalizeNat_le)
open Cslib.Complexity.Karp (encodeSS isPolyTime_ssCheck)
open Cslib.Complexity.Karp.SSVerify (ssCheck ssCheck_encode pick)
open Cslib.Complexity.Karp.CspVerify (decBits decBits_encodeNat)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

/-! ### The check on decoded instances -/

/-- A certificate `(cs, sls, cutSl)`: vertex block labels `cs` (length `n`, entries `< n`), block
weight slacks `sls` (length `n`, for blocks `n - 1` down to `0`), and cut length slack `cutSl`. -/
private abbrev Certificate := List ℕ × List ℕ × ℕ

/-- Two edge triples have neither the same ordered endpoint pair nor reversed endpoint pairs. -/
private def edgeDistinct (e₁ e₂ : ℕ × ℕ × ℕ) : Bool :=
  !(decide (e₁.1 = e₂.1) && decide (e₁.2.1 = e₂.2.1)) &&
    !(decide (e₁.1 = e₂.2.1) && decide (e₁.2.1 = e₂.1))

/-- One edge triple has distinct endpoints below `n` and positive length. -/
private def edgeBounds (n : ℕ) (e : ℕ × ℕ × ℕ) : Bool :=
  decide (e.1 < n) && decide (e.2.1 < n) && !decide (e.1 = e.2.1) && decide (0 < e.2.2)

/-- Check a relation on every strictly ordered pair `(a_i, a_j)` with `i < j`. -/
private def allPairsList {α : Type} (P : α → α → Bool) : List α → Bool
  | [] => true
  | a :: as => as.all (P a) && allPairsList P as

private theorem allPairsList_eq_true {α : Type} (P : α → α → Bool) (as : List α) :
    allPairsList P as = true ↔ as.Pairwise (fun a b => P a b = true) := by
  induction as with
  | nil => simp [allPairsList]
  | cons a as ih => simp [allPairsList, ih, List.all_eq_true]

/-- Check every block weight sum plus its slack equals `K`, for blocks `sls.length - 1` down to
`0`. -/
private def blocksCheck (K : ℕ) (ws cs : List ℕ) : List ℕ → Bool
  | [] => true
  | sl :: sls =>
    decide ((pick ws (cs.map fun a => decide (a = sls.length))).sum + sl = K) &&
      blocksCheck K ws cs sls

private theorem blocksCheck_sound {K : ℕ} {ws cs : List ℕ} :
    ∀ {sls : List ℕ}, blocksCheck K ws cs sls = true →
      ∀ b < sls.length, (pick ws (cs.map fun a => decide (a = b))).sum ≤ K
  | [], _, b, hb => absurd hb (Nat.not_lt_zero b)
  | sl :: sls, h, b, hb => by
    simp only [blocksCheck, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [List.length_cons] at hb
    rcases Nat.lt_succ_iff_lt_or_eq.mp hb with hlt | rfl
    · exact blocksCheck_sound h.2 b hlt
    · omega

/-- The check of a certificate against a decoded instance. -/
private def check (i : GraphPartitioningInstance) (cert : Certificate) : Bool :=
  let (n, ws, es, K, J) := i
  let (cs, sls, cutSl) := cert
  decide (ws.length = n) &&
    ws.all (fun w => decide (0 < w)) &&
    allPairsList edgeDistinct es &&
    es.all (edgeBounds n) &&
    decide (0 < K) && decide (0 < J) &&
    decide (cs.length = n) &&
    cs.all (fun c => decide (c < n)) &&
    decide (sls.length = n) &&
    blocksCheck K ws cs sls &&
    decide ((pick (es.map fun e => e.2.2)
      (es.map fun e => !decide (cs.getD e.1 0 = cs.getD e.2.1 0))).sum + cutSl = J)

private theorem sum_filter_range_eq_pick :
    ∀ (ws cs : List ℕ), ws.length = cs.length → ∀ b : ℕ,
      ∑ v ∈ (Finset.range ws.length).filter (fun v => cs.getD v 0 = b), ws.getD v 0 =
        (pick ws (cs.map fun a => decide (a = b))).sum
  | [], [], _, _ => by simp [pick]
  | w :: ws, a :: cs, h, b => by
    have hlen : ws.length = cs.length := by simpa using h
    rw [List.length_cons, Finset.sum_filter, Finset.sum_range_succ']
    simp only [List.getD_cons_zero, List.getD_cons_succ, ← Finset.sum_filter,
      sum_filter_range_eq_pick ws cs hlen b, List.map_cons, pick, List.headD_cons, List.tail_cons]
    by_cases hab : a = b <;> simp [hab, Nat.add_comm]
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h

private theorem sum_filter_edges_eq_pick (c : ℕ → ℕ) :
    ∀ es : List (ℕ × ℕ × ℕ),
      ((es.filter fun e => decide (c e.1 ≠ c e.2.1)).map fun e => e.2.2).sum =
        (pick (es.map fun e => e.2.2)
          (es.map fun e => !decide (c e.1 = c e.2.1))).sum
  | [] => rfl
  | e :: es => by
    simp only [List.filter_cons, List.map_cons, pick, List.headD_cons, List.tail_cons]
    by_cases h : c e.1 = c e.2.1 <;>
      simp only [h, ne_eq, not_true_eq_false, decide_false, not_false_eq_true, decide_true,
        Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, List.map_cons,
        List.sum_cons, sum_filter_edges_eq_pick c es]

private theorem edgeDistinct_iff (e₁ e₂ : ℕ × ℕ × ℕ) :
    edgeDistinct e₁ e₂ = true ↔
      ¬(e₁.1 = e₂.1 ∧ e₁.2.1 = e₂.2.1) ∧ ¬(e₁.1 = e₂.2.1 ∧ e₁.2.1 = e₂.1) := by
  simp only [edgeDistinct, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
    decide_eq_false_iff_not, not_and]
  tauto

private theorem edgeDistinct_symm : Std.Symm (fun e₁ e₂ => edgeDistinct e₁ e₂ = true) :=
  ⟨fun e₁ e₂ h => by
    rw [edgeDistinct_iff] at h ⊢
    tauto⟩

/-- **Soundness.** A passing certificate witnesses well-formedness and feasibility. -/
private theorem check_sound {i : GraphPartitioningInstance} {cert : Certificate}
    (h : check i cert = true) : WellFormed i ∧ GraphPartitioningFeasible i := by
  obtain ⟨n, ws, es, K, J⟩ := i
  obtain ⟨cs, sls, cutSl⟩ := cert
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    allPairsList_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hwsLen, hwsPos⟩, hesPair⟩, hesBnd⟩, hK⟩, hJ⟩, hcsLen⟩, hcsLt⟩, hslsLen⟩,
    hblks⟩, hcut⟩ := h
  have : Std.Symm (fun e₁ e₂ => edgeDistinct e₁ e₂ = true) := edgeDistinct_symm
  have hwf : WellFormed (n, ws, es, K, J) := by
    refine ⟨hwsLen, hwsPos, ?_, ?_, hK, hJ⟩
    · rw [List.Nodup, List.pairwise_map]
      exact hesPair.imp fun hdist heq =>
        ((edgeDistinct_iff _ _).mp hdist).1 (Prod.mk.inj heq)
    · intro e he
      have hb := hesBnd e he
      simp only [edgeBounds, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
        decide_eq_false_iff_not] at hb
      refine ⟨hb.1.1.1, hb.1.1.2, hb.1.2, hb.2, fun hrev => ?_⟩
      obtain ⟨e', he', heq⟩ := List.mem_map.mp hrev
      obtain ⟨h1, h2⟩ := Prod.mk.inj heq
      by_cases hsame : e = e'
      · subst hsame
        exact hb.1.2 h1
      · exact ((edgeDistinct_iff e e').mp (hesPair.forall he he' hsame)).2 ⟨h2.symm, h1.symm⟩
  refine ⟨hwf, fun v => cs.getD v 0, fun b => ?_, ?_⟩
  · dsimp only
    by_cases hb : b < n
    · rw [← hwsLen, sum_filter_range_eq_pick ws cs (hwsLen.trans hcsLen.symm) b]
      exact blocksCheck_sound hblks b (hslsLen.symm ▸ hb)
    · have hemp : (Finset.range n).filter (fun v => cs.getD v 0 = b) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro v hv
        rw [Finset.mem_range] at hv
        have hv' : v < cs.length := hcsLen.symm ▸ hv
        have hlt := hcsLt cs[v] (List.getElem_mem hv')
        rw [List.getD_eq_getElem _ _ hv']
        omega
      rw [hemp, Finset.sum_empty]
      exact Nat.zero_le K
  · dsimp only
    rw [sum_filter_edges_eq_pick (fun v => cs.getD v 0) es]
    omega

/-- The slack list for blocks `k - 1` down to `0`. -/
private def slacksOf (K : ℕ) (ws cs : List ℕ) : ℕ → List ℕ
  | 0 => []
  | k + 1 => (K - (pick ws (cs.map fun a => decide (a = k))).sum) :: slacksOf K ws cs k

private theorem length_slacksOf (K : ℕ) (ws cs : List ℕ) (k : ℕ) :
    (slacksOf K ws cs k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [slacksOf, ih]

private theorem mem_slacksOf_le (K : ℕ) (ws cs : List ℕ) :
    ∀ (k : ℕ) {s : ℕ}, s ∈ slacksOf K ws cs k → s ≤ K
  | 0, _, hs => by simp [slacksOf] at hs
  | k + 1, s, hs => by
    simp only [slacksOf, List.mem_cons] at hs
    rcases hs with rfl | hs
    · exact Nat.sub_le _ _
    · exact mem_slacksOf_le K ws cs k hs

private theorem blocksCheck_slacksOf (K : ℕ) (ws cs : List ℕ) :
    ∀ (k : ℕ), (∀ b < k, (pick ws (cs.map fun a => decide (a = b))).sum ≤ K) →
      blocksCheck K ws cs (slacksOf K ws cs k) = true
  | 0, _ => rfl
  | k + 1, h => by
    simp only [slacksOf, blocksCheck, length_slacksOf, Bool.and_eq_true, decide_eq_true_eq]
    have hk := h k (Nat.lt_succ_self k)
    exact ⟨by omega, blocksCheck_slacksOf K ws cs k fun b hb => h b (Nat.lt_succ_of_lt hb)⟩

/-- **Completeness.** Every well-formed feasible instance has a passing certificate whose labels
are below `n`, block slacks are at most `K`, and cut slack is at most `J`. -/
private theorem check_complete {i : GraphPartitioningInstance} (hw : WellFormed i)
    (hf : GraphPartitioningFeasible i) :
    ∃ cert : Certificate, check i cert = true ∧
      cert.1.length = i.1 ∧ (∀ a ∈ cert.1, a < i.1) ∧
      cert.2.1.length = i.1 ∧ (∀ s ∈ cert.2.1, s ≤ i.2.2.2.1) ∧
      cert.2.2 ≤ i.2.2.2.2 := by
  obtain ⟨n, ws, es, K, J⟩ := i
  obtain ⟨hwsLen, hwsPos, hesNodup, hesBnd, hK, hJ⟩ := hw
  obtain ⟨c₀, hblk₀, hcut₀⟩ := hf
  dsimp only at hwsLen hwsPos hesNodup hesBnd hK hJ hblk₀ hcut₀
  -- Compress the block labels used on `{0, ..., n - 1}` by rank into `{0, ..., n - 1}`.
  let S : Finset ℕ := (Finset.range n).image c₀
  let rank : ℕ → ℕ := fun b => (S.filter (· < b)).card
  have hSn : S.card ≤ n := (Finset.card_image_le).trans (by simp)
  have hrankLt : ∀ b ∈ S, rank b < n := fun b hb =>
    lt_of_lt_of_le (Finset.card_lt_card (Finset.filter_ssubset.2 ⟨b, hb, lt_irrefl b⟩)) hSn
  have hmono : ∀ a ∈ S, ∀ b ∈ S, a < b → rank a < rank b := fun a ha b hb hab => by
    refine Finset.card_lt_card ⟨fun y hy => ?_, fun hsub => ?_⟩
    · simp only [Finset.mem_filter] at hy ⊢
      exact ⟨hy.1, hy.2.trans hab⟩
    · have := hsub (Finset.mem_filter.2 ⟨ha, hab⟩)
      simp at this
  have hinj : ∀ a ∈ S, ∀ b ∈ S, rank a = rank b → a = b := fun a ha b hb h => by
    rcases lt_trichotomy a b with hab | rfl | hab
    · exact absurd h (Nat.ne_of_lt (hmono a ha b hb hab))
    · rfl
    · exact absurd h (Nat.ne_of_gt (hmono b hb a ha hab))
  let cs : List ℕ := (List.range n).map fun v => rank (c₀ v)
  have hcsLen : cs.length = n := by simp [cs]
  have hcsGet : ∀ v < n, cs.getD v 0 = rank (c₀ v) := by
    intro v hv
    rw [List.getD_eq_getElem _ _ (by simp [cs, hv])]
    simp [cs]
  have hcsLt : ∀ a ∈ cs, a < n := by
    intro a ha
    simp only [cs, List.mem_map, List.mem_range] at ha
    obtain ⟨v, hv, rfl⟩ := ha
    exact hrankLt _ (Finset.mem_image.mpr ⟨v, Finset.mem_range.mpr hv, rfl⟩)
  have hblk : ∀ b < n, (pick ws (cs.map fun a => decide (a = b))).sum ≤ K := by
    intro b _
    rw [← sum_filter_range_eq_pick ws cs (hwsLen.trans hcsLen.symm) b, hwsLen]
    by_cases hex : ∃ v ∈ Finset.range n, cs.getD v 0 = b
    · obtain ⟨v₀, hv₀, hv₀b⟩ := hex
      have hv₀' : v₀ < n := Finset.mem_range.mp hv₀
      have heq : (Finset.range n).filter (fun v => cs.getD v 0 = b) =
          (Finset.range n).filter (fun v => c₀ v = c₀ v₀) := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_range]
        constructor
        · rintro ⟨hv, hvb⟩
          refine ⟨hv, hinj (c₀ v) (Finset.mem_image.mpr ⟨v, Finset.mem_range.mpr hv, rfl⟩)
            (c₀ v₀) (Finset.mem_image.mpr ⟨v₀, hv₀, rfl⟩) ?_⟩
          rw [← hcsGet v hv, ← hcsGet v₀ hv₀', hvb, hv₀b]
        · rintro ⟨hv, hvv₀⟩
          exact ⟨hv, by rw [hcsGet v hv, hvv₀, ← hcsGet v₀ hv₀', hv₀b]⟩
      rw [heq]
      exact hblk₀ (c₀ v₀)
    · have hemp : (Finset.range n).filter (fun v => cs.getD v 0 = b) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro v hv hvb
        exact hex ⟨v, hv, hvb⟩
      rw [hemp, Finset.sum_empty]
      exact Nat.zero_le K
  have hcutEq : (pick (es.map fun e => e.2.2)
      (es.map fun e => !decide (cs.getD e.1 0 = cs.getD e.2.1 0))).sum =
      ((es.filter fun e => decide (c₀ e.1 ≠ c₀ e.2.1)).map fun e => e.2.2).sum := by
    rw [← sum_filter_edges_eq_pick (fun v => cs.getD v 0) es]
    congr 2
    apply List.filter_congr
    intro e he
    obtain ⟨hu, hv, -⟩ := hesBnd e he
    rw [hcsGet e.1 hu, hcsGet e.2.1 hv]
    simp only [decide_eq_decide, ne_eq]
    exact not_congr ⟨hinj _ (Finset.mem_image.mpr ⟨e.1, Finset.mem_range.mpr hu, rfl⟩)
      _ (Finset.mem_image.mpr ⟨e.2.1, Finset.mem_range.mpr hv, rfl⟩), congrArg rank⟩
  let sls := slacksOf K ws cs n
  let cutSum := (pick (es.map fun e => e.2.2)
    (es.map fun e => !decide (cs.getD e.1 0 = cs.getD e.2.1 0))).sum
  refine ⟨(cs, sls, J - cutSum), ?_, hcsLen, hcsLt, length_slacksOf K ws cs n,
    fun s hs => mem_slacksOf_le K ws cs n hs, Nat.sub_le _ _⟩
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, allPairsList_eq_true]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hwsLen, hwsPos⟩, ?_⟩, ?_⟩, hK⟩, hJ⟩, hcsLen⟩, hcsLt⟩,
    length_slacksOf K ws cs n⟩, blocksCheck_slacksOf K ws cs n hblk⟩, ?_⟩
  · rw [List.Nodup, List.pairwise_map] at hesNodup
    refine hesNodup.imp_of_mem fun {e₁ e₂} he₁ he₂ hne => ?_
    rw [edgeDistinct_iff]
    refine ⟨fun ⟨h1, h2⟩ => hne (Prod.ext h1 h2), fun ⟨h1, h2⟩ => ?_⟩
    exact (hesBnd e₁ he₁).2.2.2.2 (List.mem_map.mpr ⟨e₂, he₂, Prod.ext h2.symm h1.symm⟩)
  · intro e he
    obtain ⟨hu, hv, huv, hl, -⟩ := hesBnd e he
    simp [edgeBounds, hu, hv, huv, hl]
  · change cutSum + (J - cutSum) = J
    have : cutSum ≤ J := by
      change (pick (es.map fun e => e.2.2)
        (es.map fun e => !decide (cs.getD e.1 0 = cs.getD e.2.1 0))).sum ≤ J
      rw [hcutEq]
      exact hcut₀
    omega

/-! ### Frame-level helpers -/

private theorem blocks_of_decode {α : Type} [BitstringEncoding α] {x : List Bool}
    {as : List α} (h : bitDecode (α := List α) x = some as) :
    ∃ bs, undelimitBlocks x = some bs ∧
      List.Forall₂ (fun b a => bitDecode (α := α) b = some a) bs as := by
  change (undelimitBlocks x).bind (List.mapM bitDecode) = some as at h
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨bs, hb, List.mapM_eq_some_iff_forall₂.mp hm⟩

private theorem frames_cons_isEmpty (b : List Bool) (bs : List (List Bool)) :
    (delimit b ++ (bs.map delimit).flatten).isEmpty = false := by
  cases b <;> simp [delimit]

private theorem polyBit {g : List Bool → Bool} (hg : IsPolyTime g) :
    IsPolyTime (fun x => [g x]) :=
  hg.comp isPolyTime_singleton

/-- Check `P` on every strictly ordered pair `(b_i, b_j)` (`i < j`) of frames of `xs`. -/
private def pairAll (P : List Bool → List Bool → Bool) (xs : List Bool) : Bool :=
  match undelimitBlocks xs with
  | some bs => allPairsList P bs
  | none => false

private def stepP (P : List Bool → List Bool → Bool) (s : List Bool) : List Bool :=
  let v := (firstFrame s).headD false
  let xs := afterFrame s
  delimit [v && (xs.isEmpty ||
    ((undelimit xs).isSome && allF P (firstFrame xs) (afterFrame xs)))] ++ afterFrame xs

private theorem stepP_iterate (P : List Bool → List Bool → Bool) :
    ∀ (k : ℕ) (bs : List (List Bool)) (v : Bool), bs.length ≤ k →
      (stepP P)^[k] (delimit [v] ++ (bs.map delimit).flatten) =
        delimit [v && allPairsList P bs] ++ []
  | 0, bs, v, h => by
    rw [List.eq_nil_of_length_eq_zero (by omega : bs.length = 0)]
    simp [allPairsList]
  | k + 1, [], v, _ => by
    have hfix : stepP P (delimit [v] ++ []) = delimit [v] ++ [] := by
      simp only [stepP, firstFrame_delimit, afterFrame_delimit, List.headD_cons,
        List.isEmpty_nil, Bool.true_or, Bool.and_true, afterFrame_nil]
    simp only [List.map_nil, List.flatten_nil]
    rw [Function.iterate_succ_apply, hfix]
    simpa only [List.map_nil, List.flatten_nil] using stepP_iterate P k [] v (Nat.zero_le k)
  | k + 1, b :: bs, v, h => by
    rw [Function.iterate_succ_apply]
    have hs : stepP P (delimit [v] ++ ((b :: bs).map delimit).flatten) =
        delimit [v && bs.all (P b)] ++ (bs.map delimit).flatten := by
      simp only [stepP, List.map_cons, List.flatten_cons, firstFrame_delimit, afterFrame_delimit,
        List.headD_cons, frames_cons_isEmpty, Bool.false_or, undelimit_delimit, Option.isSome_some,
        Bool.true_and, allF, undelimitBlocks_flatten_delimit]
    rw [hs, stepP_iterate P k bs (v && bs.all (P b)) (by simpa using h)]
    simp [allPairsList, Bool.and_assoc]

private theorem length_stepP (P : List Bool → List Bool → Bool) (s : List Bool) :
    (stepP P s).length ≤ s.length + 3 := by
  have h₁ := length_afterFrame_le s
  have h₂ := length_afterFrame_le (afterFrame s)
  simp only [stepP, List.length_append, length_delimit, List.length_cons, List.length_nil]
  omega

private theorem polyStepP {P : List Bool → List Bool → Bool}
    (hP : IsPolyTime fun s => P (firstFrame s) (afterFrame s)) :
    IsPolyTime (stepP P) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hv := polyHead hF
  have hall := polyAllF hP (hA.comp hF) (hA.comp hA)
  have hok := combine Bool.and hv (combine Bool.or (hA.comp polyIsEmpty)
    (combine Bool.and (hA.comp polyUndelimitIsSome) hall))
  exact polyPack (polyBit hok) (hA.comp hA)

private theorem polyPairAll {P : List Bool → List Bool → Bool}
    (hP : IsPolyTime fun s => P (firstFrame s) (afterFrame s))
    {xs : List Bool → List Bool} (hxs : IsPolyTime xs) :
    IsPolyTime fun s => pairAll P (xs s) := by
  have hinit : IsPolyTime fun s => delimit [true] ++ xs s := polyPack (polyConst [true]) hxs
  have hiter := IsPolyTime.iterate (polyStepP hP) 9 fun t => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := length_stepP P t
    omega
  have hloop := (hinit.comp hiter).comp (polyHead polyFirstFrame)
  have hfull := combine Bool.and (hxs.comp polyUndelimitBlocksIsSome) hloop
  convert hfull using 2 with s
  simp only [Function.comp_apply]
  cases hx : undelimitBlocks (xs s) with
  | none => simp [pairAll, hx]
  | some bs =>
    have ex := blocks_decode_sound hx
    have hlen : bs.length ≤ (bitEncode (delimit [true] ++ xs s)).length + 1 := by
      have hb := blocks_length_le hx
      rw [length_bitEncode_bits]
      simp only [List.length_append, length_delimit, List.length_cons, List.length_nil]
      omega
    simp only [pairAll, hx, Option.isSome_some, Bool.true_and]
    rw [ex, stepP_iterate P _ bs true (by rw [← ex]; exact hlen)]
    simp only [Bool.true_and, firstFrame_delimit, List.headD_cons]

private theorem pairAll_decode {α : Type} [BitstringEncoding α]
    {P : List Bool → List Bool → Bool} {Q : α → α → Bool} {x : List Bool} {as : List α}
    (h : bitDecode (α := List α) x = some as)
    (hPQ : ∀ b₁ b₂ a₁ a₂, bitDecode (α := α) b₁ = some a₁ → bitDecode (α := α) b₂ = some a₂ →
      P b₁ b₂ = Q a₁ a₂) :
    pairAll P x = allPairsList Q as := by
  obtain ⟨bs, hb, hf⟩ := blocks_of_decode h
  simp only [pairAll, hb]
  clear h hb
  induction hf with
  | nil => rfl
  | @cons b a bs as hba hrest ih =>
    simp only [allPairsList, ih]
    congr 1
    clear ih
    induction hrest with
    | nil => rfl
    | cons hba' _ ih' => simp [hPQ _ _ _ _ hba hba', ih']

/-- Map a predicate `P c` over the frames of `xs`, producing one bit per frame. -/
private def mapBit (P : List Bool → List Bool → Bool) (c xs : List Bool) : List Bool :=
  match undelimitBlocks xs with
  | some bs => bs.map (P c)
  | none => []

private def stepM (P : List Bool → List Bool → Bool) (s : List Bool) : List Bool :=
  let c := firstFrame s
  let xs := firstFrame (afterFrame s)
  let acc := afterFrame (afterFrame s)
  delimit c ++ (delimit (afterFrame xs) ++
    (if xs.isEmpty then acc else acc ++ [P c (firstFrame xs)]))

private theorem stepM_iterate (P : List Bool → List Bool → Bool) (c : List Bool) :
    ∀ (k : ℕ) (bs : List (List Bool)) (acc : List Bool), bs.length ≤ k →
      (stepM P)^[k] (delimit c ++ (delimit (bs.map delimit).flatten ++ acc)) =
        delimit c ++ (delimit [] ++ (acc ++ bs.map (P c)))
  | 0, bs, acc, h => by
    rw [List.eq_nil_of_length_eq_zero (by omega : bs.length = 0)]
    simp
  | k + 1, [], acc, _ => by
    have hfix : stepM P (delimit c ++ (delimit [] ++ acc)) =
        delimit c ++ (delimit [] ++ acc) := by
      simp [stepM]
    simp only [List.map_nil, List.flatten_nil]
    rw [Function.iterate_succ_apply, hfix]
    simpa only [List.map_nil, List.flatten_nil] using stepM_iterate P c k [] acc (Nat.zero_le k)
  | k + 1, b :: bs, acc, h => by
    rw [Function.iterate_succ_apply]
    have hs : stepM P (delimit c ++ (delimit ((b :: bs).map delimit).flatten ++ acc)) =
        delimit c ++ (delimit (bs.map delimit).flatten ++ (acc ++ [P c b])) := by
      simp only [stepM, List.map_cons, List.flatten_cons, firstFrame_delimit, afterFrame_delimit,
        frames_cons_isEmpty, Bool.false_eq_true, ↓reduceIte]
    rw [hs, stepM_iterate P c k bs (acc ++ [P c b]) (by simpa using h)]
    simp [List.append_assoc]

private theorem length_stepM (P : List Bool → List Bool → Bool) (s : List Bool) :
    (stepM P s).length ≤ s.length + 3 := by
  have h₁ := length_frames s
  have h₂ := length_frames (afterFrame s)
  have h₃ := length_afterFrame_le (firstFrame (afterFrame s))
  simp only [stepM, List.length_append, length_delimit]
  split <;> simp <;> omega

private theorem polyStepM {P : List Bool → List Bool → Bool}
    (hP : IsPolyTime fun s => P (firstFrame s) (afterFrame s)) :
    IsPolyTime (stepM P) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hxs := hA.comp hF
  have hacc := hA.comp hA
  have hP' : IsPolyTime fun s => P (firstFrame s) (firstFrame (firstFrame (afterFrame s))) := by
    have := (polyPack hF (hxs.comp hF)).comp hP
    simpa only [Function.comp_def, firstFrame_delimit, afterFrame_delimit] using this
  exact polyPack hF (polyPack (hxs.comp hA)
    (polyIte (hxs.comp polyIsEmpty) hacc (polyAppend hacc (polyBit hP'))))

private theorem polyMapBit {P : List Bool → List Bool → Bool}
    (hP : IsPolyTime fun s => P (firstFrame s) (afterFrame s))
    {c xs : List Bool → List Bool} (hc : IsPolyTime c) (hxs : IsPolyTime xs) :
    IsPolyTime fun s => mapBit P (c s) (xs s) := by
  have hinit : IsPolyTime fun s => delimit (c s) ++ (delimit (xs s) ++ []) :=
    polyPack hc (polyPack hxs (polyConst []))
  have hiter := IsPolyTime.iterate (polyStepM hP) 9 fun t => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := length_stepM P t
    omega
  have hloop := (hinit.comp hiter).comp (polyAfterFrame.comp polyAfterFrame)
  have hfull := polyIte (hxs.comp polyUndelimitBlocksIsSome) hloop (polyConst [])
  convert hfull using 2 with s
  simp only [Function.comp_apply]
  cases hx : undelimitBlocks (xs s) with
  | none => simp [mapBit, hx]
  | some bs =>
    have ex := blocks_decode_sound hx
    have hlen : bs.length ≤ (bitEncode (delimit (c s) ++ (delimit (xs s) ++ []))).length + 1 := by
      have hb := blocks_length_le hx
      rw [length_bitEncode_bits]
      simp only [List.length_append, length_delimit, List.length_nil]
      omega
    simp only [mapBit, hx, Option.isSome_some, ↓reduceIte]
    rw [ex, stepM_iterate P (c s) _ bs [] (by rw [← ex]; exact hlen)]
    simp

private theorem mapBit_decode {α : Type} [BitstringEncoding α]
    {P : List Bool → List Bool → Bool} {Q : α → Bool} {c x : List Bool} {as : List α}
    (h : bitDecode (α := List α) x = some as)
    (hPQ : ∀ b a, bitDecode (α := α) b = some a → P c b = Q a) :
    mapBit P c x = as.map Q := by
  obtain ⟨bs, hb, hf⟩ := blocks_of_decode h
  simp only [mapBit, hb]
  clear h hb
  induction hf with
  | nil => rfl
  | cons hba _ ih => simp [hPQ _ _ hba, ih]

/-- Normalize every framed binary natural payload in a raw list. -/
private def normList : List Bool → List Bool :=
  blocks [] (fun b => [true, b])
    (fun l => if l = some false then [true, true, false] else [false])

private theorem polyNormList : IsPolyTime normList := polyBlocks _ _ _

private theorem normList_frames (ps : List (List Bool)) :
    normList (ps.map delimit).flatten = (ps.map fun p => delimit (normalizeNat p)).flatten := by
  induction ps with
  | nil => simp [normList]
  | cons p ps ih =>
    unfold normList at ih ⊢
    rw [List.map_cons, List.flatten_cons, blocks_frame, ih, List.map_cons, List.flatten_cons,
      List.nil_append]
    congr 1
    unfold normalizeNat
    split <;> simp_all [Cslib.Complexity.Karp.Emit3.delimit_eq]

private theorem normList_decode {x : List Bool} {ns : List ℕ}
    (h : bitDecode (α := List ℕ) x = some ns) : normList x = bitEncode ns := by
  rw [decode_list_nat] at h
  obtain ⟨bs, hb, rfl⟩ := Option.map_eq_some_iff.mp h
  rw [blocks_decode_sound hb, normList_frames, encode_decoded_nat_blocks]

/-- Finite-state scan on an encoded edge triple `delimit u ++ delimit v ++ l`: skip the two
leading frames and normalize the third binary natural `l`. States `0, 1` skip `u`, `2, 3` skip
`v`, `4` begins `l`, `5` records last bit `true`, and `6` records last bit `false`. -/
private def thirdNormStep : Fin 7 → Bool → Fin 7 × List Bool
  | 0, true => (1, [])
  | 0, false => (2, [])
  | 1, _ => (0, [])
  | 2, true => (3, [])
  | 2, false => (4, [])
  | 3, _ => (2, [])
  | 4, b => (if b then 5 else 6, [b])
  | 5, b => (if b then 5 else 6, [b])
  | 6, b => (if b then 5 else 6, [b])

private def thirdNormFinish (q : Fin 7) : List Bool := if q = 6 then [true] else []

private theorem scan_thirdNorm_tail (l : List Bool) (q : Fin 7) (hq : q = 4 ∨ q = 5 ∨ q = 6) :
    scan thirdNormStep thirdNormFinish q l =
      l ++ if (l.getLast?.or (if q = 6 then some false else none)) = some false
        then [true] else [] := by
  induction l generalizing q with
  | nil =>
    rcases hq with rfl | rfl | rfl <;> rfl
  | cons b l ih =>
    have hstep : thirdNormStep q b = (if b then 5 else 6, [b]) := by
      rcases hq with rfl | rfl | rfl <;> rfl
    have hq' : (if b then (5 : Fin 7) else 6) = 4 ∨ (if b then (5 : Fin 7) else 6) = 5 ∨
        (if b then (5 : Fin 7) else 6) = 6 := by
      cases b <;> simp
    rw [scan, hstep, ih _ hq', List.singleton_append, List.cons_append]
    congr 1
    cases l with
    | nil => cases b <;> simp
    | cons c cs =>
      obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp (show (c :: cs).getLast?.isSome by simp)
      simp [List.getLast?_cons_cons, hd]

private theorem scan_thirdNorm (u v l : List Bool) :
    scan thirdNormStep thirdNormFinish 0 (delimit u ++ (delimit v ++ l)) = normalizeNat l := by
  have skip2 : ∀ (v : List Bool),
      scan thirdNormStep thirdNormFinish 2 (delimit v ++ l) =
        scan thirdNormStep thirdNormFinish 4 l := by
    intro v
    induction v with
    | nil => rfl
    | cons b v ih => simpa [delimit, scan, thirdNormStep] using ih
  have skip0 : ∀ (u : List Bool),
      scan thirdNormStep thirdNormFinish 0 (delimit u ++ (delimit v ++ l)) =
        scan thirdNormStep thirdNormFinish 2 (delimit v ++ l) := by
    intro u
    induction u with
    | nil => rfl
    | cons b u ih => simpa [delimit, scan, thirdNormStep] using ih
  rw [skip0, skip2, scan_thirdNorm_tail l 4 (Or.inl rfl)]
  unfold normalizeNat
  cases h : l.getLast? with
  | none => simp
  | some b => cases b <;> simp

/-- Extract and normalize the edge lengths from a raw list of encoded edge triples. -/
private def edgeLengthsNorm : List Bool → List Bool :=
  frameMap thirdNormStep thirdNormFinish 0

private theorem polyEdgeLengthsNorm : IsPolyTime edgeLengthsNorm :=
  polyFrameMap thirdNormStep thirdNormFinish 0

private theorem edgeLengthsNorm_decode {E : List Bool} {es : List (ℕ × ℕ × ℕ)}
    (h : bitDecode (α := List (ℕ × ℕ × ℕ)) E = some es) :
    edgeLengthsNorm E = bitEncode (es.map fun e => e.2.2) := by
  obtain ⟨bs, hb, hf⟩ := blocks_of_decode h
  rw [blocks_decode_sound hb, edgeLengthsNorm, frameMap_frames]
  clear h hb
  change _ = (((es.map fun e => e.2.2).map bitEncode).map delimit).flatten
  simp only [List.map_map]
  congr 1
  induction hf with
  | nil => rfl
  | @cons er e bs es hbe _ ih =>
    obtain ⟨u, v, l⟩ := e
    obtain ⟨ur, r₁, rfl, -, hr₁⟩ := decoded_pair_parts hbe
    obtain ⟨vr, lr, rfl, -, hlr⟩ := decoded_pair_parts hr₁
    have el : decodeNat lr = l := Option.some.inj hlr
    simp only [List.map_cons, ih, Function.comp_apply, BinaryNatEncoding.bitEncode_nat]
    congr 2
    rw [scan_thirdNorm, normalizeNat_eq_encode_decode, el]

/-- Predecessor `decBits` as a finite-state scan (following `FrameLoop`). -/
private def decStep : Fin 3 → Bool → Fin 3 × List Bool
  | 0, false => (0, [true])
  | 0, true => (1, [])
  | 1, b => (2, [false, b])
  | 2, b => (2, [b])

private theorem scan_decStep (l : List Bool) :
    scan decStep (fun _ => []) 0 l = decBits l := by
  have h₂ (l : List Bool) : scan decStep (fun _ => []) 2 l = l := by
    induction l with
    | nil => rfl
    | cons b l ih => simp [scan, decStep, ih]
  have h₁ (l : List Bool) :
      scan decStep (fun _ => []) 1 l = if l = [] then [] else false :: l := by
    cases l with
    | nil => rfl
    | cons b l => simp [scan, decStep, h₂]
  induction l with
  | nil => rfl
  | cons b l ih => cases b <;> simp [scan, decStep, decBits, ih, h₁]

private theorem polyDecBits : IsPolyTime decBits := by
  have h := polyScan decStep (fun _ => []) 0
  rwa [show scan decStep (fun _ => []) 0 = decBits from funext scan_decStep] at h

private theorem length_decBits_le (l : List Bool) : (decBits l).length ≤ l.length := by
  induction l with
  | nil => simp [decBits]
  | cons b l ih =>
    cases b
    · simp [decBits]; omega
    · by_cases h : l = [] <;> simp [decBits, h]

private theorem encodeNat_isEmpty (n : ℕ) : (encodeNat n).isEmpty = decide (n = 0) := by
  by_cases h : n = 0
  · subst h; rfl
  · have hne : encodeNat n ≠ [] := by
      intro he
      have := decode_encodeNat n
      rw [he] at this
      exact h this.symm
    simp [h, hne]

/-! ### Subset-sum checks with slacks -/

private theorem bitEncode_natList (as : List ℕ) :
    bitEncode as = as.flatMap fun a => delimit (encodeNat a) := by
  change ((as.map bitEncode).map delimit).flatten = _
  simp [List.flatMap_def, Function.comp_def]

private theorem encodeSS_eq (as : List ℕ) (t : ℕ) :
    encodeSS as t = delimit (encodeNat t) ++ bitEncode as := by
  rw [bitEncode_natList]
  rfl

private theorem pick_append : ∀ (l₁ l₂ : List ℕ) (w₁ w₂ : List Bool), w₁.length = l₁.length →
    pick (l₁ ++ l₂) (w₁ ++ w₂) = pick l₁ w₁ ++ pick l₂ w₂
  | [], _, [], _, _ => rfl
  | a :: l₁, l₂, c :: w₁, w₂, h => by
    simp only [List.cons_append, pick, List.headD_cons, List.tail_cons]
    rw [pick_append l₁ l₂ w₁ w₂ (by simpa using h)]
    cases c <;> simp
  | [], _, _ :: _, _, h => by simp at h
  | _ :: _, _, [], _, h => by simp at h

/-- Run `ssCheck` on the framed target `tgt`, the normalized list `numsN` followed by the
normalized slack `sl`, and the mask `mask ++ [true]`. When `mask` has one bit per number
encoded by `numsN`, this checks that the masked sum of `numsN` plus `sl` equals `tgt`
(`sumSlackOk_eq`). -/
private def sumSlackOk (tgt numsN sl mask : List Bool) : Bool :=
  ssCheck (tgt ++ (numsN ++ delimit (normalizeNat sl))) (mask ++ [true])

private theorem polySumSlackOk {tgt numsN sl mask : List Bool → List Bool}
    (ht : IsPolyTime tgt) (hn : IsPolyTime numsN) (hs : IsPolyTime sl) (hm : IsPolyTime mask) :
    IsPolyTime fun s => sumSlackOk (tgt s) (numsN s) (sl s) (mask s) :=
  (polyPair
    (polyAppend ht (polyAppend hn
      ((hs.comp Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat).comp
        polyDelimit)))
    (polyAppend hm (polyConst [true]))).comp isPolyTime_ssCheck

private theorem sumSlackOk_eq (t : ℕ) (as : List ℕ) (sl mask : List Bool)
    (hmask : mask.length = as.length) :
    sumSlackOk (delimit (encodeNat t)) (bitEncode as) sl mask =
      decide ((pick as mask).sum + decodeNat sl = t) := by
  have he : delimit (encodeNat t) ++ (bitEncode as ++ delimit (normalizeNat sl)) =
      encodeSS (as ++ [decodeNat sl]) t := by
    rw [encodeSS_eq, bitEncode_natList, bitEncode_natList, List.flatMap_append,
      normalizeNat_eq_encode_decode]
    simp
  unfold sumSlackOk
  rw [he, Bool.eq_iff_iff, ssCheck_encode, pick_append _ _ _ _ hmask]
  simp [pick]

/-! ### Checking all block weight bounds -/

private def stB (v : Bool) (b S C Wn Kn : List Bool) : List Bool :=
  delimit [v] ++ (delimit b ++ (delimit S ++ (delimit C ++ (delimit Wn ++ Kn))))

private def stepB (s : List Bool) : List Bool :=
  let v := (firstFrame s).headD false
  let s₁ := afterFrame s
  let b := firstFrame s₁
  let s₂ := afterFrame s₁
  let S := firstFrame s₂
  let s₃ := afterFrame s₂
  let C := firstFrame s₃
  let s₄ := afterFrame s₃
  let Wn := firstFrame s₄
  let Kn := afterFrame s₄
  if b.isEmpty then stB v b S C Wn Kn
  else
    let b' := decBits b
    let ok := sumSlackOk Kn Wn (firstFrame S)
      (mapBit (fun tgt x => decide (decodeNat x = decodeNat tgt)) b' C)
    stB (v && ok) b' (afterFrame S) C Wn Kn

private theorem length_stepB (s : List Bool) : (stepB s).length ≤ s.length + 7 := by
  have h₀ := length_frames s
  have h₁ := length_frames (afterFrame s)
  have h₂ := length_frames (afterFrame (afterFrame s))
  have h₃ := length_frames (afterFrame (afterFrame (afterFrame s)))
  have h₄ := length_frames (afterFrame (afterFrame (afterFrame (afterFrame s))))
  have hd := length_decBits_le (firstFrame (afterFrame s))
  have ha := length_afterFrame_le (firstFrame (afterFrame (afterFrame s)))
  dsimp only [stepB]
  split <;> simp only [stB, List.length_append, length_delimit, List.length_cons,
    List.length_nil] <;> omega

private theorem polyStepB : IsPolyTime stepB := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hs₁ := hA
  have hs₂ := hs₁.comp hA
  have hs₃ := hs₂.comp hA
  have hs₄ := hs₃.comp hA
  have hv := polyHead hF
  have hb := hs₁.comp hF
  have hS := hs₂.comp hF
  have hC := hs₃.comp hF
  have hWn := hs₄.comp hF
  have hKn := hs₄.comp hA
  have hb' := hb.comp polyDecBits
  have hmask := polyMapBit (P := fun tgt x => decide (decodeNat x = decodeNat tgt))
    (polyNatEq hA hF) hb' hC
  have hok := polySumSlackOk hKn hWn (hS.comp hF) hmask
  have hkeep := polyPack (polyBit hv) (polyPack hb (polyPack hS (polyPack hC (polyPack hWn hKn))))
  have hnext := polyPack (polyBit (combine Bool.and hv hok))
    (polyPack hb' (polyPack (hS.comp hA) (polyPack hC (polyPack hWn hKn))))
  exact polyIte (hb.comp polyIsEmpty) hkeep hnext

private theorem stepB_iterate (K : ℕ) (ws cs : List ℕ) (C : List Bool)
    (hC : bitDecode (α := List ℕ) C = some cs) (hlen : cs.length = ws.length) :
    ∀ (k : ℕ) (sb : List (List Bool)) (v : Bool), sb.length ≤ k →
      stepB^[k] (stB v (encodeNat sb.length) (sb.map delimit).flatten C (bitEncode ws)
        (delimit (encodeNat K))) =
        stB (v && blocksCheck K ws cs (sb.map decodeNat)) [] [] C (bitEncode ws)
          (delimit (encodeNat K))
  | 0, sb, v, h => by
    rw [List.eq_nil_of_length_eq_zero (by omega : sb.length = 0)]
    simp [blocksCheck, encodeNat, encodeNum]
  | k + 1, [], v, _ => by
    have hfix : stepB (stB v [] [] C (bitEncode ws) (delimit (encodeNat K))) =
        stB v [] [] C (bitEncode ws) (delimit (encodeNat K)) := by
      simp [stepB, stB]
    have h0 : encodeNat 0 = [] := rfl
    simp only [List.length_nil, h0, List.map_nil, List.flatten_nil]
    rw [Function.iterate_succ_apply, hfix]
    simpa [h0] using stepB_iterate K ws cs C hC hlen k [] v (Nat.zero_le k)
  | k + 1, sl :: sb, v, h => by
    rw [Function.iterate_succ_apply]
    have hne : (encodeNat (sb.length + 1)).isEmpty = false := by
      rw [encodeNat_isEmpty]; simp
    have hmask : mapBit (fun tgt x => decide (decodeNat x = decodeNat tgt))
        (encodeNat sb.length) C = cs.map (fun a => decide (a = sb.length)) :=
      mapBit_decode hC fun b a hba => by
        have ea : decodeNat b = a := Option.some.inj hba
        rw [ea, decode_encodeNat]
    have hs : stepB (stB v (encodeNat (sb.length + 1)) ((sl :: sb).map delimit).flatten C
        (bitEncode ws) (delimit (encodeNat K))) =
        stB (v && decide ((pick ws (cs.map fun a => decide (a = sb.length))).sum +
          decodeNat sl = K)) (encodeNat sb.length) (sb.map delimit).flatten C
          (bitEncode ws) (delimit (encodeNat K)) := by
      simp only [stepB, stB, List.map_cons, List.flatten_cons, firstFrame_delimit,
        afterFrame_delimit, List.headD_cons, hne, Bool.false_eq_true, ↓reduceIte,
        decBits_encodeNat, hmask]
      rw [sumSlackOk_eq K ws sl _ (by simp [hlen])]
    simp only [List.length_cons] at h ⊢
    rw [hs, stepB_iterate K ws cs C hC hlen k sb _ (by omega)]
    simp [blocksCheck, Bool.and_assoc]

private def blocksOkRaw (N W Kr C S : List Bool) : Bool :=
  let init := stB true (normalizeNat N) S C (normList W) (delimit (normalizeNat Kr))
  (firstFrame (stepB^[(bitEncode init).length + 1] init)).headD false

private theorem polyBlocksOkRaw {N W Kr C S : List Bool → List Bool}
    (hN : IsPolyTime N) (hW : IsPolyTime W) (hKr : IsPolyTime Kr) (hC : IsPolyTime C)
    (hS : IsPolyTime S) : IsPolyTime fun s => blocksOkRaw (N s) (W s) (Kr s) (C s) (S s) := by
  have hnorm := Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat
  have hinit := polyPack (polyConst [true]) (polyPack (hN.comp hnorm)
    (polyPack hS (polyPack hC
      (polyPack (hW.comp polyNormList) ((hKr.comp hnorm).comp polyDelimit)))))
  have hiter := IsPolyTime.iterate polyStepB 21 fun t => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := length_stepB t
    omega
  exact (hinit.comp hiter).comp (polyHead polyFirstFrame)

private theorem blocksOkRaw_eq {N W Kr C S : List Bool} {ws cs sls : List ℕ}
    (hW : bitDecode (α := List ℕ) W = some ws) (hC : bitDecode (α := List ℕ) C = some cs)
    (hS : bitDecode (α := List ℕ) S = some sls)
    (hws : ws.length = decodeNat N) (hcs : cs.length = decodeNat N)
    (hsls : sls.length = decodeNat N) :
    blocksOkRaw N W Kr C S = blocksCheck (decodeNat Kr) ws cs sls := by
  obtain ⟨sb, hsb, hfsb⟩ := blocks_of_decode hS
  have esb : sls = sb.map decodeNat := by
    clear hS hsls hsb
    induction hfsb with
    | nil => rfl
    | cons hba _ ih =>
      have ea : decodeNat _ = _ := Option.some.inj hba
      simp [ea, ih]
  have hsbLen : sb.length = decodeNat N := by rw [← hsls, esb, List.length_map]
  have hSraw : S = (sb.map delimit).flatten := blocks_decode_sound hsb
  dsimp only [blocksOkRaw]
  rw [normList_decode hW, normalizeNat_eq_encode_decode N, normalizeNat_eq_encode_decode Kr,
    ← hsbLen, hSraw]
  have hlen : sb.length ≤
      (bitEncode (stB true (encodeNat sb.length) (sb.map delimit).flatten C (bitEncode ws)
        (delimit (encodeNat (decodeNat Kr))))).length + 1 := by
    have hb := blocks_length_le hsb
    rw [hSraw] at hb
    rw [length_bitEncode_bits]
    simp only [stB, List.length_append, length_delimit, List.length_cons, List.length_nil]
    omega
  rw [stepB_iterate (decodeNat Kr) ws cs C hC (hcs.trans hws.symm) _ sb true hlen, ← esb]
  simp only [stB, Bool.true_and, firstFrame_delimit, List.headD_cons]

/-! ### The verifier on raw bit strings -/

private def edgeDistinctRaw (e₁ e₂ : List Bool) : Bool :=
  !(decide (decodeNat (firstFrame e₁) = decodeNat (firstFrame e₂)) &&
    decide (decodeNat (firstFrame (afterFrame e₁)) = decodeNat (firstFrame (afterFrame e₂)))) &&
    !(decide (decodeNat (firstFrame e₁) = decodeNat (firstFrame (afterFrame e₂))) &&
      decide (decodeNat (firstFrame (afterFrame e₁)) = decodeNat (firstFrame e₂)))

private def edgeBoundsRaw (N e : List Bool) : Bool :=
  decide (decodeNat (firstFrame e) < decodeNat N) &&
    decide (decodeNat (firstFrame (afterFrame e)) < decodeNat N) &&
    !decide (decodeNat (firstFrame e) = decodeNat (firstFrame (afterFrame e))) &&
    !(afterFrame (afterFrame e)).isEmpty

private def edgeCutRaw (C e : List Bool) : Bool :=
  !decide (decodeNat (frameAt (firstFrame e) C) =
    decodeNat (frameAt (firstFrame (afterFrame e)) C))

private def checkRaw (x w : List Bool) : Bool :=
  let N := firstFrame x
  let x₁ := afterFrame x
  let W := firstFrame x₁
  let x₂ := afterFrame x₁
  let E := firstFrame x₂
  let x₃ := afterFrame x₂
  let Kr := firstFrame x₃
  let Jr := afterFrame x₃
  let C := firstFrame w
  let w₁ := afterFrame w
  let S := firstFrame w₁
  let CutSl := afterFrame w₁
  frameCountEq N W &&
    allF (fun _ p => !p.isEmpty) [] W &&
    pairAll edgeDistinctRaw E &&
    allF edgeBoundsRaw N E &&
    !Kr.isEmpty && !Jr.isEmpty &&
    frameCountEq N C &&
    allF (fun N c => decide (decodeNat c < decodeNat N)) N C &&
    frameCountEq N S &&
    blocksOkRaw N W Kr C S &&
    sumSlackOk (delimit (normalizeNat Jr)) (edgeLengthsNorm E) CutSl (mapBit edgeCutRaw C E)

/-- The verifier on pairs `(x, w)`: both decode and the raw check passes. -/
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := GraphPartitioningInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && checkRaw q.1 q.2

private theorem decodeNat_eq_of_decode {p : List Bool} {n : ℕ}
    (h : bitDecode (α := ℕ) p = some n) : decodeNat p = n :=
  Option.some.inj h

private theorem not_isEmpty_eq_decide_pos (p : List Bool) :
    (!p.isEmpty) = decide (0 < decodeNat p) := by
  rw [Bool.eq_iff_iff]
  simp only [Bool.not_eq_true', List.isEmpty_eq_false_iff, decide_eq_true_eq, Nat.pos_iff_ne_zero,
    ne_eq, decodeNat_eq_zero_iff]

private theorem decodeNat_frameAt_eq_getD {C : List Bool} {cs : List ℕ}
    (hC : bitDecode (α := List ℕ) C = some cs) (j : List Bool) :
    decodeNat (frameAt j C) = cs.getD (decodeNat j) 0 := by
  by_cases hj : decodeNat j < cs.length
  · have hf := frameAt_decode hC hj
    rw [decodeNat_eq_of_decode hf, List.getD_eq_getElem _ _ hj]
  · obtain ⟨bs, hb, hf⟩ := blocks_of_decode hC
    have hlen := hf.length_eq
    simp only [frameAt, hb]
    rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
    rfl

private theorem edgeDistinctRaw_eq {b₁ b₂ : List Bool} {e₁ e₂ : ℕ × ℕ × ℕ}
    (h₁ : bitDecode b₁ = some e₁) (h₂ : bitDecode b₂ = some e₂) :
    edgeDistinctRaw b₁ b₂ = edgeDistinct e₁ e₂ := by
  obtain ⟨hu₁, hr₁⟩ := decode_pair_fields h₁
  obtain ⟨hv₁, -⟩ := decode_pair_fields hr₁
  obtain ⟨hu₂, hr₂⟩ := decode_pair_fields h₂
  obtain ⟨hv₂, -⟩ := decode_pair_fields hr₂
  simp only [edgeDistinctRaw, edgeDistinct, decodeNat_eq_of_decode hu₁, decodeNat_eq_of_decode hv₁,
    decodeNat_eq_of_decode hu₂, decodeNat_eq_of_decode hv₂]

private theorem edgeBoundsRaw_eq {N b : List Bool} {n : ℕ} {e : ℕ × ℕ × ℕ}
    (hN : bitDecode N = some n) (hb : bitDecode b = some e) :
    edgeBoundsRaw N b = edgeBounds n e := by
  obtain ⟨hu, hr⟩ := decode_pair_fields hb
  obtain ⟨hv, hl⟩ := decode_pair_fields hr
  simp only [edgeBoundsRaw, edgeBounds, decodeNat_eq_of_decode hN, decodeNat_eq_of_decode hu,
    decodeNat_eq_of_decode hv, not_isEmpty_eq_decide_pos, decodeNat_eq_of_decode hl]

private theorem edgeCutRaw_eq {C b : List Bool} {cs : List ℕ} {e : ℕ × ℕ × ℕ}
    (hC : bitDecode C = some cs) (hb : bitDecode b = some e) :
    edgeCutRaw C b = !decide (cs.getD e.1 0 = cs.getD e.2.1 0) := by
  obtain ⟨hu, hr⟩ := decode_pair_fields hb
  obtain ⟨hv, -⟩ := decode_pair_fields hr
  simp only [edgeCutRaw, decodeNat_frameAt_eq_getD hC, decodeNat_eq_of_decode hu,
    decodeNat_eq_of_decode hv]

private theorem checkRaw_eq {x w : List Bool} {i : GraphPartitioningInstance} {cert : Certificate}
    (hx : bitDecode x = some i) (hw : bitDecode w = some cert) :
    checkRaw x w = check i cert := by
  obtain ⟨n, ws, es, K, J⟩ := i
  obtain ⟨cs, sls, cutSl⟩ := cert
  obtain ⟨hN, hx₁⟩ := decode_pair_fields hx
  obtain ⟨hW, hx₂⟩ := decode_pair_fields hx₁
  obtain ⟨hE, hx₃⟩ := decode_pair_fields hx₂
  obtain ⟨hK, hJ⟩ := decode_pair_fields hx₃
  obtain ⟨hC, hw₁⟩ := decode_pair_fields hw
  obtain ⟨hS, hCut⟩ := decode_pair_fields hw₁
  have en := decodeNat_eq_of_decode hN
  have eK := decodeNat_eq_of_decode hK
  have eJ := decodeNat_eq_of_decode hJ
  have eCut := decodeNat_eq_of_decode hCut
  have hcutMask : mapBit edgeCutRaw (firstFrame w) (firstFrame (afterFrame (afterFrame x))) =
      es.map (fun e => !decide (cs.getD e.1 0 = cs.getD e.2.1 0)) :=
    mapBit_decode hE fun b e hb => edgeCutRaw_eq hC hb
  have hcutOk : sumSlackOk
      (delimit (normalizeNat (afterFrame (afterFrame (afterFrame (afterFrame x))))))
      (edgeLengthsNorm (firstFrame (afterFrame (afterFrame x))))
      (afterFrame (afterFrame w))
      (mapBit edgeCutRaw (firstFrame w) (firstFrame (afterFrame (afterFrame x)))) =
      decide ((pick (es.map fun e => e.2.2)
        (es.map fun e => !decide (cs.getD e.1 0 = cs.getD e.2.1 0))).sum + cutSl = J) := by
    rw [normalizeNat_eq_encode_decode, eJ, edgeLengthsNorm_decode hE, hcutMask,
      sumSlackOk_eq J (es.map fun e => e.2.2) _ _ (by simp), eCut]
  simp only [checkRaw, check, frameCountEq_decode hW, frameCountEq_decode hC,
    frameCountEq_decode hS, en, not_isEmpty_eq_decide_pos, eK, eJ, hcutOk]
  rw [allF_decode hW (fun b a hb => by rw [decodeNat_eq_of_decode hb]),
    pairAll_decode hE (fun b₁ b₂ e₁ e₂ h₁ h₂ => edgeDistinctRaw_eq h₁ h₂),
    allF_decode hE (fun b e hb => edgeBoundsRaw_eq hN hb),
    allF_decode hC (fun b a hb => by rw [decodeNat_eq_of_decode hb, en])]
  by_cases hws : ws.length = n
  · by_cases hcs : cs.length = n
    · by_cases hsls : sls.length = n
      · rw [blocksOkRaw_eq hW hC hS (en.symm ▸ hws) (en.symm ▸ hcs) (en.symm ▸ hsls), eK]
      · simp [hsls]
    · simp [hcs]
  · simp [hws]

private theorem verify_of_decode {x w : List Bool} {i : GraphPartitioningInstance}
    {cert : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some cert) :
    verify (x, w) = check i cert := by
  simp [verify, hx, hw, checkRaw_eq hx hw]

private theorem verify_of_decode_none_left {x : List Bool}
    (hx : bitDecode (α := GraphPartitioningInstance) x = none) (w : List Bool) :
    verify (x, w) = false := by
  simp [verify, hx]

private theorem verify_of_decode_none_right {w : List Bool}
    (hw : bitDecode (α := Certificate) w = none) (x : List Bool) :
    verify (x, w) = false := by
  simp [verify, hw]

/-! ### The verifier is polynomial-time -/

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hnorm := Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat
  have hEdgeDist : IsPolyTime fun s => edgeDistinctRaw (firstFrame s) (afterFrame s) := by
    have u1 := hF.comp hF
    have v1 := (hF.comp hA).comp hF
    have u2 := hA.comp hF
    have v2 := (hA.comp hA).comp hF
    exact combine Bool.and
      (polyNotB (combine Bool.and (polyNatEq u1 u2) (polyNatEq v1 v2)))
      (polyNotB (combine Bool.and (polyNatEq u1 v2) (polyNatEq v1 u2)))
  have hEdgeBnd : IsPolyTime fun s => edgeBoundsRaw (firstFrame s) (afterFrame s) := by
    have u := hA.comp hF
    have v := (hA.comp hA).comp hF
    have l := (hA.comp hA).comp hA
    exact combine Bool.and
      (combine Bool.and (combine Bool.and (polyNatLt u hF) (polyNatLt v hF))
        (polyNotB (polyNatEq u v)))
      (polyNotB (l.comp polyIsEmpty))
  have hEdgeCut : IsPolyTime fun s => edgeCutRaw (firstFrame s) (afterFrame s) := by
    have u := hA.comp hF
    have v := (hA.comp hA).comp hF
    exact polyNotB (polyNatEq (polyFrameAt u hF) (polyFrameAt v hF))
  have hN := hX.comp hF
  have hx₁ := hX.comp hA
  have hWs := hx₁.comp hF
  have hx₂ := hx₁.comp hA
  have hE := hx₂.comp hF
  have hx₃ := hx₂.comp hA
  have hKr := hx₃.comp hF
  have hJr := hx₃.comp hA
  have hC := hW.comp hF
  have hw₁ := hW.comp hA
  have hS := hw₁.comp hF
  have hCutSl := hw₁.comp hA
  have c₁ := polyFrameCountEq hN hWs
  have c₂ := polyAllF (P := fun _ p => !p.isEmpty) (polyNotB (hA.comp polyIsEmpty))
    (polyConst []) hWs
  have c₃ := polyPairAll hEdgeDist hE
  have c₄ := polyAllF hEdgeBnd hN hE
  have c₅ := polyNotB (hKr.comp polyIsEmpty)
  have c₆ := polyNotB (hJr.comp polyIsEmpty)
  have c₇ := polyFrameCountEq hN hC
  have c₈ := polyAllF (P := fun N c => decide (decodeNat c < decodeNat N)) (polyNatLt hA hF) hN hC
  have c₉ := polyFrameCountEq hN hS
  have c₁₀ := polyBlocksOkRaw hN hWs hKr hC hS
  have c₁₁ := polySumSlackOk ((hJr.comp hnorm).comp polyDelimit) (hE.comp polyEdgeLengthsNorm)
    hCutSl (polyMapBit hEdgeCut hC hE)
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
      c₁ c₂) c₃) c₄) c₅) c₆) c₇) c₈) c₉) c₁₀) c₁₁

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hinst : PolyDecodable GraphPartitioningInstance :=
    polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod (polyDecodable_list polyDecodable_nat)
        (polyDecodable_prod
          (polyDecodable_list (polyDecodable_prod polyDecodable_nat
            (polyDecodable_prod polyDecodable_nat polyDecodable_nat)))
          (polyDecodable_prod polyDecodable_nat polyDecodable_nat)))
  have hcert : PolyDecodable Certificate :=
    polyDecodable_prod (polyDecodable_list polyDecodable_nat)
      (polyDecodable_prod (polyDecodable_list polyDecodable_nat) polyDecodable_nat)
  have h := combine Bool.and (combine Bool.and (hinst _ hX) (hcert _ hW)) (polyCheckRaw hX hW)
  refine polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode, verify]

/-! ### Certificate length bound and membership in NP -/

private theorem size_decodeNat_le (p : List Bool) : (decodeNat p).size ≤ p.length + 1 := by
  rw [← BinaryNatEncoding.length_encodeNat, ← normalizeNat_eq_encode_decode]
  exact length_normalizeNat_le p

private theorem length_certificate_le {x : List Bool} {i : GraphPartitioningInstance}
    {cert : Certificate} (hx : bitDecode x = some i) (hwsLen : i.2.1.length = i.1)
    (hcsLen : cert.1.length = i.1) (hcsLt : ∀ a ∈ cert.1, a < i.1)
    (hslsLen : cert.2.1.length = i.1) (hslsLe : ∀ s ∈ cert.2.1, s ≤ i.2.2.2.1)
    (hcutLe : cert.2.2 ≤ i.2.2.2.2) :
    (bitEncode cert).length ≤ 10 * (x.length + 1) ^ 2 := by
  obtain ⟨n, ws, es, K, J⟩ := i
  obtain ⟨cs, sls, cutSl⟩ := cert
  obtain ⟨Np, r₁, rfl, -, hr₁⟩ := decoded_pair_parts hx
  obtain ⟨Wp, r₂, rfl, hWp, hr₂⟩ := decoded_pair_parts hr₁
  obtain ⟨Ep, r₃, rfl, -, hr₃⟩ := decoded_pair_parts hr₂
  obtain ⟨Kp, Jp, rfl, hKp, hJp⟩ := decoded_pair_parts hr₃
  have eK : decodeNat Kp = K := decodeNat_eq_of_decode hKp
  have eJ : decodeNat Jp = J := decodeNat_eq_of_decode hJp
  dsimp only at hwsLen hcsLen hcsLt hslsLen hslsLe hcutLe
  have hnW : n ≤ Wp.length := hwsLen ▸ decoded_list_length_le hWp
  have hKs : K.size ≤ Kp.length + 1 := eK ▸ size_decodeNat_le Kp
  have hJs : J.size ≤ Jp.length + 1 := eJ ▸ size_decodeNat_le Jp
  have hcsEnc : (bitEncode cs).length ≤ n * (2 * n + 1) :=
    bounded_nat_list_encode_length_le cs n hcsLen.le hcsLt
  have hslsEnc : (bitEncode sls).length ≤ n * (2 * K.size + 1) := by
    have h := list_nat_encode_length_le sls K.size fun s hs => Nat.size_le_size (hslsLe s hs)
    rwa [hslsLen] at h
  have hcutEnc : (bitEncode cutSl).length ≤ J.size := by
    rw [BinaryNatEncoding.length_bitEncode]
    exact Nat.size_le_size hcutLe
  change (delimit (bitEncode cs) ++ (delimit (bitEncode sls) ++ bitEncode cutSl)).length ≤ _
  simp only [List.length_append, length_delimit]
  set X := 2 * Np.length + 1 + (2 * Wp.length + 1 + (2 * Ep.length + 1 + (2 * Kp.length + 1 +
    Jp.length)))
  have hnX : n ≤ X := by omega
  have hKX : K.size ≤ X + 1 := by omega
  have hJX : J.size ≤ X + 1 := by omega
  have hmul1 : n * (2 * n + 1) ≤ X * (2 * X + 1) := Nat.mul_le_mul hnX (by omega)
  have hmul2 : n * (2 * K.size + 1) ≤ X * (2 * (X + 1) + 1) := Nat.mul_le_mul hnX (by omega)
  nlinarith

/-- **GRAPH PARTITIONING belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem graphPartitioning_mem_NP :
    graphPartitioningDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 10 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := GraphPartitioningInstance) x with
  | none =>
    simp [graphPartitioningDec, hx, verify_of_decode_none_left hx]
  | some i =>
    simp only [graphPartitioningDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨cert, hchk, hcsLen, hcsLt, hslsLen, hslsLe, hcutLe⟩ := check_complete hw hf
      refine ⟨bitEncode cert, ?_, ?_⟩
      · simpa using length_certificate_le hx hw.1 hcsLen hcsLt hslsLen hslsLe hcutLe
      · rw [verify_of_decode hx (bitDecode_bitEncode cert)]
        exact hchk
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify_of_decode_none_right hw] at hv
      | some cert =>
        rw [verify_of_decode hx hw] at hv
        exact check_sound hv

end MetaMathlibExt.Complexity.NPComplete.GraphPartitioning
