/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.UnboundedParallelBatchingReleaseWeightedTardinessDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Complexity.NPComplete.ResourceConstrainedSchedulingMemNP
import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Stacks.BoundedBinaryCursor
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# UNBOUNDED PARALLEL-BATCHING WEIGHTED TARDINESS WITH RELEASE DATES belongs to NP

This module proves `unboundedParallelBatchingReleaseWeightedTardiness_mem_NP`, the membership
half of the NP-completeness statement in
`WantedExt.Complexity.NPComplete.UnboundedParallelBatchingReleaseWeightedTardinessWanted`, and
three lemmas on the batch sequences of `BoundedParallelBatchingReleaseCompletionDefs`.

The certificate gives each job its batch, the batch's start and length, and its cost.
-/

namespace MetaMathlibExt.Complexity.NPComplete.UnboundedParallelBatchingReleaseWeightedTardiness

open BoundedParallelBatchingReleaseCompletion (IsBatchSequence completion batchLength)

/-! ### Batch sequences from batch data, and short batch sequences -/

section BatchSequences

variable {n : ℕ}

/-- **The length of a batch is the processing time of one of its jobs.** For processing times
$p$ and a batch assignment $B$ of the jobs $\{0, \dots, n - 1\}$, every job $j$ satisfies
$p_j \le P(B_j)$, where $P(b)$ is the largest processing time of the jobs of batch $b$, and some
job $k$ of the batch of $j$ has $p_k = P(B_j)$.

This is `Finset.le_sup` and `Finset.exists_mem_eq_sup` for the jobs of the batch of $j$. -/
public theorem le_batchLength_and_exists_eq (p B : Fin n → ℕ) (j : Fin n) :
    p j ≤ batchLength p B (B j) ∧ ∃ k, B k = B j ∧ p k = batchLength p B (B j) := by
  have hj : j ∈ Finset.univ.filter fun k => B k = B j :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩
  refine ⟨Finset.le_sup (f := p) hj, ?_⟩
  obtain ⟨k, hk, he⟩ := Finset.exists_mem_eq_sup _ ⟨j, hj⟩ p
  exact ⟨k, (Finset.mem_filter.mp hk).2, he.symm⟩

/-- **Batch data determine a batch sequence.** For every job $j$ of $\{0, \dots, n - 1\}$ let
$b_j$ be its batch, and $s_j$ and $L_j$ the start and the length of that batch. Suppose that jobs
of one batch have the same start and the same length, that $s_j + L_j \le s_k$ whenever
$b_j < b_k$, that $p_j \le L_j$ for every job, and that every $L_j$ is the processing time $p_k$
of some job $k$ with $b_k = b_j$. Then some start function $S$ makes $b$ a batch sequence for $p$
in which the batch of every job $j$ starts at $S(b_j) = s_j$ and $j$ completes at $s_j + L_j$.

Source: derived here. -/
public theorem exists_isBatchSequence_of_slots {p b s L : Fin n → ℕ}
    (hsame : ∀ j k, b j = b k → s j = s k ∧ L j = L k)
    (hord : ∀ j k, b j < b k → s j + L j ≤ s k) (hle : ∀ j, p j ≤ L j)
    (hwit : ∀ j, ∃ k, b k = b j ∧ p k = L j) :
    ∃ S : ℕ → ℕ, IsBatchSequence p b S ∧ ∀ j, S (b j) = s j ∧ completion p b S j = s j + L j := by
  classical
  have hlen (j : Fin n) : batchLength p b (b j) = L j := by
    unfold batchLength
    apply le_antisymm
    · exact Finset.sup_le fun k hk => (hle k).trans (hsame k j (Finset.mem_filter.mp hk).2).2.le
    · obtain ⟨k, hk, he⟩ := hwit j
      rw [← he]
      exact Finset.le_sup (f := p) (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩)
  let S : ℕ → ℕ := fun v => (Finset.univ.filter fun k => b k = v).sup s
  have hS (j : Fin n) : S (b j) = s j := by
    apply le_antisymm
    · exact Finset.sup_le fun k hk => (hsame k j (Finset.mem_filter.mp hk).2).1.le
    · exact Finset.le_sup (f := s) (Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩)
  refine ⟨S, ?_, fun j => ⟨hS j, ?_⟩⟩
  · intro j k hjk
    rw [hS, hS, hlen]
    exact hord j k hjk
  · rw [completion, hS, hlen]

/-- **Short batch sequences.** Let $B$ and $S$ be a batch sequence for the processing times $p$
of the jobs $\{0, \dots, n - 1\}$ in which every job $j$ starts no earlier than $r_j$. Then there
is a batch sequence $B'$, $S'$ for $p$ in which every job $j$ starts no earlier than $r_j$, has a
batch index $B'_j < n$ and a start $S'(B'_j) \le \sum_k (r_k + p_k)$, and completes no later than
under $B$, $S$.

Source: derived here. -/
public theorem exists_isBatchSequence_small {p r B : Fin n → ℕ} {S : ℕ → ℕ}
    (hseq : IsBatchSequence p B S) (hrel : ∀ j, r j ≤ S (B j)) :
    ∃ (B' : Fin n → ℕ) (S' : ℕ → ℕ), IsBatchSequence p B' S' ∧ (∀ j, r j ≤ S' (B' j)) ∧
      (∀ j, B' j < n) ∧ (∀ j, S' (B' j) ≤ ∑ k, (r k + p k)) ∧
      ∀ j, completion p B' S' j ≤ completion p B S j := by
  classical
  set V := Finset.univ.image B with hV
  have hmem (j : Fin n) : B j ∈ V := Finset.mem_image_of_mem B (Finset.mem_univ j)
  -- The rank of a batch among the batches used.
  let rk : Fin n → ℕ := fun j => (V.filter (· < B j)).card
  have rk_lt {j k : Fin n} (h : B j < B k) : rk j < rk k := by
    refine Finset.card_lt_card ⟨fun u hu => ?_, fun hsub => ?_⟩
    · rw [Finset.mem_filter] at hu ⊢
      exact ⟨hu.1, hu.2.trans h⟩
    · have := hsub (Finset.mem_filter.mpr ⟨hmem j, h⟩)
      simp at this
  have rk_lt_iff (j k : Fin n) : rk j < rk k ↔ B j < B k := by
    refine ⟨fun h => ?_, rk_lt⟩
    rcases lt_trichotomy (B j) (B k) with hlt | heq | hgt
    · exact hlt
    · exact absurd h (by simp only [rk, heq, lt_irrefl, not_false_eq_true])
    · exact absurd h (lt_asymm (rk_lt hgt))
  have rk_eq_iff (j k : Fin n) : rk j = rk k ↔ B j = B k :=
    eq_iff_eq_of_lt_iff_lt_of_gt_iff_gt (rk_lt_iff j k) (rk_lt_iff k j)
  have rk_lt_n (j : Fin n) : rk j < n := by
    have hlt : rk j < V.card := by
      refine Finset.card_lt_card ⟨Finset.filter_subset _ _, fun hsub => ?_⟩
      have := hsub (hmem j)
      simp at this
    exact hlt.trans_le ((Finset.card_image_le).trans (by simp))
  -- The new start of a batch, as a function of its old index.
  let L : ℕ → ℕ := batchLength p B
  let R : ℕ := ∑ k, r k
  let T : ℕ → ℕ := fun v => min (S v) (R + ∑ u ∈ V.filter (· < v), L u)
  let S' : ℕ → ℕ := fun m => (Finset.univ.filter fun k => rk k = m).sup fun k => T (B k)
  have hS' (j : Fin n) : S' (rk j) = T (B j) := by
    apply le_antisymm
    · refine Finset.sup_le fun k hk => ?_
      rw [(rk_eq_iff k j).mp (Finset.mem_filter.mp hk).2]
    · exact Finset.le_sup (f := fun k => T (B k)) (Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩)
  have hL (j : Fin n) : batchLength p rk (rk j) = L (B j) := by
    simp only [L, batchLength]
    congr 1
    exact Finset.filter_congr fun k _ => rk_eq_iff k j
  have hR (j : Fin n) : r j ≤ R :=
    Finset.single_le_sum (fun k _ => Nat.zero_le (r k)) (Finset.mem_univ j)
  refine ⟨rk, S', ?_, fun j => ?_, rk_lt_n, fun j => ?_, fun j => ?_⟩
  · intro j k hjk
    have hB := (rk_lt_iff j k).mp hjk
    rw [hS', hS', hL]
    refine le_min ((Nat.add_le_add_right (min_le_left _ _) _).trans (hseq j k hB)) ?_
    have hins : insert (B j) (V.filter (· < B j)) ⊆ V.filter (· < B k) := by
      intro u hu
      rw [Finset.mem_insert, Finset.mem_filter] at hu
      rw [Finset.mem_filter]
      rcases hu with rfl | ⟨hu, hlt⟩
      · exact ⟨hmem j, hB⟩
      · exact ⟨hu, hlt.trans hB⟩
    have hnot : B j ∉ V.filter (· < B j) := by simp
    have hsum := Finset.sum_le_sum_of_subset (f := L) hins
    rw [Finset.sum_insert hnot] at hsum
    calc T (B j) + L (B j) ≤ (R + ∑ u ∈ V.filter (· < B j), L u) + L (B j) :=
          Nat.add_le_add_right (min_le_right _ _) _
      _ = R + (L (B j) + ∑ u ∈ V.filter (· < B j), L u) := by omega
      _ ≤ R + ∑ u ∈ V.filter (· < B k), L u := Nat.add_le_add_left hsum _
  · rw [hS']
    exact le_min (hrel j) ((hR j).trans (Nat.le_add_right _ _))
  · rw [hS']
    have hLsum : ∑ u ∈ V, L u ≤ ∑ k, p k := by
      calc ∑ u ∈ V, L u ≤ ∑ u ∈ V, ∑ k ∈ Finset.univ.filter (fun k => B k = u), p k := by
            refine Finset.sum_le_sum fun u _ => Finset.sup_le fun k hk => ?_
            exact Finset.single_le_sum (fun i _ => Nat.zero_le (p i)) hk
        _ = ∑ k, p k := Finset.sum_fiberwise_of_maps_to (fun k _ => hmem k) p
    calc T (B j) ≤ R + ∑ u ∈ V.filter (· < B j), L u := min_le_right _ _
      _ ≤ R + ∑ u ∈ V, L u := Nat.add_le_add_left
          (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)) _
      _ ≤ R + ∑ k, p k := Nat.add_le_add_left hLsum _
      _ = ∑ k, (r k + p k) := Finset.sum_add_distrib.symm
  · simp only [completion]
    rw [hS', hL]
    exact Nat.add_le_add_right (min_le_left _ _) _

end BatchSequences

/-! ### Checks on decoded slots -/

open BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open ResourceConstrainedScheduling (polyAddEq blocks_of_decode decodeNat_eq_of_decode)
open MinimumEquivalentDigraph (length_encode_list_le size_decodeNat_le)

private abbrev Inst := UnboundedParallelBatchingReleaseWeightedTardinessInstance

/-- Batch, batch start, batch length, processing time, cost, and the total cost of the jobs
listed before. -/
private abbrev Slot := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

private def bat (x : Slot) : ℕ := x.1
private def beg (x : Slot) : ℕ := x.2.1
private def span (x : Slot) : ℕ := x.2.2.1
private def own (x : Slot) : ℕ := x.2.2.2.1
private def fee (x : Slot) : ℕ := x.2.2.2.2.1
private def prior (x : Slot) : ℕ := x.2.2.2.2.2

-- The cost of a job `(p, r, d, w)` is `w (s + L - d)`, with truncated subtraction.
private def charged (q : ℕ × ℕ × ℕ × ℕ) (x : Slot) : Bool :=
  (decide (beg x + span x ≤ q.2.2.1) && decide (fee x = 0)) ||
    (decide (q.2.2.1 < beg x + span x) &&
      decide (fee x + q.2.2.2 * q.2.2.1 = q.2.2.2 * (beg x + span x)))

private def jobOk (q : ℕ × ℕ × ℕ × ℕ) (x : Slot) : Bool :=
  decide (0 < q.1) && decide (own x = q.1) && decide (q.1 ≤ span x) &&
    decide (q.2.1 ≤ beg x) && charged q x

-- Slots of one batch agree, and a batch with a smaller index ends before a larger one starts.
private def pairOk (x y : Slot) : Bool :=
  (!decide (bat x = bat y) || (decide (beg x = beg y) && decide (span x = span y))) &&
    (!decide (bat x < bat y) || decide (beg x + span x ≤ beg y))

-- Some job of the batch of `x` has the batch length as its processing time.
private def attains (x y : Slot) : Bool := decide (bat y = bat x) && decide (own y = span x)

-- Real slots have positive batch length; the slot of length `0` closes the chain.
private def finale : Slot := (0, 0, 0, 0, 0, 0)

private def next (K : ℕ) (x y : Slot) : Bool :=
  (decide (span y = 0) && decide (prior x + fee x ≤ K)) || decide (prior x + fee x = prior y)

private def verdict (i : Inst) (xs : List Slot) : Bool :=
  (decide (i.1.length = xs.length) && (i.1.zip xs).all fun q => jobOk q.1 q.2) &&
    (xs.isEmpty || (decide (prior (xs.headD finale) = 0) &&
      (decide (xs.length = (xs.tail ++ [finale]).length) &&
        (xs.zip (xs.tail ++ [finale])).all fun q => next i.2 q.1 q.2))) &&
    (xs.all fun x => xs.all (pairOk x)) && xs.all fun x => xs.any (attains x)

private theorem zip_all_iff {α β : Type} (P : α → β → Bool) {l₁ : List α} {l₂ : List β}
    (h : l₁.length = l₂.length) :
    ((l₁.zip l₂).all fun q => P q.1 q.2) = true ↔
      ∀ m (h₁ : m < l₁.length) (h₂ : m < l₂.length), P l₁[m] l₂[m] = true := by
  have key := List.forall₂_iff_get (R := fun a b => P a b = true) (l₁ := l₁) (l₂ := l₂)
  rw [List.forall₂_iff_zip] at key
  rw [List.all_eq_true]
  constructor
  · intro hz m h₁ h₂
    have := (key.mp ⟨h, fun hab => hz _ hab⟩).2 m h₁ h₂
    simp only [List.get_eq_getElem] at this
    exact this
  · rintro hm ⟨a, b⟩ hq
    exact (key.mpr ⟨h, fun m h₁ h₂ => by simp only [List.get_eq_getElem]; exact hm m h₁ h₂⟩).2 hq

private theorem charged_iff (q : ℕ × ℕ × ℕ × ℕ) (x : Slot) :
    charged q x = true ↔ fee x = q.2.2.2 * (beg x + span x - q.2.2.1) := by
  simp only [charged, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro (⟨hle, h0⟩ | ⟨hlt, he⟩)
    · rw [h0, Nat.sub_eq_zero_of_le hle, Nat.mul_zero]
    · rw [Nat.mul_sub, ← he, Nat.add_sub_cancel]
  · intro hf
    by_cases hd : q.2.2.1 < beg x + span x
    · right
      refine ⟨hd, ?_⟩
      rw [hf, ← Nat.mul_add, Nat.sub_add_cancel hd.le]
    · left
      exact ⟨not_lt.mp hd, by rw [hf, Nat.sub_eq_zero_of_le (not_lt.mp hd), Nat.mul_zero]⟩

private theorem jobOk_iff (q : ℕ × ℕ × ℕ × ℕ) (x : Slot) :
    jobOk q x = true ↔ 0 < q.1 ∧ own x = q.1 ∧ q.1 ≤ span x ∧ q.2.1 ≤ beg x ∧
      fee x = q.2.2.2 * (beg x + span x - q.2.2.1) := by
  rw [← charged_iff]
  simp only [jobOk, Bool.and_eq_true, decide_eq_true_eq, and_assoc]

private theorem getElem_tail_finale (xs : List Slot) {m : ℕ}
    (h : m < (xs.tail ++ [finale]).length) :
    (xs.tail ++ [finale])[m] = if h' : m + 1 < xs.length then xs[m + 1] else finale := by
  simp only [List.length_append, List.length_tail, List.length_singleton] at h
  split_ifs with h'
  · rw [List.getElem_append_left (by simp only [List.length_tail]; omega), List.getElem_tail]
  · rw [List.getElem_append_right (by simp only [List.length_tail]; omega)]
    simp only [List.length_tail, List.getElem_singleton]

private theorem sum_lt_succ {n : ℕ} (f : Fin n → ℕ) (m : ℕ) (hm : m < n) :
    ∑ u ∈ Finset.univ.filter (fun u : Fin n => (u : ℕ) < m + 1), f u =
      ∑ u ∈ Finset.univ.filter (fun u : Fin n => (u : ℕ) < m), f u + f ⟨m, hm⟩ := by
  have he : Finset.univ.filter (fun u : Fin n => (u : ℕ) < m + 1) =
      insert ⟨m, hm⟩ (Finset.univ.filter fun u : Fin n => (u : ℕ) < m) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [he, Finset.sum_insert (by simp), add_comm]

private theorem sum_univ_eq {n : ℕ} (f : Fin n → ℕ) (hn : 0 < n) :
    ∑ u, f u = ∑ u ∈ Finset.univ.filter (fun u : Fin n => (u : ℕ) < n - 1), f u +
      f ⟨n - 1, by omega⟩ := by
  rw [← sum_lt_succ f (n - 1) (by omega)]
  refine (Finset.sum_subset (Finset.subset_univ _) fun u _ hu => ?_).symm
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
  omega

private theorem verdict_sound (i : Inst) (s : Job i → Slot)
    (h : verdict i (List.ofFn s) = true) :
    WellFormed i ∧ UnboundedParallelBatchingReleaseWeightedTardinessFeasible i := by
  simp only [verdict, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨hlen, hjobs⟩, hchain⟩, hpairs⟩, hwits⟩ := h
  have hn : i.1.length = (List.ofFn s).length := List.length_ofFn.symm
  have hjob (j : Job i) : 0 < proc i j ∧ own (s j) = proc i j ∧ proc i j ≤ span (s j) ∧
      release i j ≤ beg (s j) ∧
        fee (s j) = weight i j * (beg (s j) + span (s j) - dueDate i j) := by
    have := (zip_all_iff (fun q x => jobOk q x) hn).mp hjobs (j : ℕ) j.isLt (by simp)
    simp only [List.getElem_ofFn] at this
    exact (jobOk_iff _ _).mp this
  have hfee (j : Job i) :
      fee (s j) = weight i j * (beg (s j) + span (s j) - dueDate i j) := (hjob j).2.2.2.2
  -- The chain of running totals bounds the total cost.
  have htotal : ∑ j, fee (s j) ≤ i.2 := by
    rcases Nat.eq_zero_or_pos i.1.length with h0 | hpos
    · have : (Finset.univ : Finset (Job i)) = ∅ :=
        Finset.univ_eq_empty_iff.mpr ⟨fun j => by have := j.isLt; omega⟩
      simp [this]
    have hne : (List.ofFn s).isEmpty = false :=
      Bool.eq_false_iff.mpr fun hx => by
        rw [List.isEmpty_iff, List.ofFn_eq_nil_iff] at hx
        omega
    simp only [hne, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hchain
    obtain ⟨hhead, hl2, hz⟩ := hchain
    have hzi := (zip_all_iff (fun x y => next i.2 x y) hl2).mp hz
    have hhead' : prior (s ⟨0, hpos⟩) = 0 := by
      have he : (List.ofFn s).headD finale = s ⟨0, hpos⟩ := by
        rw [List.headD_eq_head?_getD, List.head?_eq_getElem?,
          List.getElem?_eq_getElem (by simpa using hpos)]
        simp
      rwa [he] at hhead
    have hstep (m : ℕ) (hm : m < i.1.length) :
        next i.2 (s ⟨m, hm⟩) (if h' : m + 1 < i.1.length then s ⟨m + 1, h'⟩ else finale) =
          true := by
      have := hzi m (by simpa using hm) (by simp; omega)
      rw [getElem_tail_finale] at this
      simpa [List.getElem_ofFn] using this
    have hpre (m : ℕ) (hm : m < i.1.length) :
        prior (s ⟨m, hm⟩) = ∑ u ∈ Finset.univ.filter (fun u : Job i => (u : ℕ) < m), fee (s u) := by
      induction m with
      | zero =>
        rw [hhead']
        refine (Finset.sum_eq_zero fun u hu => ?_).symm
        simp at hu
      | succ m ih =>
        have hm' : m < i.1.length := Nat.lt_of_succ_lt hm
        have hs := hstep m hm'
        simp only [hm, dite_true, next, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hs
        have hpos' : 0 < span (s ⟨m + 1, hm⟩) := (hjob _).1.trans_le (hjob _).2.2.1
        rcases hs with ⟨h0, -⟩ | he
        · omega
        · rw [← he, ih hm', sum_lt_succ _ m hm']
    have hlast := hstep (i.1.length - 1) (by omega)
    have hnl : ¬ (i.1.length - 1 + 1 < i.1.length) := by omega
    have hf0 : span finale = 0 := rfl
    have hp0 : prior finale = 0 := rfl
    simp only [hnl, dite_false, next, hf0, hp0, decide_true, Bool.true_and, Bool.or_eq_true,
      decide_eq_true_eq] at hlast
    rw [sum_univ_eq _ hpos, ← hpre]
    rcases hlast with h | h <;> omega
  -- Batch data from the slots.
  have hsame (j k : Job i) (he : bat (s j) = bat (s k)) :
      beg (s j) = beg (s k) ∧ span (s j) = span (s k) := by
    have := List.all_eq_true.mp (List.all_eq_true.mp hpairs _ (List.mem_ofFn.mpr ⟨j, rfl⟩)) _
      (List.mem_ofFn.mpr ⟨k, rfl⟩)
    simp only [pairOk, he, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, decide_eq_true_eq, not_true_eq_false, false_or] at this
    exact this.1
  have hord (j k : Job i) (hlt : bat (s j) < bat (s k)) : beg (s j) + span (s j) ≤ beg (s k) := by
    have := List.all_eq_true.mp (List.all_eq_true.mp hpairs _ (List.mem_ofFn.mpr ⟨j, rfl⟩)) _
      (List.mem_ofFn.mpr ⟨k, rfl⟩)
    simp only [pairOk, hlt, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, decide_eq_true_eq, not_true_eq_false, false_or] at this
    exact this.2
  have hwit (j : Job i) : ∃ k, bat (s k) = bat (s j) ∧ proc i k = span (s j) := by
    obtain ⟨y, hy, ha⟩ :=
      List.any_eq_true.mp (List.all_eq_true.mp hwits _ (List.mem_ofFn.mpr ⟨j, rfl⟩))
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hy
    simp only [attains, Bool.and_eq_true, decide_eq_true_eq] at ha
    exact ⟨k, ha.1, (hjob k).2.1 ▸ ha.2⟩
  obtain ⟨S, hseq, hS⟩ := exists_isBatchSequence_of_slots (p := proc i) (b := fun j => bat (s j))
    (s := fun j => beg (s j)) (L := fun j => span (s j)) hsame hord (fun j => (hjob j).2.2.1) hwit
  refine ⟨fun x hx => ?_, fun j => bat (s j), S, hseq, fun j => (hS j).1 ▸ (hjob j).2.2.2.1, ?_⟩
  · obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hx
    exact (hjob j).1
  · calc ∑ j, weight i j * (completion (proc i) (fun j => bat (s j)) S j - dueDate i j)
        = ∑ j, fee (s j) := Finset.sum_congr rfl fun j _ => by rw [(hS j).2, hfee]
      _ ≤ i.2 := htotal

private theorem verdict_complete {i : Inst} (hw : WellFormed i)
    (hf : UnboundedParallelBatchingReleaseWeightedTardinessFeasible i) :
    ∃ s : Job i → Slot, verdict i (List.ofFn s) = true ∧
      ∀ j, bat (s j) ≤ i.1.length + i.2 + ∑ k, (release i k + proc i k) ∧
        beg (s j) ≤ i.1.length + i.2 + ∑ k, (release i k + proc i k) ∧
        span (s j) ≤ i.1.length + i.2 + ∑ k, (release i k + proc i k) ∧
        own (s j) ≤ i.1.length + i.2 + ∑ k, (release i k + proc i k) ∧
        fee (s j) ≤ i.1.length + i.2 + ∑ k, (release i k + proc i k) ∧
        prior (s j) ≤ i.1.length + i.2 + ∑ k, (release i k + proc i k) := by
  obtain ⟨B, S, hseq, hrel, hsum⟩ := hf
  obtain ⟨B', S', hseq', hrel', hlt, hbound, hcomp⟩ :=
    exists_isBatchSequence_small (p := proc i) (r := release i) hseq hrel
  let L : Job i → ℕ := fun j => batchLength (proc i) B' (B' j)
  let c : Job i → ℕ := fun j => weight i j * (S' (B' j) + L j - dueDate i j)
  let pre : Job i → ℕ := fun j =>
    ∑ u ∈ Finset.univ.filter (fun u : Job i => (u : ℕ) < (j : ℕ)), c u
  let s : Job i → Slot := fun j => (B' j, S' (B' j), L j, proc i j, c j, pre j)
  have hcsum : ∑ j, c j ≤ i.2 := by
    refine le_trans (Finset.sum_le_sum fun j _ => Nat.mul_le_mul_left _
      (Nat.sub_le_sub_right (hcomp j) _)) hsum
  have hc (j : Job i) : c j ≤ i.2 :=
    (Finset.single_le_sum (fun k _ => Nat.zero_le (c k)) (Finset.mem_univ j)).trans hcsum
  have hpre (j : Job i) : pre j ≤ i.2 :=
    (Finset.sum_le_sum_of_subset (Finset.subset_univ _)).trans hcsum
  have hsumrp (j : Job i) : release i j + proc i j ≤ ∑ k, (release i k + proc i k) :=
    Finset.single_le_sum (f := fun k => release i k + proc i k) (fun k _ => Nat.zero_le _)
      (Finset.mem_univ j)
  have hspec := le_batchLength_and_exists_eq (proc i) B'
  have hL (j : Job i) : L j ≤ ∑ k, (release i k + proc i k) := by
    obtain ⟨k, -, he⟩ := (hspec j).2
    change batchLength (proc i) B' (B' j) ≤ _
    rw [← he]
    exact (Nat.le_add_left _ _).trans (hsumrp k)
  refine ⟨s, ?_, fun j => ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  rotate_left
  · exact ((hlt j).le.trans (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _)
  · exact (hbound j).trans (Nat.le_add_left _ _)
  · exact (hL j).trans (Nat.le_add_left _ _)
  · exact ((Nat.le_add_left _ _).trans (hsumrp j)).trans (Nat.le_add_left _ _)
  · exact (hc j).trans ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _))
  · exact (hpre j).trans ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _))
  simp only [verdict, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.length_ofFn]
  refine ⟨⟨⟨⟨trivial, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · refine (zip_all_iff (fun q x => jobOk q x) (by simp)).mpr fun m hm _ => ?_
    simp only [List.getElem_ofFn]
    have hb := (hspec ⟨m, hm⟩).1
    have hr := hrel' ⟨m, hm⟩
    simp only [proc, release, List.get_eq_getElem] at hb hr
    refine (jobOk_iff _ _).mpr ⟨hw _ (List.getElem_mem hm), rfl, hb, hr, rfl⟩
  · rcases Nat.eq_zero_or_pos i.1.length with h0 | hpos
    · left
      simp only [List.isEmpty_iff, List.ofFn_eq_nil_iff]
      exact h0
    right
    have he : (List.ofFn s).headD finale = s ⟨0, hpos⟩ := by
      rw [List.headD_eq_head?_getD, List.head?_eq_getElem?,
        List.getElem?_eq_getElem (by simpa using hpos)]
      simp
    refine ⟨by
        rw [he]
        change ∑ u ∈ Finset.univ.filter (fun u : Job i => (u : ℕ) < 0), c u = 0
        exact Finset.sum_eq_zero fun u hu => by simp at hu, by simp; omega, ?_⟩
    refine (zip_all_iff (fun x y => next i.2 x y) (by simp; omega)).mpr fun m hm _ => ?_
    rw [getElem_tail_finale]
    simp only [List.length_ofFn] at hm
    simp only [List.getElem_ofFn, List.length_ofFn]
    split_ifs with h'
    · simp only [next, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      right
      change (∑ u ∈ Finset.univ.filter (fun u : Job i => (u : ℕ) < m), c u) + c ⟨m, hm⟩ =
        ∑ u ∈ Finset.univ.filter (fun u : Job i => (u : ℕ) < m + 1), c u
      exact (sum_lt_succ c m hm).symm
    · have hm1 : m = i.1.length - 1 := by omega
      have hlast : prior (s ⟨m, hm⟩) + fee (s ⟨m, hm⟩) ≤ i.2 := by
        subst hm1
        exact (sum_univ_eq c hpos).symm.trans_le hcsum
      have hf0 : span finale = 0 := rfl
      simp only [next, hf0, decide_true, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq]
      exact Or.inl hlast
  · rw [List.all_eq_true]
    intro x hx
    rw [List.all_eq_true]
    intro y hy
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hy
    have hsame' (he : bat (s j) = bat (s k)) : beg (s j) = beg (s k) ∧ span (s j) = span (s k) :=
      ⟨congrArg S' (he : B' j = B' k), congrArg (batchLength (proc i) B') (he : B' j = B' k)⟩
    have hord' (h : bat (s j) < bat (s k)) : beg (s j) + span (s j) ≤ beg (s k) := hseq' j k h
    simp only [pairOk, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, decide_eq_true_eq]
    exact ⟨(Classical.em _).elim (fun h => Or.inr (hsame' h)) Or.inl,
      (Classical.em _).elim (fun h => Or.inr (hord' h)) Or.inl⟩
  · rw [List.all_eq_true]
    intro x hx
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
    obtain ⟨k, hk, he⟩ := (hspec j).2
    exact List.any_eq_true.mpr ⟨s k, List.mem_ofFn.mpr ⟨k, rfl⟩, by
      simp only [attains, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hk, he⟩⟩

/-! ### The verifier on bit strings -/

-- The `k`-th field of a framed tuple of naturals, and the last field after `k` frames.
private def fieldAt (k : ℕ) (p : List Bool) : ℕ := decodeNat (firstFrame (afterFrame^[k] p))
private def lastAt (k : ℕ) (p : List Bool) : ℕ := decodeNat (afterFrame^[k] p)

private def jobOf (p : List Bool) : ℕ × ℕ × ℕ × ℕ :=
  (fieldAt 0 p, fieldAt 1 p, fieldAt 2 p, lastAt 3 p)

private def slotOf (p : List Bool) : Slot :=
  (fieldAt 0 p, fieldAt 1 p, fieldAt 2 p, fieldAt 3 p, fieldAt 4 p, lastAt 5 p)

private theorem jobOf_of_decode {p : List Bool} {q : ℕ × ℕ × ℕ × ℕ} (h : bitDecode p = some q) :
    jobOf p = q := by
  obtain ⟨a, b, c, d⟩ := q
  obtain ⟨e₀, h₁⟩ := decode_pair_fields h
  obtain ⟨e₁, h₂⟩ := decode_pair_fields h₁
  obtain ⟨e₂, h₃⟩ := decode_pair_fields h₂
  change (decodeNat (firstFrame p), decodeNat (firstFrame (afterFrame p)),
    decodeNat (firstFrame (afterFrame (afterFrame p))),
    decodeNat (afterFrame (afterFrame (afterFrame p)))) = _
  rw [decodeNat_eq_of_decode e₀, decodeNat_eq_of_decode e₁, decodeNat_eq_of_decode e₂,
    decodeNat_eq_of_decode h₃]

private theorem slotOf_of_decode {p : List Bool} {x : Slot} (h : bitDecode p = some x) :
    slotOf p = x := by
  obtain ⟨a, b, c, d, e, f⟩ := x
  obtain ⟨e₀, h₁⟩ := decode_pair_fields h
  obtain ⟨e₁, h₂⟩ := decode_pair_fields h₁
  obtain ⟨e₂, h₃⟩ := decode_pair_fields h₂
  obtain ⟨e₃, h₄⟩ := decode_pair_fields h₃
  obtain ⟨e₄, h₅⟩ := decode_pair_fields h₄
  change (decodeNat (firstFrame p), decodeNat (firstFrame (afterFrame p)),
    decodeNat (firstFrame (afterFrame (afterFrame p))),
    decodeNat (firstFrame (afterFrame (afterFrame (afterFrame p)))),
    decodeNat (firstFrame (afterFrame (afterFrame (afterFrame (afterFrame p))))),
    decodeNat (afterFrame (afterFrame (afterFrame (afterFrame (afterFrame p)))))) = _
  rw [decodeNat_eq_of_decode e₀, decodeNat_eq_of_decode e₁, decodeNat_eq_of_decode e₂,
    decodeNat_eq_of_decode e₃, decodeNat_eq_of_decode e₄, decodeNat_eq_of_decode h₅]

-- Each task frame against the slot frame at the same position.
private def jobLoop (x w : List Bool) : Bool :=
  all2 (fun _ a b => jobOk (jobOf a) (slotOf b)) [] (firstFrame x) w

-- No slot frame, or a chain of totals from `0`, each slot against the one after it.
private def chainLoop (x w : List Bool) : Bool :=
  allF (fun _ _ => false) [] w ||
    (decide (prior (slotOf (firstFrame w)) = 0) &&
      all2 (fun k a b => next (decodeNat k) (slotOf a) (slotOf b)) (afterFrame x) w
        (afterFrame w ++ delimit (bitEncode finale)))

private def pairLoop (w : List Bool) : Bool :=
  allF (fun ws a => allF (fun p q => pairOk (slotOf p) (slotOf q)) a ws) w w

private def witnessLoop (w : List Bool) : Bool :=
  allF (fun ws a => anyF (fun p q => attains (slotOf p) (slotOf q)) a ws) w w

private def rawCheck (x w : List Bool) : Bool :=
  jobLoop x w && chainLoop x w && pairLoop w && witnessLoop w

private theorem rawCheck_eq {x w : List Bool} {i : Inst} {xs : List Slot}
    (hx : bitDecode x = some i) (hw : bitDecode w = some xs) : rawCheck x w = verdict i xs := by
  obtain ⟨hj, hk⟩ := decode_pair_fields hx
  have hK : decodeNat (afterFrame x) = i.2 := decodeNat_eq_of_decode hk
  have hfin : slotOf (bitEncode finale) = finale := slotOf_of_decode (bitDecode_bitEncode finale)
  have hall : (xs.all fun _ => false) = xs.isEmpty := by cases xs <;> rfl
  unfold rawCheck jobLoop chainLoop pairLoop witnessLoop verdict
  rw [all2_decode (Q := jobOk) hj hw fun a b q y ha hb => by
      rw [jobOf_of_decode ha, slotOf_of_decode hb],
    allF_decode (Q := fun _ => false) hw fun _ _ _ => rfl, hall,
    allF_decode (P := fun ws a => allF (fun p q => pairOk (slotOf p) (slotOf q)) a ws)
      (Q := fun x => xs.all (pairOk x)) hw fun p a hp =>
        allF_decode (P := fun p q => pairOk (slotOf p) (slotOf q)) hw fun q b hq => by
          rw [slotOf_of_decode hp, slotOf_of_decode hq],
    allF_decode (P := fun ws a => anyF (fun p q => attains (slotOf p) (slotOf q)) a ws)
      (Q := fun x => xs.any (attains x)) hw fun p a hp =>
        anyF_decode (P := fun p q => attains (slotOf p) (slotOf q)) hw fun q b hq => by
          rw [slotOf_of_decode hp, slotOf_of_decode hq]]
  obtain ⟨bs, hbs, hbf⟩ := blocks_of_decode hw
  cases hbf with
  | nil => simp
  | cons hb₀ hbf' =>
    rename_i b₀ x₀ bs' xs'
    have hx₀ : slotOf b₀ = x₀ := slotOf_of_decode hb₀
    have hm' : bs'.map slotOf = xs' := by
      rw [← List.forall₂_eq_eq_eq, List.forall₂_map_left_iff]
      exact hbf'.imp fun _ _ hb => slotOf_of_decode hb
    have hw₁ : firstFrame w = b₀ := by
      rw [hbs, List.map_cons, List.flatten_cons, firstFrame_delimit]
    have hw₂ : afterFrame w ++ delimit (bitEncode finale) =
        ((bs' ++ [bitEncode finale]).map delimit).flatten := by
      rw [hbs, List.map_cons, List.flatten_cons, afterFrame_delimit]
      simp
    have hw₃ : w = ((b₀ :: bs').map delimit).flatten := hbs
    rw [hw₁, hw₂, hw₃, all2_frames, hx₀, hK]
    have hz : (((b₀ :: bs').zip (bs' ++ [bitEncode finale])).all fun p =>
        next i.2 (slotOf p.1) (slotOf p.2)) =
        (((x₀ :: xs').zip (xs' ++ [finale])).all fun q => next i.2 q.1 q.2) := by
      have e₁ : x₀ :: xs' = (b₀ :: bs').map slotOf := by rw [List.map_cons, hx₀, hm']
      have e₂ : xs' ++ [finale] = (bs' ++ [bitEncode finale]).map slotOf := by
        rw [List.map_append, hm', List.map_cons, List.map_nil, hfin]
      rw [e₁, e₂, List.zip_map, List.all_map]
      rfl
    simp only [List.isEmpty_cons, Bool.false_or, List.headD_cons, List.tail_cons, hz,
      List.length_cons, List.length_append, List.length_nil, Nat.zero_add, decide_true,
      Bool.true_and]
    rfl

-- Both halves of an instance-certificate pair decode.
private def decodes (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := Inst) q.1).isSome && (bitDecode (α := List Slot) q.2).isSome

private def accepts (q : List Bool × List Bool) : Bool := decodes q && rawCheck q.1 q.2

open Cslib.Complexity

-- The string after the first `k` frames of a polynomial-time string, and the frame that follows.
private theorem polyIter (k : ℕ) {g : List Bool → List Bool} (hg : IsPolyTime g) :
    IsPolyTime (fun s => afterFrame^[k] (g s)) ∧
      IsPolyTime fun s => firstFrame (afterFrame^[k] (g s)) := by
  induction k with
  | zero => exact ⟨hg, hg.comp polyFirstFrame⟩
  | succ k ih =>
    have h : IsPolyTime fun s => afterFrame^[k + 1] (g s) := by
      convert ih.1.comp polyAfterFrame using 2 with s
      exact Function.iterate_succ_apply' afterFrame k (g s)
    exact ⟨h, h.comp polyFirstFrame⟩

private theorem polyRawCheck {x w : List Bool → List Bool} (hx : IsPolyTime x)
    (hw : IsPolyTime w) : IsPolyTime fun s => rawCheck (x s) (w s) := by
  have hA : IsPolyTime fun s => firstFrame (afterFrame s) := polyAfterFrame.comp polyFirstFrame
  have hB : IsPolyTime fun s => afterFrame (afterFrame s) := polyAfterFrame.comp polyAfterFrame
  have hZ := polyConst []
  have hd (n : ℕ) : decodeNat (encodeNat n) = n := decode_encodeNat n
  have h0 : decodeNat ([] : List Bool) = 0 := rfl
  -- One task frame (left of the step) against one slot frame (right of the step).
  have jobTest : IsPolyTime fun s =>
      jobOk (jobOf (firstFrame (afterFrame s))) (slotOf (afterFrame (afterFrame s))) := by
    have h := combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
      (polyNatLt hZ (polyIter 0 hA).2) (polyNatEq (polyIter 3 hB).2 (polyIter 0 hA).2))
      (polyNotB (polyNatLt (polyIter 2 hB).2 (polyIter 0 hA).2)))
      (polyNotB (polyNatLt (polyIter 1 hB).2 (polyIter 1 hA).2)))
      (combine Bool.or
        (combine Bool.and (polyNotB (polyNatLt (polyIter 2 hA).2
          (polyEncodeAdd (polyIter 1 hB).2 (polyIter 2 hB).2))) (polyNatEq (polyIter 4 hB).2 hZ))
        (combine Bool.and (polyNatLt (polyIter 2 hA).2
          (polyEncodeAdd (polyIter 1 hB).2 (polyIter 2 hB).2))
          (polyAddEq (polyIter 4 hB).2 (polyEncodeMul (polyIter 3 hA).1 (polyIter 2 hA).2)
            (polyEncodeMul (polyIter 3 hA).1
              (polyEncodeAdd (polyIter 1 hB).2 (polyIter 2 hB).2)))))
    convert h using 2 with s
    simp only [jobOk, charged, jobOf, slotOf, fieldAt, lastAt, beg, span, own, fee, hd, h0,
      ← decide_not, Nat.not_lt]
    rfl
  have nextTest : IsPolyTime fun s =>
      next (decodeNat (firstFrame s)) (slotOf (firstFrame (afterFrame s)))
        (slotOf (afterFrame (afterFrame s))) := by
    have h := combine Bool.or
      (combine Bool.and (polyNatEq (polyIter 2 hB).2 hZ)
        (polyNotB (polyNatLt polyFirstFrame (polyEncodeAdd (polyIter 5 hA).1 (polyIter 4 hA).2))))
      (polyAddEq (polyIter 5 hA).1 (polyIter 4 hA).2 (polyIter 5 hB).1)
    convert h using 2 with s
    simp only [next, slotOf, fieldAt, lastAt, span, prior, fee, hd, h0, ← decide_not, Nat.not_lt]
    rfl
  have pairTest : IsPolyTime fun s => pairOk (slotOf (firstFrame s)) (slotOf (afterFrame s)) := by
    have hX := polyFirstFrame
    have hY := polyAfterFrame
    have h := combine Bool.and
      (combine Bool.or (polyNotB (polyNatEq (polyIter 0 hX).2 (polyIter 0 hY).2))
        (combine Bool.and (polyNatEq (polyIter 1 hX).2 (polyIter 1 hY).2)
          (polyNatEq (polyIter 2 hX).2 (polyIter 2 hY).2)))
      (combine Bool.or (polyNotB (polyNatLt (polyIter 0 hX).2 (polyIter 0 hY).2))
        (polyNotB (polyNatLt (polyIter 1 hY).2
          (polyEncodeAdd (polyIter 1 hX).2 (polyIter 2 hX).2))))
    convert h using 2 with s
    simp only [pairOk, slotOf, fieldAt, bat, beg, span, hd, ← Nat.not_lt, decide_not]
    rfl
  have witTest : IsPolyTime fun s => attains (slotOf (firstFrame s)) (slotOf (afterFrame s)) := by
    have h := combine Bool.and
      (polyNatEq (polyIter 0 polyAfterFrame).2 (polyIter 0 polyFirstFrame).2)
      (polyNatEq (polyIter 3 polyAfterFrame).2 (polyIter 2 polyFirstFrame).2)
    convert h using 2 with s
    simp only [attains, slotOf, fieldAt, bat, own, span]
    rfl
  have firstTest : IsPolyTime fun s => decide (prior (slotOf (firstFrame (w s))) = 0) := by
    have h := polyNatEq (polyIter 5 (hw.comp polyFirstFrame)).1 hZ
    convert h using 2 with s
    simp only [slotOf, lastAt, prior, h0]
    rfl
  have loops := combine Bool.and (combine Bool.and (combine Bool.and
    (polyAll2 (P := fun _ a b => jobOk (jobOf a) (slotOf b)) jobTest hZ (hx.comp polyFirstFrame) hw)
    (combine Bool.or (polyAllF (P := fun _ _ => false) (by simpa using polyNatLt hZ hZ) hZ hw)
      (combine Bool.and firstTest
        (polyAll2 (P := fun k a b => next (decodeNat k) (slotOf a) (slotOf b)) nextTest
          (hx.comp polyAfterFrame) hw
          (StreamScan.polyAppend (hw.comp polyAfterFrame)
            (polyConst (delimit (bitEncode finale))))))))
    (polyAllF (P := fun ws a => allF (fun p q => pairOk (slotOf p) (slotOf q)) a ws)
      (polyAllF pairTest polyAfterFrame polyFirstFrame) hw hw))
    (polyAllF (P := fun ws a => anyF (fun p q => attains (slotOf p) (slotOf q)) a ws)
      (polyAnyF witTest polyAfterFrame polyFirstFrame) hw hw)
  exact loops

private theorem polyAccepts : IsPolyTime accepts := by
  have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have hfst := polyFirstFrame.comp hu
  have hsnd := polyAfterFrame.comp hu
  have hn := polyDecodable_nat
  have hjob : PolyDecodable (ℕ × ℕ × ℕ × ℕ) :=
    polyDecodable_prod hn (polyDecodable_prod hn (polyDecodable_prod hn hn))
  have hslot : PolyDecodable Slot := polyDecodable_prod hn (polyDecodable_prod hn
    (polyDecodable_prod hn (polyDecodable_prod hn (polyDecodable_prod hn hn))))
  have hsplit (q : List Bool × List Bool) :
      StreamScan.unframeBits (firstFrame (bitEncode q)) = q.1 ∧
        StreamScan.unframeBits (afterFrame (bitEncode q)) = q.2 := by
    rcases q with ⟨a, b⟩
    rw [show bitEncode (a, b) = delimit (bitEncode a) ++ bitEncode b from rfl, firstFrame_delimit,
      afterFrame_delimit, StreamScan.unframeBits_encode, StreamScan.unframeBits_encode]
    exact ⟨rfl, rfl⟩
  have pc : IsPolyTime fun q : List Bool × List Bool => (bitDecode (α := List Slot) q.2).isSome :=
    polyFromRaw ((polyDecodable_list hslot) _ hsnd) fun q => by
      simp only [Function.comp_apply, (hsplit q).2]
  have pr : IsPolyTime fun q : List Bool × List Bool => rawCheck q.1 q.2 :=
    polyFromRaw (polyRawCheck hfst hsnd) fun q => by
      simp only [Function.comp_apply, (hsplit q).1, (hsplit q).2]
  have pi : IsPolyTime fun q : List Bool × List Bool => (bitDecode (α := Inst) q.1).isSome :=
    polyFromRaw ((polyDecodable_prod (polyDecodable_list hjob) hn) _ hfst) fun q => by
      simp only [Function.comp_apply, (hsplit q).1]
  exact StreamScan.polyCombinePair (StreamScan.polyCombinePair pi pc) pr

/-! ### The size of the certificate -/

private theorem size_add_le (a b : ℕ) : (a + b).size ≤ a.size + b.size + 1 := by
  rw [Nat.size_le]
  have ha := Nat.lt_size_self a
  have hb := Nat.lt_size_self b
  have h₁ : 2 ^ a.size ≤ 2 ^ (a.size + b.size) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h₂ : 2 ^ b.size ≤ 2 ^ (a.size + b.size) := Nat.pow_le_pow_right (by norm_num) (by omega)
  calc a + b < 2 ^ a.size + 2 ^ b.size := Nat.add_lt_add ha hb
    _ ≤ 2 ^ (a.size + b.size) + 2 ^ (a.size + b.size) := Nat.add_le_add h₁ h₂
    _ = 2 ^ (a.size + b.size + 1) := by rw [Nat.pow_succ, Nat.mul_two]

private theorem size_sum_le {ι : Type} (t : Finset ι) (v : ι → ℕ) :
    (∑ k ∈ t, v k).size ≤ ∑ k ∈ t, ((v k).size + 1) := by
  induction t using Finset.cons_induction with
  | empty => simp
  | cons a t ha ih =>
    calc (∑ k ∈ Finset.cons a t ha, v k).size = (v a + ∑ k ∈ t, v k).size := by
          rw [Finset.sum_cons]
      _ ≤ (v a).size + (∑ k ∈ t, v k).size + 1 := size_add_le _ _
      _ ≤ ∑ k ∈ Finset.cons a t ha, ((v k).size + 1) := by
          rw [Finset.sum_cons]
          omega

-- A task block holds the processing time and the release date as its first two fields.
private theorem job_block_le {b : List Bool} {q : ℕ × ℕ × ℕ × ℕ} (h : bitDecode b = some q) :
    q.1.size + q.2.1.size ≤ b.length := by
  obtain ⟨p, r, d, w⟩ := q
  obtain ⟨b₁, rest, rfl, h₁, h₂⟩ := decoded_pair_parts h
  obtain ⟨b₂, rest', rfl, h₃, -⟩ := decoded_pair_parts h₂
  have e₁ := size_decodeNat_le b₁
  have e₂ := size_decodeNat_le b₂
  rw [decodeNat_eq_of_decode h₁] at e₁
  rw [decodeNat_eq_of_decode h₃] at e₂
  simp only [List.length_append, length_delimit]
  omega

private theorem size_jobs_le {x : List Bool} {i : Inst} (hx : bitDecode x = some i) :
    (∑ k : Job i, (release i k + proc i k)).size ≤ 3 * x.length := by
  obtain ⟨b₁, rest, hxe, h₁, -⟩ := decoded_pair_parts hx
  have hlen : b₁.length ≤ x.length := by
    rw [hxe]
    simp only [List.length_append, length_delimit]
    omega
  have hn : i.1.length ≤ x.length := decoded_fst_list_length_le hx
  have hsum := sum_le_of_decode (fun q : ℕ × ℕ × ℕ × ℕ => q.1.size + q.2.1.size)
    (fun b q hb => job_block_le hb) h₁
  have hl : (i.1.map fun q : ℕ × ℕ × ℕ × ℕ => q.1.size + q.2.1.size).sum =
      ∑ k : Job i, ((i.1.get k).1.size + (i.1.get k).2.1.size) := by
    rw [← List.sum_ofFn]
    congr 1
    conv_lhs => rw [← List.ofFn_get i.1, List.map_ofFn]
    rfl
  have h2 : ∑ k : Job i, ((i.1.get k).1.size + (i.1.get k).2.1.size + 2) =
      ∑ k : Job i, ((i.1.get k).1.size + (i.1.get k).2.1.size) + 2 * i.1.length := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      Nat.mul_comm]
  calc (∑ k : Job i, (release i k + proc i k)).size
      ≤ ∑ k : Job i, ((release i k + proc i k).size + 1) := size_sum_le _ _
    _ ≤ ∑ k : Job i, ((i.1.get k).1.size + (i.1.get k).2.1.size + 2) :=
        Finset.sum_le_sum fun k _ => by
          have := size_add_le (release i k) (proc i k)
          simp only [release, proc] at this ⊢
          omega
    _ = ∑ k : Job i, ((i.1.get k).1.size + (i.1.get k).2.1.size) + 2 * i.1.length := h2
    _ ≤ b₁.length + 2 * i.1.length := Nat.add_le_add_right (hl ▸ hsum) _
    _ ≤ 3 * x.length := by omega

private theorem length_slot_le {M : ℕ} (y : Slot)
    (h : ∀ v ∈ [bat y, beg y, span y, own y, fee y, prior y], v ≤ M) :
    (bitEncode y).length ≤ 11 * M.size + 5 := by
  have hs : ∀ v ∈ [bat y, beg y, span y, own y, fee y, prior y], v.size ≤ M.size :=
    fun v hv => Nat.size_le_size (h v hv)
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hs
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := hs
  change (delimit (bitEncode (bat y)) ++ (delimit (bitEncode (beg y)) ++
    (delimit (bitEncode (span y)) ++ (delimit (bitEncode (own y)) ++
      (delimit (bitEncode (fee y)) ++ bitEncode (prior y)))))).length ≤ _
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
  omega

private theorem certificate_short {x : List Bool} {i : Inst} (hx : bitDecode x = some i)
    (s : Job i → Slot)
    (hb : ∀ j, bat (s j) ≤ i.1.length + i.2 + ∑ k, (release i k + proc i k) ∧
      beg (s j) ≤ i.1.length + i.2 + ∑ k, (release i k + proc i k) ∧
      span (s j) ≤ i.1.length + i.2 + ∑ k, (release i k + proc i k) ∧
      own (s j) ≤ i.1.length + i.2 + ∑ k, (release i k + proc i k) ∧
      fee (s j) ≤ i.1.length + i.2 + ∑ k, (release i k + proc i k) ∧
      prior (s j) ≤ i.1.length + i.2 + ∑ k, (release i k + proc i k)) :
    (bitEncode (List.ofFn s)).length ≤ x.length * (110 * x.length + 77) := by
  have hn : i.1.length ≤ x.length := decoded_fst_list_length_le hx
  have hK : i.2.size ≤ x.length + 1 := by
    have he : decodeNat (afterFrame x) = i.2 := decodeNat_eq_of_decode (decode_pair_fields hx).2
    exact he ▸ (size_decodeNat_le _).trans (Nat.add_le_add_right (length_afterFrame_le x) 1)
  have hnn : i.1.length.size ≤ x.length := BoundedBinaryCursor.size_le_of_le hn
  have hM : (i.1.length + i.2 + ∑ k, (release i k + proc i k)).size ≤ 5 * x.length + 3 := by
    have h₁ := size_add_le (i.1.length + i.2) (∑ k, (release i k + proc i k))
    have h₂ := size_add_le i.1.length i.2
    have h₃ := size_jobs_le hx
    omega
  refine (length_encode_list_le _
    (11 * (i.1.length + i.2 + ∑ k, (release i k + proc i k)).size + 5) fun y hy => ?_).trans ?_
  · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hy
    obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := hb j
    refine length_slot_le _ fun v hv => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  · rw [List.length_ofFn]
    exact Nat.mul_le_mul hn (by omega)

/-- **UNBOUNDED PARALLEL-BATCHING WEIGHTED TARDINESS WITH RELEASE DATES (`1|p-batch;r_i|Σw_iT_i`)
belongs to NP.** A yes-instance has a polynomially bounded certificate checkable in polynomial
time. -/
public theorem unboundedParallelBatchingReleaseWeightedTardiness_mem_NP :
    unboundedParallelBatchingReleaseWeightedTardinessDec ∈ Cslib.Complexity.NP := by
  classical
  open Polynomial in
    refine ⟨X * (C 110 * X + C 77), accepts, polyAccepts, fun x => ?_⟩
  cases hx : bitDecode (α := Inst) x with
  | none => simp [unboundedParallelBatchingReleaseWeightedTardinessDec, hx, accepts, decodes]
  | some i =>
    simp only [unboundedParallelBatchingReleaseWeightedTardinessDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨s, hs, hb⟩ := verdict_complete hw hf
      refine ⟨bitEncode (List.ofFn s), by simpa using certificate_short hx s hb, ?_⟩
      simp [accepts, decodes, hx, rawCheck_eq hx (bitDecode_bitEncode (List.ofFn s)), hs]
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := List Slot) w with
      | none => simp [accepts, decodes, hw] at hv
      | some xs =>
        have hc : verdict i xs = true := by
          simpa [accepts, decodes, hx, hw, rawCheck_eq hx hw] using hv
        have hlen : xs.length = i.1.length := by
          simp only [verdict, Bool.and_eq_true, decide_eq_true_eq] at hc
          exact hc.1.1.1.1.symm
        obtain ⟨s, rfl⟩ : ∃ s : Job i → Slot, xs = List.ofFn s :=
          ⟨fun t => xs.get (Fin.cast hlen.symm t),
            List.ext_getElem (by simpa using hlen) fun _ _ _ => by simp⟩
        exact verdict_sound i s hc

end MetaMathlibExt.Complexity.NPComplete.UnboundedParallelBatchingReleaseWeightedTardiness
