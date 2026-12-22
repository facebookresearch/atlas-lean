/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.LongestRunSubsequence
public import CSLibExt.Algorithms.Lean.DynamicProgramming.LongestCommonSubsequence
public import Mathlib.Data.List.Destutter
public import Mathlib.Data.List.Permutation
public import Mathlib.Data.PNat.Basic

/-!
# Longest run subsequences of reference-guided contig bins

A source contig is divided into equal-width bins. A scaffold selects *positions* of bins,
not just their reference-contig labels: two bins can have the same best match. Reading the
selected labels and collapsing adjacent repeats gives the order of the reference contigs.
The consistency condition concerns this selected list, not the full list of best matches.

We use the string predicates and kernel from `CSLibExt.Bioinformatics.LongestRunSubsequence`.
The correspondence below lifts a run subsequence to a selection of its original bins and
identifies the length objective with the number of retained bases. A second decision procedure tries
all orders of the observed contigs and solves one longest common subsequence problem per order.
Its bound counts table and reconstruction transitions, not Turing-machine steps. No alignment or
statistical inference of best matches is assumed or performed.

Sources: Schrinner et al., *The Longest Run Subsequence Problem*, WABI 2020, §2, Problem 1;
Dondi and Sikora, *The Longest Run Subsequence Problem: Further Complexity Results*, CPM 2021,
§2, problem definition, example and Observation 6.
-/

@[expose] public section

set_option autoImplicit false

namespace Domains.Biology.ComputationalBiology.LongestRunSubsequenceScaffolding

open Cslib.Bioinformatics.LongestRunSubsequence

/-- A binned source contig has a common positive bin width, a number of bins (possibly zero),
and a best-matching reference contig for each bin, indexed from left to right starting at zero.
Source: Schrinner et al., WABI 2020, §2; the finite-index representation is used here. -/
structure ContigBinMap (Ref : Type*) where
  /-- Common number of bases per bin, positive as in the binning model of Schrinner et al., §2. -/
  binWidth : ℕ+
  /-- Number of source bins, as in the binning model of Schrinner et al., §2. -/
  binCount : ℕ
  /-- The assigned reference contig at each source-bin position (Schrinner et al., §2). -/
  bestMatch : Fin binCount → Ref

namespace ContigBinMap

variable {Ref : Type*} (m : ContigBinMap Ref)

/-- The string of best matches reads every bin once in source order.
Source: Schrinner et al., WABI 2020, §2 (the string of a binned contig). -/
def binSequence : List Ref := (List.finRange m.binCount).map m.bestMatch

/-- A scaffold is a sublist of source-bin positions whose selected best matches have at most one
maximal run of each reference contig. Source: Schrinner et al., WABI 2020, Problem 1;
the positional form is used here. -/
def IsScaffold (bins : List (Fin m.binCount)) : Prop :=
  bins.Sublist (List.finRange m.binCount) ∧ IsRunString (bins.map m.bestMatch)

/-- For decidable equality of reference contigs, replace each maximal constant block of the
listed bins' best matches by its label, in the given order. No validity of the list is required.
Source: Schrinner et al., WABI 2020, §2 (run representation); implemented here by destuttering. -/
def runOrder [DecidableEq Ref] (bins : List (Fin m.binCount)) : List Ref :=
  (bins.map m.bestMatch).destutter (· ≠ ·)

private theorem contiguous_cons {a : Ref} {s : List Ref} :
    OccurrencesContiguous (a :: s) ↔ OccurrencesContiguous s ∧
      ∀ l < s.length, s[l]? = some a → ∀ j < l, s[j]? = some a := by
  constructor
  · intro h
    constructor
    · intro l hl j hj i hi he
      exact h (l + 1) (by simpa using hl) (j + 1) (by omega) (i + 1) (by omega) he
    · intro l hl he j hj
      exact h (l + 1) (by simpa using hl) (j + 1) (by omega) 0 (by omega) he.symm
  · rintro ⟨ht, hf⟩ l hl j hj i hi he
    cases l with
    | zero => omega
    | succ l =>
      cases j with
      | zero => omega
      | succ j =>
        cases i with
        | zero => exact hf l (by simpa using hl) he.symm j (by omega)
        | succ i => exact ht l (by simpa using hl) j (by omega) i (by omega) he

private theorem contiguous_step (a b : Ref) (s : List Ref) :
    OccurrencesContiguous (a :: b :: s) ↔
      OccurrencesContiguous (b :: s) ∧ (a = b ∨ a ∉ b :: s) := by
  rw [contiguous_cons]
  constructor
  · rintro ⟨ht, hf⟩
    refine ⟨ht, or_iff_not_imp_left.mpr fun hab ha => hab ?_⟩
    obtain ⟨i, hi⟩ := List.get_of_mem ha
    have he : (b :: s)[i.val]? = some a := by
      rw [List.getElem?_eq_getElem i.isLt]
      exact congrArg some hi
    cases i with
    | mk i hlt =>
      cases i with
      | zero => exact (Option.some.inj he).symm
      | succ i => exact (Option.some.inj (hf (i + 1) hlt he 0 (by omega))).symm
  · rintro ⟨ht, hab | ha⟩
    · subst b
      refine ⟨ht, fun l hl he j hj => ?_⟩
      cases j with
      | zero => rfl
      | succ j => exact ht l hl (j + 1) hj 0 (by omega) he.symm
    · refine ⟨ht, fun l hl he _ _ => False.elim (ha ?_)⟩
      rw [List.getElem?_eq_getElem hl] at he
      exact (Option.some.inj he) ▸ List.getElem_mem hl

private theorem collapse_cons [DecidableEq Ref] (a b : Ref) (s : List Ref) :
    (a :: b :: s).destutter (· ≠ ·) =
      if a = b then (b :: s).destutter (· ≠ ·) else a :: (b :: s).destutter (· ≠ ·) := by
  by_cases h : a = b
  · subst b
    simp [List.destutter_cons']
  · simp [List.destutter_cons', h]

private theorem mem_collapse [DecidableEq Ref] (x : Ref) : ∀ s : List Ref,
    x ∈ s.destutter (· ≠ ·) ↔ x ∈ s
  | [] => Iff.rfl
  | [_] => Iff.rfl
  | a :: b :: s => by
    rw [collapse_cons]
    split_ifs with h
    · subst b
      rw [mem_collapse x (a :: s)]
      simp [List.mem_cons]
    · rw [List.mem_cons, mem_collapse x (b :: s)]
      exact List.mem_cons.symm

private theorem nodup_collapse_iff [DecidableEq Ref] : ∀ s : List Ref,
    (s.destutter (· ≠ ·)).Nodup ↔ OccurrencesContiguous s
  | [] => by simp [OccurrencesContiguous]
  | [a] => by
    simp only [List.destutter_singleton, List.nodup_cons, List.not_mem_nil, not_false_eq_true,
      List.nodup_nil, and_self, true_iff]
    intro l hl j hj
    simp at hl
    omega
  | a :: b :: s => by
    rw [collapse_cons, contiguous_step]
    split_ifs with h
    · simp [h, nodup_collapse_iff (b :: s)]
    · simp [h, List.nodup_cons, mem_collapse, nodup_collapse_iff (b :: s), and_comm]

/-- With decidable reference-contig equality, a bin list is a scaffold exactly if it is a
sublist of the bins in source order and its collapsed reference order has no repeated contig.
Derived here from the single-run condition in Schrinner et al., WABI 2020, Problem 1. -/
theorem isScaffold_iff_nodup_runOrder [DecidableEq Ref] (bins : List (Fin m.binCount)) :
    m.IsScaffold bins ↔ bins.Sublist (List.finRange m.binCount) ∧ (m.runOrder bins).Nodup := by
  rw [IsScaffold, runOrder, nodup_collapse_iff, isRunString_iff_occurrencesContiguous]

/-- A reference-label string is a run subsequence of the full bin sequence exactly if it is the
list of best matches of some scaffold of original bin positions. Derived here from the binned
contig model and Problem 1 of Schrinner et al., WABI 2020. -/
theorem isRunSubseq_iff_exists_scaffold (labels : List Ref) :
    IsRunSubseq labels m.binSequence ↔
      ∃ bins, m.IsScaffold bins ∧ bins.map m.bestMatch = labels := by
  constructor
  · rintro ⟨hsub, hr⟩
    obtain ⟨bins, hb, rfl⟩ := List.sublist_map_iff.mp hsub
    exact ⟨bins, ⟨hb, hr⟩, rfl⟩
  · rintro ⟨bins, ⟨hb, hr⟩, rfl⟩
    exact ⟨hb.map m.bestMatch, hr⟩

/-- The exact-length scaffolding question asks for a scaffold retaining `k` bins, with `k`
an integer. Source: Dondi and Sikora, CPM 2021, §2 (length exactly `k`); here the witness
is a list of original bin positions. -/
def CanRetain (k : ℤ) : Prop := ∃ bins, m.IsScaffold bins ∧ (bins.length : ℤ) = k

/-- At a natural target `k`, retaining exactly `k` bins is equivalent to a run subsequence of
length `k` in the full reference-label sequence. Derived here from Dondi and Sikora, CPM 2021,
§2, using the positional model of Schrinner et al., WABI 2020, §2. -/
theorem canRetain_natCast_iff (k : ℕ) :
    m.CanRetain k ↔ HasRunSubseqOfLength m.binSequence k := by
  constructor
  · rintro ⟨bins, hb, hk⟩
    exact ⟨_, (m.isRunSubseq_iff_exists_scaffold _).mpr ⟨bins, hb, rfl⟩,
      by simpa using (show bins.length = k by omega)⟩
  · rintro ⟨r, hr, hk⟩
    obtain ⟨bins, hb, rfl⟩ := (m.isRunSubseq_iff_exists_scaffold r).mp hr
    exact ⟨bins, hb, by simp only [List.length_map] at hk; omega⟩

/-- A scaffold is optimal when no scaffold retains more bases, counting `binWidth` bases per
retained bin. Source: Schrinner et al., WABI 2020, Problem 1 maximizes the number of bins;
the base-count objective for equal positive widths is used here. -/
def IsOptimal (bins : List (Fin m.binCount)) : Prop :=
  m.IsScaffold bins ∧ ∀ other, m.IsScaffold other →
    other.length * (m.binWidth : ℕ) ≤ bins.length * (m.binWidth : ℕ)

/-- A bin list is optimal for retained bases exactly if its positions are in source order
without repetition and its best matches form a longest run subsequence of the full bin sequence.
Derived here from Schrinner et al., WABI 2020, §2, Problem 1, using positive equal bin widths. -/
theorem isOptimal_iff_longest (bins : List (Fin m.binCount)) :
    m.IsOptimal bins ↔ bins.Sublist (List.finRange m.binCount) ∧
      IsLongestRunSubseq (bins.map m.bestMatch) m.binSequence := by
  constructor
  · rintro ⟨hb, hmax⟩
    refine ⟨hb.1, (m.isRunSubseq_iff_exists_scaffold _).mpr ⟨bins, hb, rfl⟩, ?_⟩
    intro r hr
    obtain ⟨other, ho, rfl⟩ := (m.isRunSubseq_iff_exists_scaffold r).mp hr
    simpa using (Nat.le_of_mul_le_mul_right (hmax other ho) m.binWidth.pos)
  · rintro ⟨hord, hr, hmax⟩
    refine ⟨⟨hord, hr.2⟩, fun other ho => Nat.mul_le_mul_right _ ?_⟩
    simpa using hmax _ ((m.isRunSubseq_iff_exists_scaffold _).mpr ⟨other, ho, rfl⟩)

private theorem collapse_duplicate [DecidableEq Ref] (a : Ref) (post : List Ref) :
    ∀ pre : List Ref, (pre ++ a :: a :: post).destutter (· ≠ ·) =
      (pre ++ a :: post).destutter (· ≠ ·)
  | [] => by simp [collapse_cons a a post]
  | x :: pre => by
    have ih := collapse_duplicate a post pre
    cases pre with
    | nil =>
      simp only [List.cons_append, List.nil_append] at ih ⊢
      rw [collapse_cons x a (a :: post), collapse_cons x a post, ih]
    | cons y pre =>
      simp only [List.cons_append] at ih ⊢
      rw [collapse_cons x y (pre ++ a :: a :: post), collapse_cons x y (pre ++ a :: post), ih]

/-- If inserting one more bin immediately after a retained bin preserves source order, and the
inserted bin matches the same reference contig, the original list of bins is not optimal.
Derived here from the equal-width objective and the run condition in Schrinner et al., WABI 2020,
§2, Problem 1: the additional bin extends the selected run. -/
theorem not_isOptimal_of_insertable_match (before after : List (Fin m.binCount))
    (i j : Fin m.binCount) (horder : (before ++ i :: j :: after).Sublist (List.finRange m.binCount))
    (hmatch : m.bestMatch i = m.bestMatch j) : ¬ m.IsOptimal (before ++ i :: after) := by
  classical
  intro h
  have hsame : m.runOrder (before ++ i :: j :: after) = m.runOrder (before ++ i :: after) := by
    simp only [runOrder, List.map_append, List.map_cons, ← hmatch, collapse_duplicate]
  have hmore : m.IsScaffold (before ++ i :: j :: after) := by
    apply (m.isScaffold_iff_nodup_runOrder _).mpr
    exact ⟨horder, hsame.symm ▸ ((m.isScaffold_iff_nodup_runOrder _).mp h.1).2⟩
  have hlen := Nat.le_of_mul_le_mul_right (h.2 _ hmore) m.binWidth.pos
  simp at hlen

/-- For decidable reference-contig equality and a natural target `k`, a label occurring in at
least `k` bins, or at least `k` different observed labels, suffices to retain exactly `k` bins.
If neither test holds, the original number of bins is strictly less than $k^2$.
Source: Dondi and Sikora, CPM 2021, §2, proof of Observation 6; lifted here to source bins. -/
theorem kernel_cases [DecidableEq Ref] (k : ℕ) :
    let s := m.binSequence
    let easy := (∃ a ∈ s, k ≤ s.count a) ∨ k ≤ s.toFinset.card
    (easy → m.CanRetain k) ∧ (¬ easy → m.binCount < k ^ 2) := by
  dsimp only
  constructor
  · intro h
    apply (m.canRetain_natCast_iff k).mpr
    rcases h with ⟨a, _, ha⟩ | hc
    · exact hasRunSubseqOfLength_of_le_count ha
    · exact hasRunSubseqOfLength_of_le_card_toFinset hc
  · intro h
    simp only [not_or, not_exists, not_and, not_le] at h
    simpa [binSequence] using length_lt_sq_of_count_lt h.1 h.2

/-- For decidable reference-contig equality and natural `k`, the label kernel has the same
answer as the positional scaffolding instance. Its sequence has at most $k^2$ entries and its
target is at most `k`. Source: Dondi and Sikora, CPM 2021, §2, Observation 6; equivalence to
the positional decision problem is derived here. These bounds do not measure running time. -/
theorem kernel_spec [DecidableEq Ref] (k : ℕ) :
    let p := lrsKernel m.binSequence k
    (m.CanRetain k ↔ HasRunSubseqOfLength p.1 p.2) ∧ p.1.length ≤ k ^ 2 ∧ p.2 ≤ k := by
  obtain ⟨heq, hsize⟩ := lrsKernel_spec m.binSequence k
  exact ⟨(m.canRetain_natCast_iff k).trans heq, hsize⟩

open Cslib.Algorithms.Lean

/-- With decidable reference-contig equality and natural target `k`, scan the source bins.
For each bin count equal best matches in all bins and in the remaining suffix.
The first count detects a frequent contig; a zero suffix count
marks the last bin for that contig. The test accepts if a contig occurs at least `k` times or
there are at least `k` observed contigs. One tick charges one comparison of reference labels.
Derived here from the two kernel tests in Dondi and Sikora, CPM 2021, §2, Observation 6. -/
def kernelTest [DecidableEq Ref] (k : ℕ) : TimeM ℕ Bool := do
  let (freq, distinct) ← scan (List.finRange m.binCount)
  pure (freq || decide (k ≤ distinct))
where
  tally (i : Fin m.binCount) : List (Fin m.binCount) → TimeM ℕ ℕ
    | [] => pure 0
    | j :: js => do
      TimeM.tick 1
      let n ← tally i js
      pure (if m.bestMatch j = m.bestMatch i then n + 1 else n)
  scan : List (Fin m.binCount) → TimeM ℕ (Bool × ℕ)
    | [] => pure (false, 0)
    | i :: rest => do
      let allHits ← tally i (List.finRange m.binCount)
      let laterHits ← tally i rest
      let (freq, distinct) ← scan rest
      pure (decide (k ≤ allHits) || freq, if laterHits = 0 then distinct + 1 else distinct)

private theorem tally_spec [DecidableEq Ref] (i : Fin m.binCount) (xs : List (Fin m.binCount)) :
    (kernelTest.tally m i xs).ret = (xs.map m.bestMatch).count (m.bestMatch i) ∧
      (kernelTest.tally m i xs).time = xs.length := by
  induction xs with
  | nil => exact ⟨rfl, rfl⟩
  | cons j js ih =>
    by_cases h : m.bestMatch j = m.bestMatch i <;>
      simp [kernelTest.tally, TimeM.ret_bind, TimeM.time_bind, ih.1, ih.2, Nat.add_comm, h]

private theorem scan_ret [DecidableEq Ref] (k : ℕ) (xs : List (Fin m.binCount)) :
    (kernelTest.scan m k xs).ret =
      ((xs.map m.bestMatch).any (fun a => decide (k ≤ m.binSequence.count a)),
        (xs.map m.bestMatch).toFinset.card) := by
  induction xs with
  | nil => simp [kernelTest.scan]
  | cons i xs ih =>
    by_cases h : m.bestMatch i ∈ xs.map m.bestMatch <;>
      simp [kernelTest.scan, TimeM.ret_bind, (tally_spec m i _).1, ih, binSequence,
        List.count_eq_zero, h] <;> rfl

private theorem scan_time [DecidableEq Ref] (k : ℕ) (xs : List (Fin m.binCount)) :
    (kernelTest.scan m k xs).time ≤ xs.length * (m.binCount + xs.length) := by
  induction xs with
  | nil => simp [kernelTest.scan]
  | cons i xs ih =>
    simp only [kernelTest.scan, TimeM.time_bind, TimeM.time_pure, add_zero,
      (tally_spec m i _).2, List.length_finRange, List.length_cons]
    simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one] at ih ⊢
    omega

/-- For decidably equal reference labels and natural `k`, returning the empty instance with
zero target on a positive kernel test and the original instance otherwise gives Dondi and
Sikora's label kernel. The test makes at most $2n^2$ reference-label comparisons for $n$ bins;
this counts comparisons, not time on encoded inputs. Source: Dondi and Sikora, CPM 2021, §2,
Observation 6 for the reduction; the comparison bound for this scan is derived here. -/
theorem kernelTest_spec [DecidableEq Ref] (k : ℕ) :
    (if (m.kernelTest k).ret then ([], 0) else (m.binSequence, k)) = lrsKernel m.binSequence k ∧
      (m.kernelTest k).time ≤ 2 * m.binCount ^ 2 := by
  constructor
  · simp only [kernelTest, TimeM.ret_bind, scan_ret, TimeM.ret_pure]
    change (if m.binSequence.any (fun a => decide (k ≤ m.binSequence.count a)) ||
        decide (k ≤ m.binSequence.toFinset.card) then ([], 0) else (m.binSequence, k)) = _
    simp only [Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq, lrsKernel]
  · have h := scan_time m k (List.finRange m.binCount)
    simpa [kernelTest, pow_two, Nat.mul_add, two_mul] using h

private def blocks (n : ℕ) (order : List Ref) := order.flatMap (List.replicate n)

private theorem blocks_sublist (n : ℕ) {s t : List Ref} (h : s.Sublist t) :
    (blocks n s).Sublist (blocks n t) := by
  induction h with
  | slnil => exact .slnil
  | cons a _ ih => exact ih.trans (List.sublist_append_right _ _)
  | cons_cons a _ ih => exact ih.append_left _

private theorem cons_fits {a : Ref} {s rest : List Ref} {n : ℕ} (hn : n ≠ 0)
    (h : s.Sublist (List.replicate (n - 1) a ++ rest)) :
    (a :: s).Sublist (List.replicate n a ++ rest) := by
  cases n with
  | zero => contradiction
  | succ n => simpa [List.replicate_succ] using h.cons_cons a

private theorem fit_after_head [DecidableEq Ref] (a : Ref) (s : List Ref) :
    ∃ order, (a :: s).destutter (· ≠ ·) = a :: order ∧
      ∀ p n : ℕ, s.length ≤ p → p ≤ n → s.Sublist (List.replicate p a ++ blocks n order) := by
  induction s generalizing a with
  | nil => exact ⟨[], rfl, fun _ _ _ _ => List.nil_sublist _⟩
  | cons b rest ih =>
    obtain ⟨order, he, hf⟩ := ih b
    by_cases h : a = b
    · subst b
      refine ⟨order, by simp [collapse_cons, he], fun p n hp hn => ?_⟩
      simp only [List.length_cons] at hp
      exact cons_fits (by omega) (hf (p - 1) n (by omega) (by omega))
    · refine ⟨b :: order, by simp [collapse_cons, h, he], fun p n hp hn => ?_⟩
      simp only [List.length_cons] at hp
      have hb := cons_fits (a := b) (by omega : n ≠ 0) (hf (n - 1) n (by omega) (by omega))
      exact hb.trans (List.sublist_append_right _ _)

private theorem fits_collapse [DecidableEq Ref] (s : List Ref) (n : ℕ) (hn : s.length ≤ n) :
    s.Sublist (blocks n (s.destutter (· ≠ ·))) := by
  cases s with
  | nil => exact List.nil_sublist _
  | cons a s =>
    obtain ⟨order, he, hf⟩ := fit_after_head a s
    rw [he]
    simp only [List.length_cons] at hn
    exact cons_fits (by omega) (hf (n - 1) n (by omega) (by omega))

private theorem prepend_block (a : Ref) (s : List Ref) (ha : a ∉ s) (hc : OccurrencesContiguous s)
    (n : ℕ) : OccurrencesContiguous (List.replicate n a ++ s) := by
  induction n with
  | zero => simpa using hc
  | succ n ih =>
    cases n with
    | zero =>
      cases s with
      | nil => exact fun l hl j hj => by simp at hl; omega
      | cons b s => exact (contiguous_step _ _ _).mpr ⟨hc, .inr ha⟩
    | succ n => exact (contiguous_step _ _ _).mpr ⟨ih, .inl rfl⟩

private theorem contiguous_of_fits {order s : List Ref} {n : ℕ} (ho : order.Nodup)
    (hs : s.Sublist (blocks n order)) : OccurrencesContiguous s := by
  induction order generalizing s with
  | nil =>
    have he : s = [] := List.sublist_nil.mp hs
    simp [he, OccurrencesContiguous]
  | cons a order ih =>
    have h := List.nodup_cons.mp ho
    obtain ⟨left, right, rfl, hl, hr⟩ := List.sublist_append_iff.mp hs
    obtain ⟨t, _, rfl⟩ := List.sublist_replicate_iff.mp hl
    apply prepend_block a right _ (ih h.2 hr) t
    intro ha
    obtain ⟨b, hb, he⟩ := List.mem_flatMap.mp (hr.subset ha)
    exact h.1 ((List.eq_of_mem_replicate he) ▸ hb)

open Cslib.Algorithms.Lean (longestCommonSubsequence longestCommonSubsequence_correct
  longestCommonSubsequence_time)

/-- For a natural target `k` and decidably equal reference labels, try each permutation of the
observed contigs. For each order, form the string with `binCount` copies of each contig in that
order, and test whether its longest common subsequence with the bin sequence has length at least
`k`. Derived here as an alternative to the alphabet-parameter algorithm of Schrinner et al.,
WABI 2020, §4.3; this is not their recurrence. -/
def testOrders [DecidableEq Ref] (k : ℕ) : Bool :=
  let s := m.binSequence
  s.dedup.permutations.any fun order =>
    decide (k ≤ (longestCommonSubsequence s (order.flatMap (List.replicate m.binCount))).ret.1)

/-- For decidably equal reference labels and natural `k`, the search through contig orders
returns true exactly when a scaffold retains exactly `k` source bins. Derived here for the
order-enumeration algorithm from the run constraint in Schrinner et al., WABI 2020, Problem 1. -/
theorem testOrders_eq_true_iff [DecidableEq Ref] (k : ℕ) :
    m.testOrders k = true ↔ m.CanRetain k := by
  rw [testOrders, List.any_eq_true, m.canRetain_natCast_iff, hasRunSubseqOfLength_iff_exists_le]
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨order, ho, hk⟩
    have hp := List.mem_permutations.mp ho
    obtain ⟨hlen, hs, ht, _⟩ :=
      longestCommonSubsequence_correct m.binSequence (blocks m.binCount order)
    have hc := contiguous_of_fits (n := m.binCount) (order := order)
      (hp.nodup_iff.mpr (List.nodup_dedup _)) ht
    exact ⟨_, ⟨hs, (isRunString_iff_occurrencesContiguous _).mpr hc⟩, hk.trans_eq hlen.symm⟩
  · rintro ⟨r, ⟨hs, hc⟩, hk⟩
    have hd := (nodup_collapse_iff r).mpr ((isRunString_iff_occurrencesContiguous r).mp hc)
    have hsub : (r.destutter (· ≠ ·)) ⊆ m.binSequence.dedup :=
      fun a ha => List.mem_dedup.mpr (hs.subset ((mem_collapse a r).mp ha))
    obtain ⟨order, hp, ho⟩ := List.subperm_iff.mp (hd.subperm hsub)
    have hr := fits_collapse r m.binCount (by simpa [binSequence] using hs.length_le)
    obtain ⟨hlen, _, _, hmax⟩ :=
      longestCommonSubsequence_correct m.binSequence (blocks m.binCount order)
    refine ⟨order, List.mem_permutations.mpr hp, ?_⟩
    exact (hk.trans (hmax r hs (hr.trans (blocks_sublist m.binCount ho)))).trans_eq hlen

/-- With decidable reference-contig equality, decide the exact integer target by rejecting
negative targets and testing contig orders at nonnegative targets. Derived here for the
exact-length problem of Dondi and Sikora, CPM 2021, §2. -/
instance instDecidableCanRetain [DecidableEq Ref] (k : ℤ) : Decidable (m.CanRetain k) :=
  match k with
  | .ofNat n => decidable_of_iff _ (m.testOrders_eq_true_iff n)
  | .negSucc _ => isFalse (by rintro ⟨bins, _, h⟩; omega)

private theorem length_blocks (n : ℕ) (order : List Ref) :
    (blocks n order).length = order.length * n := by
  simp [blocks, List.length_flatMap, Nat.mul_comm]

private theorem sum_map_bound {α : Type*} (f : α → ℕ) (b : ℕ) (xs : List α)
    (h : ∀ x ∈ xs, f x ≤ b) : (xs.map f).sum ≤ xs.length * b := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simpa [Nat.succ_mul, Nat.add_comm] using
      Nat.add_le_add (h x (by simp)) (ih fun y hy => h y (by simp [hy]))

/-- For decidably equal reference labels, let $n$ be the bin count and $d$ the number of distinct
observed contigs. Even if all contig orders are tested, the total number of LCS table and
reconstruction transitions is at most $d! \cdot (n \cdot dn + (n + dn))$. The count excludes
permutation generation, allocation and the cost of primitive operations. Derived here for the
alternative order search; Schrinner et al., WABI 2020, §4.3 use a different dynamic program. -/
theorem orderSearch_transition_bound [DecidableEq Ref] :
    let s := m.binSequence
    let n := m.binCount
    let d := s.toFinset.card
    (s.dedup.permutations.map (fun order =>
      (longestCommonSubsequence s (order.flatMap (List.replicate n))).time)).sum ≤
      d.factorial * (n * (d * n) + (n + d * n)) := by
  dsimp only
  rw [List.card_toFinset, ← List.length_permutations]
  apply sum_map_bound
  intro order ho
  have hp := (List.mem_permutations.mp ho).length_eq
  have h := longestCommonSubsequence_time m.binSequence (blocks m.binCount order)
  rw [length_blocks, hp] at h
  simpa [blocks, binSequence] using h

end ContigBinMap

end Domains.Biology.ComputationalBiology.LongestRunSubsequenceScaffolding
