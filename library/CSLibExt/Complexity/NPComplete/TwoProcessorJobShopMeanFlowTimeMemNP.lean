/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TwoProcessorJobShopMeanFlowTimeDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.Chain
import Mathlib.Data.List.OfFn

/-!
# TWO-PROCESSOR JOB-SHOP MEAN FLOW TIME belongs to NP

TWO-PROCESSOR JOB-SHOP MEAN FLOW TIME (`J2||ΣC_i`, the decision problem
`TwoProcessorJobShopMeanFlowTime.twoProcessorJobShopMeanFlowTimeDec`) belongs to
`Cslib.Complexity.NP`.

## Implementation notes

A certificate lists one row per job, in the order of the jobs. A row holds a tag, the sums of the
completion times of the jobs before it and through it, and one entry per task of its job, in
order: a tag, the start and the end of the task, and its processor. The verifier checks that

* each entry ends its task's length after its start, on its task's processor, which is `1` or `2`;
* along a row, the entry tags increase, each task ends by the start of the next one, which runs on
  the other processor, and the sum through the row is the sum before it plus the end of its last
  entry;
* along the rows, the row tags increase, the sum through each row is the sum before the next one,
  the sum before the first row is `0`, and the sum through the last row is at most the bound;
* two entries whose rows or entries have different tags, and whose tasks run on the same
  processor, start at different times, and the one starting first ends by the start of the other.

The tags tell the tasks apart, and the sums through the rows add up the completion times.

The verifier reads the raw bit strings with the loops of
`Cslib.Complexity.PolynomialEncoding.FrameLoop`: `all2` walks the jobs and the rows, and the tasks
and the entries, in lockstep; `all2` on a list and the same list shifted by one frame compares
consecutive rows or entries; and four nested `allF` loops compare every two entries. Sums go
through `Cslib.Complexity.PolynomialEncoding.FrameLoop.polyEncodeAdd`, comparisons through
`polyNatEq` and `polyNatLt`, and the first row through `frameAt`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorJobShopMeanFlowTime

open BitstringEncoding Computability ComplexityTheory
open JobShopScheduling (JobShopSchedulingInstance Task taskLength taskProcessor)
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.FramedCNF
open ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)

/-! ### Certificates on decoded data -/

-- An entry of a certificate row: a tag, the start and the end of a task, and its processor.
private abbrev Entry := ℕ × (ℕ × ℕ) × ℕ

-- A row of a certificate: a tag, the sums of the completion times of the jobs before the row and
-- through it, and an entry for each task of the row's job.
private abbrev Row := ℕ × (ℕ × ℕ) × List Entry

-- The entry `e` of a task `t = (l, p)`: it ends `l` after its start, on the processor `p`, which
-- is `1` or `2`.
private abbrev EntryOk (t : ℕ × ℕ) (e : Entry) : Prop :=
  e.2.1.1 + t.1 = e.2.1.2 ∧ e.2.2 = t.2 ∧ 1 ≤ t.2 ∧ t.2 ≤ 2

-- Consecutive entries of a row: their tags increase, and the first task ends by the start of the
-- next one, which runs on the other processor.
private abbrev Follows (e e' : Entry) : Prop :=
  e.1 < e'.1 ∧ e.2.1.2 ≤ e'.2.1.1 ∧ e.2.2 ≠ e'.2.2

-- The row `r` of a job: one entry for each task, at least one, consecutive entries follow each
-- other, and the sum through the row is the sum before it plus the end of its last entry.
private abbrev RowOk (job : List (ℕ × ℕ)) (r : Row) : Prop :=
  List.Forall₂ EntryOk job r.2.2 ∧ r.2.2 ≠ [] ∧ r.2.2.IsChain Follows ∧
    ∀ e ∈ r.2.2.getLast?, r.2.1.1 + e.2.1.2 = r.2.1.2

-- Consecutive rows: their tags increase, and the sum through the first is the sum before the next.
private abbrev NextRow (r r' : Row) : Prop :=
  r.1 < r'.1 ∧ r.2.1.2 = r'.2.1.1

-- The entry `e` of a row with tag `a` and the entry `e'` of a row with tag `b`: they are the same
-- entry, or run on different processors, or start at different times, the later start no earlier
-- than the end of the other task.
private abbrev Apart (a : ℕ) (e : Entry) (b : ℕ) (e' : Entry) : Prop :=
  (a = b ∧ e.1 = e'.1) ∨ e.2.2 ≠ e'.2.2 ∨
    (e.2.1.1 ≠ e'.2.1.1 ∧ (e'.2.1.1 < e.2.1.1 → e'.2.1.2 ≤ e.2.1.1))

-- The certificate `rows` for the jobs `jobs` and the bound `K`.
private def Certifies (jobs : List (List (ℕ × ℕ))) (K : ℕ) (rows : List Row) : Prop :=
  0 < K ∧ List.Forall₂ RowOk jobs rows ∧ rows.IsChain NextRow ∧
    (∀ r ∈ rows.head?, r.2.1.1 = 0) ∧ (∀ r ∈ rows.getLast?, r.2.1.2 ≤ K) ∧
    ∀ r ∈ rows, ∀ e ∈ r.2.2, ∀ r' ∈ rows, ∀ e' ∈ r'.2.2, Apart r.1 e r'.1 e'

-- Along rows that follow each other, each adding `c r` to the sum, the sums telescope.
private theorem sum_telescope (c : Row → ℕ) :
    ∀ (r : Row) (rows : List Row), (r :: rows).IsChain NextRow →
      (∀ s ∈ r :: rows, s.2.1.1 + c s = s.2.1.2) →
      r.2.1.1 + ((r :: rows).map c).sum = ((r :: rows).getLast (List.cons_ne_nil _ _)).2.1.2
  | r, [], _, hc => by simpa using hc r (List.mem_singleton_self r)
  | r, s :: rows, hch, hc => by
    rw [List.isChain_cons_cons] at hch
    have ih := sum_telescope c s rows hch.2 fun t ht => hc t (List.mem_cons_of_mem _ ht)
    rw [List.getLast_cons (List.cons_ne_nil _ _), ← ih, List.map_cons, List.sum_cons,
      ← hch.1.2, ← hc r List.mem_cons_self]
    ring

-- The end of the last entry of a row, the completion time of its job.
private def lastEnd (r : Row) : ℕ := ((r.2.2.getLast?).map fun e => e.2.1.2).getD 0

-- A certificate yields a schedule: the starts of the entries.
private theorem feasible_of_certifies {jobs : List (List (ℕ × ℕ))} {K : ℕ} {rows : List Row}
    (h : Certifies jobs K rows) :
    WellFormed (2, jobs, K) ∧ TwoProcessorJobShopMeanFlowTimeFeasible (2, jobs, K) := by
  obtain ⟨hK, hok, hch, hhead, hlast, hsep⟩ := h
  have hlen : jobs.length = rows.length := hok.length_eq
  -- the row of job `j`, and the entry of task `t`
  let row (j : Fin jobs.length) : Row := rows[j.1]'(hlen ▸ j.2)
  have hrow (j : Fin jobs.length) : RowOk (jobs.get j) (row j) := hok.get j.2 (hlen ▸ j.2)
  have hn (j : Fin jobs.length) : (jobs.get j).length = (row j).2.2.length :=
    (hrow j).1.length_eq
  let entry (t : Task (2, jobs, K)) : Entry := (row t.1).2.2[t.2.1]'(hn t.1 ▸ t.2.2)
  have hentry (t : Task (2, jobs, K)) : EntryOk ((jobs.get t.1).get t.2) (entry t) :=
    (hrow t.1).1.get t.2.2 (hn t.1 ▸ t.2.2)
  have hend (t : Task (2, jobs, K)) :
      (entry t).2.1.1 + taskLength (2, jobs, K) t = (entry t).2.1.2 := (hentry t).1
  have hproc (t : Task (2, jobs, K)) : (entry t).2.2 = taskProcessor (2, jobs, K) t :=
    (hentry t).2.1
  -- tasks whose rows and entries have the same tags are equal
  have hrows : rows.Pairwise fun r s : Row => r.1 < s.1 := List.pairwise_map.mp
    (List.isChain_iff_pairwise.mp ((List.isChain_map Prod.fst).mpr (hch.imp fun _ _ h => h.1)))
  have hsame {t t' : Task (2, jobs, K)} (hr : (row t.1).1 = (row t'.1).1)
      (he : (entry t).1 = (entry t').1) : t = t' := by
    obtain ⟨j, k⟩ := t
    obtain ⟨b, d⟩ := t'
    obtain rfl : j = b := by
      refine Fin.ext (le_antisymm (not_lt.mp fun h => ?_) (not_lt.mp fun h => ?_))
      · exact (List.pairwise_iff_getElem.mp hrows _ _ _ _ h).ne hr.symm
      · exact (List.pairwise_iff_getElem.mp hrows _ _ _ _ h).ne hr
    have hents : (row j).2.2.Pairwise fun e e' : Entry => e.1 < e'.1 := List.pairwise_map.mp
      (List.isChain_iff_pairwise.mp ((List.isChain_map Prod.fst).mpr
        ((hrow j).2.2.1.imp fun _ _ h => h.1)))
    obtain rfl : k = d := by
      refine Fin.ext (le_antisymm (not_lt.mp fun h => ?_) (not_lt.mp fun h => ?_))
      · exact (List.pairwise_iff_getElem.mp hents _ _ _ _ h).ne he.symm
      · exact (List.pairwise_iff_getElem.mp hents _ _ _ _ h).ne he
    rfl
  have hapart (t t' : Task (2, jobs, K)) (hne : t ≠ t')
      (hp : taskProcessor (2, jobs, K) t = taskProcessor (2, jobs, K) t') :
      (entry t).2.1.1 ≠ (entry t').2.1.1 ∧
        ((entry t').2.1.1 < (entry t).2.1.1 → (entry t').2.1.2 ≤ (entry t).2.1.1) := by
    rcases hsep _ (List.getElem_mem _) _ (List.getElem_mem _) _ (List.getElem_mem _) _
      (List.getElem_mem _) with h | h | h
    · exact absurd (hsame h.1 h.2) hne
    · exact absurd (by rw [hproc, hproc, hp]) h
    · exact h
  -- the completion time of job `j`
  have hlastEnd (j : Fin jobs.length) (k : Fin (jobs.get j).length)
      (hk : k.1 + 1 = (jobs.get j).length) :
      lastEnd (row j) = (entry ⟨j, k⟩).2.1.2 := by
    have hk' : k.1 = (row j).2.2.length - 1 := by rw [← hn j]; omega
    have hne : (row j).2.2 ≠ [] := List.ne_nil_of_length_pos (by rw [← hn j]; omega)
    simp only [lastEnd, List.getLast?_eq_some_getLast hne, Option.map_some, Option.getD_some,
      List.getLast_eq_getElem]
    simp only [entry, hk']
  refine ⟨⟨⟨Nat.two_pos, fun job hj => ?_, fun job hj t ht => ?_, fun job hj => ?_, hK⟩, rfl⟩,
    fun t => (entry t).2.1.1, fun t t' hp he => ?_, fun t t' hp hlt => ?_, fun j k k' hk => ?_,
    fun j => lastEnd (row j), fun j k hk => ?_, ?_⟩
  · obtain ⟨j, rfl⟩ := List.get_of_mem hj
    refine List.ne_nil_of_length_pos ?_
    rw [hn j]
    exact List.length_pos_of_ne_nil (hrow j).2.1
  · obtain ⟨j, rfl⟩ := List.get_of_mem hj
    obtain ⟨k, rfl⟩ := List.get_of_mem ht
    exact (hentry ⟨j, k⟩).2.2
  · obtain ⟨j, rfl⟩ := List.get_of_mem hj
    refine List.isChain_iff_getElem.mpr fun k hk => ?_
    have hf := List.isChain_iff_getElem.mp (hrow j).2.2.1 k (by rw [← hn j]; exact hk)
    have h₁ := hproc ⟨j, ⟨k, Nat.lt_of_succ_lt hk⟩⟩
    have h₂ := hproc ⟨j, ⟨k + 1, hk⟩⟩
    have h₃ := hf.2.2
    simp only [entry] at h₁ h₂
    rw [h₁, h₂] at h₃
    exact h₃
  · by_contra hne
    exact (hapart t t' hne hp).1 he
  · have hne : t ≠ t' := by
      rintro rfl
      exact lt_irrefl _ hlt
    rw [hend]
    exact (hapart t t' hne hp).2 hlt
  · obtain ⟨k', hk'⟩ := k'
    simp only at hk
    subst hk
    have hf := List.isChain_iff_getElem.mp (hrow j).2.2.1 k.1 (by rw [← hn j]; exact hk')
    show (entry ⟨j, k⟩).2.1.1 + taskLength (2, jobs, K) ⟨j, k⟩ ≤ (entry ⟨j, ⟨k.1 + 1, hk'⟩⟩).2.1.1
    rw [hend]
    exact hf.2.1
  · show lastEnd (row j) = (entry ⟨j, k⟩).2.1.1 + taskLength (2, jobs, K) ⟨j, k⟩
    rw [hlastEnd j k hk, hend]
  · -- the sums through the rows telescope to the sum through the last row, at most `K`
    have hsum : ∑ j : Fin jobs.length, lastEnd (row j) = (rows.map lastEnd).sum := by
      rw [← List.sum_ofFn]
      congr 1
      refine List.ext_getElem (by simp [hlen]) fun i h₁ h₂ => ?_
      simp only [List.getElem_ofFn, List.getElem_map]
      rfl
    have hc (s : Row) (hs : s ∈ rows) : s.2.1.1 + lastEnd s = s.2.1.2 := by
      obtain ⟨i, rfl⟩ := List.get_of_mem hs
      obtain ⟨-, hne, -, hbe⟩ := hok.get (lt_of_lt_of_eq i.2 hlen.symm) i.2
      simp only [List.get_eq_getElem] at hne hbe ⊢
      have he := List.getLast?_eq_some_getLast hne
      simp [lastEnd, he, hbe _ he]
    show ∑ j : Fin jobs.length, lastEnd (row j) ≤ K
    rw [hsum]
    cases rows with
    | nil => simp
    | cons r rs =>
      have ht := sum_telescope lastEnd r rs hch hc
      have h0 := hhead r rfl
      have h1 := hlast _ (List.getLast?_eq_some_getLast (List.cons_ne_nil r rs))
      omega

-- The entries of job `j` for a schedule `σ`: the position of each task as its tag, its start, its
-- end and its processor.
private def entriesOf {jobs : List (List (ℕ × ℕ))} {K : ℕ} (σ : Task (2, jobs, K) → ℕ)
    (j : Fin jobs.length) : List Entry :=
  List.ofFn fun k : Fin (jobs.get j).length =>
    (k.1, (σ ⟨j, k⟩, σ ⟨j, k⟩ + taskLength (2, jobs, K) ⟨j, k⟩), taskProcessor (2, jobs, K) ⟨j, k⟩)

-- The row of job `j`: the index of the job as its tag, the sums of the completion times `C` of
-- the jobs before it and through it, and its entries.
private def rowOf {jobs : List (List (ℕ × ℕ))} {K : ℕ} (σ : Task (2, jobs, K) → ℕ)
    (C : Fin jobs.length → ℕ) (j : Fin jobs.length) : Row :=
  (j.1, (((List.ofFn C).take j.1).sum, ((List.ofFn C).take (j.1 + 1)).sum), entriesOf σ j)

-- A feasible schedule yields a certificate: its rows.
private theorem certifies_of_feasible {jobs : List (List (ℕ × ℕ))} {K : ℕ}
    {σ : Task (2, jobs, K) → ℕ} {C : Fin jobs.length → ℕ} (hw : WellFormed (2, jobs, K))
    (hinj : ∀ t t', taskProcessor (2, jobs, K) t = taskProcessor (2, jobs, K) t' →
      σ t = σ t' → t = t')
    (hsep : ∀ t t', taskProcessor (2, jobs, K) t = taskProcessor (2, jobs, K) t' →
      σ t' < σ t → σ t' + taskLength (2, jobs, K) t' ≤ σ t)
    (hch : ∀ j (k k' : Fin (jobs.get j).length), k'.1 = k.1 + 1 →
      σ ⟨j, k⟩ + taskLength (2, jobs, K) ⟨j, k⟩ ≤ σ ⟨j, k'⟩)
    (hC : ∀ j (k : Fin (jobs.get j).length), k.1 + 1 = (jobs.get j).length →
      C j = σ ⟨j, k⟩ + taskLength (2, jobs, K) ⟨j, k⟩)
    (hsum : ∑ j, C j ≤ K) :
    Certifies jobs K (List.ofFn (rowOf σ C)) := by
  obtain ⟨⟨-, hne, hp, hpc, hK⟩, -⟩ := hw
  refine ⟨hK, List.forall₂_iff_get.mpr ⟨by simp, fun i hi hi' => ?_⟩, ?_, fun r hr => ?_,
    fun r hr => ?_, fun r hr e he r' hr' e' he' => ?_⟩
  · rw [List.get_ofFn]
    set j : Fin jobs.length := ⟨i, hi⟩
    have hj : Fin.cast (List.length_ofFn (f := rowOf σ C)) ⟨i, hi'⟩ = j := rfl
    rw [hj]
    have hjob : jobs.get j ∈ jobs := List.get_mem _ _
    have hpos : 0 < (jobs.get j).length := List.length_pos_of_ne_nil (hne _ hjob)
    refine ⟨List.forall₂_iff_get.mpr ⟨by simp [rowOf, entriesOf], fun k hk hk' => ?_⟩,
      List.ne_nil_of_length_pos (by simpa [rowOf, entriesOf] using hpos),
      List.isChain_iff_getElem.mpr fun k hk => ?_, fun e he => ?_⟩
    · simp only [rowOf, entriesOf, List.get_eq_getElem, List.getElem_ofFn]
      have h := hp _ hjob _ (List.getElem_mem (l := jobs.get j) hk)
      exact ⟨rfl, rfl, h.1, h.2⟩
    · have hk₁ : k + 1 < (jobs.get j).length := by simpa [rowOf, entriesOf] using hk
      simp only [rowOf, entriesOf, List.getElem_ofFn]
      refine ⟨Nat.lt_succ_self k, hch j ⟨k, by omega⟩ ⟨k + 1, hk₁⟩ rfl, ?_⟩
      exact List.isChain_iff_getElem.mp (hpc _ hjob) k hk₁
    · have hlastk : (jobs.get j).length - 1 + 1 = (jobs.get j).length := by omega
      rw [List.getLast?_eq_getElem?, Option.mem_def, List.getElem?_eq_some_iff] at he
      obtain ⟨-, rfl⟩ := he
      simp only [rowOf, entriesOf, List.length_ofFn, List.getElem_ofFn]
      rw [← hC j ⟨(jobs.get j).length - 1, by omega⟩ hlastk,
        List.sum_take_succ _ _ (by simp), List.getElem_ofFn]
  · refine List.isChain_iff_getElem.mpr fun k hk => ?_
    simp only [List.getElem_ofFn, rowOf]
    exact ⟨Nat.lt_succ_self k, rfl⟩
  · rw [List.head?_eq_getElem?, Option.mem_def, List.getElem?_eq_some_iff] at hr
    obtain ⟨h₀, rfl⟩ := hr
    simp [rowOf]
  · rw [List.getLast?_eq_getElem?, Option.mem_def, List.getElem?_eq_some_iff] at hr
    obtain ⟨h₀, rfl⟩ := hr
    simp only [List.length_ofFn, List.getElem_ofFn, rowOf]
    have hn : jobs.length - 1 + 1 = jobs.length := by simp at h₀; omega
    rw [hn, List.take_of_length_le (by simp), List.sum_ofFn]
    exact hsum
  · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr
    obtain ⟨b, rfl⟩ := List.mem_ofFn.mp hr'
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp he
    obtain ⟨d, rfl⟩ := List.mem_ofFn.mp he'
    by_cases htag : j.1 = b.1 ∧ k.1 = d.1
    · exact Or.inl htag
    have hne' : (⟨j, k⟩ : Task (2, jobs, K)) ≠ ⟨b, d⟩ := by
      intro h
      injection h with h₁ h₂
      subst h₁
      exact htag ⟨rfl, by rw [eq_of_heq h₂]⟩
    by_cases hpr : taskProcessor (2, jobs, K) ⟨j, k⟩ = taskProcessor (2, jobs, K) ⟨b, d⟩
    · exact Or.inr (Or.inr ⟨fun h => hne' (hinj _ _ hpr h), hsep _ _ hpr⟩)
    · exact Or.inr (Or.inl hpr)

/-! ### The check on raw bit strings -/

-- The first (`false`) or the second (`true`) number of the pair in the middle of a raw triple
-- `δ(t) δ(δ(a) b) z`, where `δ` frames a payload: the sums of a raw row, or the start and the end
-- of a raw entry.
private def midPart (x : List Bool) (second : Bool) : List Bool :=
  if second then afterFrame (firstFrame (afterFrame x)) else firstFrame (firstFrame (afterFrame x))

-- `EntryOk` on the raw task `t = δ(l) p` and the raw entry `e`.
private def entryOkRaw (_ t e : List Bool) : Bool :=
  decide (decodeNat (encodeNat (decodeNat (midPart e false) + decodeNat (firstFrame t))) =
      decodeNat (midPart e true)) &&
    decide (decodeNat (afterFrame (afterFrame e)) = decodeNat (afterFrame t)) &&
    decide (decodeNat [] < decodeNat (afterFrame t)) &&
    !decide (decodeNat (encodeNat 2) < decodeNat (afterFrame t))

-- Consecutive raw entries `e` and `e'` of the raw row `r`. An empty `e'` marks the end of the row,
-- whose sum through it must then be the sum before it plus the end of `e`.
private def followsRaw (r e e' : List Bool) : Bool :=
  if e'.isEmpty then
    decide (decodeNat (encodeNat (decodeNat (midPart r false) + decodeNat (midPart e true))) =
      decodeNat (midPart r true))
  else
    decide (decodeNat (firstFrame e) < decodeNat (firstFrame e')) &&
      !decide (decodeNat (midPart e' false) < decodeNat (midPart e true)) &&
      !decide (decodeNat (afterFrame (afterFrame e)) = decodeNat (afterFrame (afterFrame e')))

-- `RowOk` on the raw job `job` and the raw row `r`.
private def rowOkRaw (_ job r : List Bool) : Bool :=
  all2 entryOkRaw [] job (afterFrame (afterFrame r)) && !(afterFrame (afterFrame r)).isEmpty &&
    all2 followsRaw r (afterFrame (afterFrame r))
      (afterFrame (afterFrame (afterFrame r)) ++ delimit [])

-- Consecutive raw rows `r` and `r'`. An empty `r'` marks the end, where the sum through `r` must be
-- at most the raw bound `K`.
private def nextRowRaw (K r r' : List Bool) : Bool :=
  if r'.isEmpty then !decide (decodeNat K < decodeNat (midPart r true))
  else decide (decodeNat (firstFrame r) < decodeNat (firstFrame r')) &&
    decide (decodeNat (midPart r true) = decodeNat (midPart r' false))

-- The raw rows `w`: the sum before the first one is zero, consecutive rows follow each other, and
-- the sum through the last one is at most the raw bound `K`.
private def rowsRaw (K w : List Bool) : Bool :=
  w.isEmpty || (decide (decodeNat (midPart (frameAt [] w) false) = decodeNat []) &&
    all2 nextRowRaw K w (afterFrame w ++ delimit []))

-- `Apart` on the raw tags `a` and `b` and the raw entries `e` and `e'`.
private def apartRaw (a e b e' : List Bool) : Bool :=
  (decide (decodeNat a = decodeNat b) &&
      decide (decodeNat (firstFrame e) = decodeNat (firstFrame e'))) ||
    !decide (decodeNat (afterFrame (afterFrame e)) = decodeNat (afterFrame (afterFrame e'))) ||
    (!decide (decodeNat (midPart e false) = decodeNat (midPart e' false)) &&
      (!decide (decodeNat (midPart e' false) < decodeNat (midPart e false)) ||
        !decide (decodeNat (midPart e false) < decodeNat (midPart e' true))))

-- From the context `δ(a) δ(e)`, the raw entry `e` of a row with raw tag `a` against every entry of
-- the raw row `r'`.
private def apartRow (c r' : List Bool) : Bool :=
  allF (fun c' e' => apartRaw (firstFrame c') (firstFrame (afterFrame c'))
      (firstFrame (afterFrame (afterFrame c'))) e')
    (c ++ delimit (firstFrame r')) (afterFrame (afterFrame r'))

-- From the context `δ(a) w`, the raw entry `e` of a row with raw tag `a` against every entry of the
-- raw rows `w`.
private def apartRows (c e : List Bool) : Bool :=
  allF apartRow (delimit (firstFrame c) ++ delimit e) (afterFrame c)

-- Every entry of the raw row `r` against every entry of the raw rows `w`.
private def apartEntries (w r : List Bool) : Bool :=
  allF apartRows (delimit (firstFrame r) ++ w) (afterFrame (afterFrame r))

-- The check on a raw instance `δ(m) δ(jobs) K` and a raw certificate `w`.
private def checkRaw (x w : List Bool) : Bool :=
  decide (decodeNat (firstFrame x) = decodeNat (encodeNat 2)) &&
    decide (decodeNat [] < decodeNat (afterFrame (afterFrame x))) &&
    all2 rowOkRaw [] (firstFrame (afterFrame x)) w && rowsRaw (afterFrame (afterFrame x)) w &&
    allF apartEntries w w

/-! ### The raw check reads the decoded instance and certificate -/

-- The fields of a raw triple `δ(t) δ(δ(a) b) z` that decodes to `(t, (a, b), z)`.
private theorem triple_fields {β : Type} [BitstringEncoding β] {x : List Bool} {t a b : ℕ} {z : β}
    (h : bitDecode x = some (t, (a, b), z)) :
    decodeNat (firstFrame x) = t ∧ decodeNat (midPart x false) = a ∧
      decodeNat (midPart x true) = b ∧ bitDecode (afterFrame (afterFrame x)) = some z := by
  obtain ⟨ht, hr⟩ := decode_pair_fields h
  obtain ⟨hab, hz⟩ := decode_pair_fields hr
  obtain ⟨ha, hb⟩ := decode_pair_fields hab
  exact ⟨Option.some.inj ht, Option.some.inj ha, Option.some.inj hb, hz⟩

-- A raw list is empty exactly when it decodes to the empty list.
private theorem isEmpty_of_decode {α : Type} [BitstringEncoding α] {x : List Bool} {as : List α}
    (h : bitDecode x = some as) : x.isEmpty = as.isEmpty := by
  have h' : (undelimitBlocks x).bind (List.mapM bitDecode) = some as := h
  cases hb : undelimitBlocks x with
  | none => simp [hb] at h'
  | some bs =>
    rw [hb, Option.bind_some, List.mapM_eq_some_iff_forall₂] at h'
    rw [blocks_decode_sound hb]
    cases h' with
    | nil => rfl
    | cons _ _ =>
      have hl := length_delimit ‹List Bool›
      cases hd : delimit ‹List Bool› with
      | nil => simp [hd] at hl
      | cons _ _ => simp [hd]

-- On a raw list `x` that decodes to a nonempty list `as`, comparing each raw entry with the next
-- one, and the last one with an empty frame, decides whether `as` is a chain for `R` whose last
-- entry satisfies `L`, when the test `g` reads `R` and `L` off the raw entries.
private theorem all2_shift_eq {α : Type} [BitstringEncoding α] (R : α → α → Prop)
    [DecidableRel R] (L : α → Prop) [DecidablePred L]
    {g : List Bool → List Bool → List Bool → Bool} {c : List Bool}
    (hg : ∀ b d a a', bitDecode b = some a → bitDecode d = some a' → g c b d = decide (R a a'))
    (hz : ∀ b a, bitDecode b = some a → g c b [] = decide (L a))
    {x : List Bool} {as : List α} (hx : bitDecode x = some as) (hne : as ≠ []) :
    all2 g c x (afterFrame x ++ delimit []) =
      decide (as.IsChain R ∧ ∀ a ∈ as.getLast?, L a) := by
  have h' : (undelimitBlocks x).bind (List.mapM bitDecode) = some as := hx
  cases hb : undelimitBlocks x with
  | none => simp [hb] at h'
  | some bs =>
    rw [hb, Option.bind_some, List.mapM_eq_some_iff_forall₂] at h'
    rw [blocks_decode_sound hb]
    -- the comparisons of consecutive raw entries, the last one with an empty frame
    have key : ∀ (b : List Bool) (a : α) (bs : List (List Bool)) (as : List α),
        bitDecode b = some a → List.Forall₂ (fun b a => bitDecode b = some a) bs as →
        (((b :: bs).zip (bs ++ [[]])).all fun q => g c q.1 q.2) =
          decide ((a :: as).IsChain R ∧ ∀ a' ∈ (a :: as).getLast?, L a') := by
      intro b a bs as hba hrest
      induction hrest generalizing b a with
      | nil => simp [hz b a hba]
      | @cons d a' ds as' hda _ ih =>
        rw [List.cons_append, List.zip_cons_cons, List.all_cons, ih d a' hda, hg _ _ _ _ hba hda]
        simp [List.isChain_cons_cons, and_assoc]
    cases h' with
    | nil => exact absurd rfl hne
    | @cons b a bs as hba hrest =>
      have hy : afterFrame ((b :: bs).map delimit).flatten ++ delimit [] =
          ((bs ++ [[]]).map delimit).flatten := by
        simp
      rw [hy, all2_frames, key b a bs as hba hrest]
      simp

private theorem entryOkRaw_eq {c t e : List Bool} {task : ℕ × ℕ} {en : Entry}
    (ht : bitDecode t = some task) (he : bitDecode e = some en) :
    entryOkRaw c t e = decide (EntryOk task en) := by
  obtain ⟨l, p⟩ := task
  obtain ⟨u, ⟨s, f⟩, q⟩ := en
  obtain ⟨hl, hp⟩ := decode_pair_fields ht
  obtain ⟨-, hs, hf, hq⟩ := triple_fields he
  have el : decodeNat (firstFrame t) = l := Option.some.inj hl
  have ep : decodeNat (afterFrame t) = p := Option.some.inj hp
  have eq : decodeNat (afterFrame (afterFrame e)) = q := Option.some.inj hq
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  simp only [entryOkRaw, EntryOk, hs, hf, el, ep, eq, decode_encodeNat, Bool.and_eq_true,
    Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, not_lt,
    show decodeNat ([] : List Bool) = 0 from rfl]
  omega

private theorem rowOkRaw_eq {c job r : List Bool} {js : List (ℕ × ℕ)} {row : Row}
    (hj : bitDecode job = some js) (hr : bitDecode r = some row) :
    rowOkRaw c job r = decide (RowOk js row) := by
  obtain ⟨t, ⟨bf, af⟩, es⟩ := row
  obtain ⟨-, hb, ha, hes⟩ := triple_fields hr
  have hent := all2_decode (P := entryOkRaw) (Q := fun task en => decide (EntryOk task en))
    (c := []) hj hes fun _ _ _ _ h₁ h₂ => entryOkRaw_eq h₁ h₂
  rw [rowOkRaw, hent, isEmpty_of_decode hes]
  by_cases hne : es = []
  · subst hne
    simp [RowOk]
  have hchain := all2_shift_eq (g := followsRaw) (c := r) Follows
    (fun e : Entry => bf + e.2.1.2 = af)
    (fun d d' a a' hd hd' => by
      obtain ⟨t₁, -, f₁, p₁⟩ := triple_fields hd
      obtain ⟨t₂, s₂, -, p₂⟩ := triple_fields hd'
      have hne' : d'.isEmpty = false := by
        cases d' with
        | nil => exact (Option.some_ne_none _ hd'.symm).elim
        | cons _ _ => rfl
      rw [Bool.eq_iff_iff, decide_eq_true_iff]
      simp only [followsRaw, hne', t₁, t₂, s₂, f₁, Option.some.inj p₁,
        Option.some.inj p₂, Bool.false_eq_true, ite_false, Bool.and_eq_true, Bool.not_eq_true',
        decide_eq_true_eq, decide_eq_false_iff_not, not_lt, Follows, and_assoc, ne_eq])
    (fun d a hd => by
      obtain ⟨-, -, f₁, -⟩ := triple_fields hd
      simp only [followsRaw, List.isEmpty_nil, ite_true, hb, ha, f₁, decode_encodeNat])
    hes hne
  have hie : es.isEmpty = false := by
    cases es with
    | nil => exact absurd rfl hne
    | cons _ _ => rfl
  rw [hchain, Bool.eq_iff_iff, decide_eq_true_iff]
  simp only [RowOk, List.forall₂_iff_zip, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Prod.forall, hie, hne, Bool.not_false, ne_eq, not_false_eq_true, true_and, and_assoc]

private theorem rowsRaw_eq {K w : List Bool} {rows : List Row} (hw : bitDecode w = some rows) :
    rowsRaw K w = decide (rows.IsChain NextRow ∧ (∀ r ∈ rows.head?, r.2.1.1 = 0) ∧
      ∀ r ∈ rows.getLast?, r.2.1.2 ≤ decodeNat K) := by
  rw [rowsRaw, isEmpty_of_decode hw]
  cases rows with
  | nil => simp
  | cons r rs =>
    obtain ⟨t₀, ⟨b₀, a₀⟩, es₀⟩ := r
    have hfirst := frameAt_decode hw (j := [])
      (by simp [show decodeNat ([] : List Bool) = 0 from rfl])
    have hfirst' : bitDecode (frameAt [] w) = some (t₀, (b₀, a₀), es₀) := by
      simpa [show decodeNat ([] : List Bool) = 0 from rfl] using hfirst
    obtain ⟨-, hb₀, -, -⟩ := triple_fields hfirst'
    have hchain := all2_shift_eq (g := nextRowRaw) (c := K) NextRow
      (fun r : Row => r.2.1.2 ≤ decodeNat K)
      (fun d d' a a' hd hd' => by
        obtain ⟨t₁, -, f₁, -⟩ := triple_fields hd
        obtain ⟨t₂, s₂, -, -⟩ := triple_fields hd'
        have hne' : d'.isEmpty = false := by
          cases d' with
          | nil => exact (Option.some_ne_none _ hd'.symm).elim
          | cons _ _ => rfl
        rw [Bool.eq_iff_iff, decide_eq_true_iff]
        simp only [nextRowRaw, hne', t₁, t₂, s₂, f₁, Bool.false_eq_true,
          ite_false, Bool.and_eq_true, decide_eq_true_eq, NextRow])
      (fun d a hd => by
        obtain ⟨-, -, f₁, -⟩ := triple_fields hd
        simp only [nextRowRaw, List.isEmpty_nil, ite_true, f₁]
        rw [Bool.eq_iff_iff, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_iff,
          not_lt])
      hw (List.cons_ne_nil _ rs)
    rw [hchain, hb₀, show decodeNat ([] : List Bool) = 0 from rfl, Bool.eq_iff_iff]
    simp only [List.isEmpty_cons, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq,
      List.head?_cons, Option.mem_def, Option.some.injEq, forall_eq']
    tauto

private theorem apartRaw_eq {a e b e' : List Bool} {en en' : Entry} (he : bitDecode e = some en)
    (he' : bitDecode e' = some en') :
    apartRaw a e b e' = decide (Apart (decodeNat a) en (decodeNat b) en') := by
  obtain ⟨t₁, s₁, f₁, p₁⟩ := triple_fields he
  obtain ⟨t₂, s₂, f₂, p₂⟩ := triple_fields he'
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  simp only [apartRaw, Apart, t₁, t₂, s₁, s₂, f₂, Option.some.inj p₁, Option.some.inj p₂,
    Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not, imp_iff_not_or, not_lt, ne_eq, or_assoc]

private theorem apartRow_eq {a e r' : List Bool} {en : Entry} {row' : Row}
    (he : bitDecode e = some en) (hr' : bitDecode r' = some row') :
    apartRow (delimit a ++ delimit e) r' =
      row'.2.2.all fun en' => decide (Apart (decodeNat a) en row'.1 en') := by
  obtain ⟨t, -, -, hes⟩ := triple_fields hr'
  have hd (y : List Bool) : firstFrame (delimit y) = y := by simpa using firstFrame_delimit y []
  rw [apartRow]
  refine allF_decode hes fun b en' hb => ?_
  simp only [List.append_assoc, firstFrame_delimit, afterFrame_delimit, hd]
  rw [apartRaw_eq he hb, t]

private theorem apartRows_eq {a e w : List Bool} {en : Entry} {rows : List Row}
    (he : bitDecode e = some en) (hw : bitDecode w = some rows) :
    apartRows (delimit a ++ w) e =
      rows.all fun row' => row'.2.2.all fun en' => decide (Apart (decodeNat a) en row'.1 en') := by
  rw [apartRows, firstFrame_delimit, afterFrame_delimit]
  exact allF_decode hw fun b row' hb => apartRow_eq he hb

private theorem apartEntries_eq {w r : List Bool} {rows : List Row} {row : Row}
    (hr : bitDecode r = some row) (hw : bitDecode w = some rows) :
    apartEntries w r = row.2.2.all fun en =>
      rows.all fun row' => row'.2.2.all fun en' => decide (Apart row.1 en row'.1 en') := by
  obtain ⟨t, -, -, hes⟩ := triple_fields hr
  rw [apartEntries]
  refine allF_decode hes fun b en hb => ?_
  rw [apartRows_eq hb hw, t]

-- On a raw instance and a raw certificate that decode, the raw check holds exactly when the
-- instance has two processors and the certificate certifies it.
private theorem checkRaw_iff {x w : List Bool} {m K : ℕ} {jobs : List (List (ℕ × ℕ))}
    {rows : List Row} (hx : bitDecode x = some (m, jobs, K)) (hw : bitDecode w = some rows) :
    checkRaw x w = true ↔ m = 2 ∧ Certifies jobs K rows := by
  obtain ⟨hm, hx'⟩ := decode_pair_fields hx
  obtain ⟨hJ, hK⟩ := decode_pair_fields hx'
  have em : decodeNat (firstFrame x) = m := Option.some.inj hm
  have eK : decodeNat (afterFrame (afterFrame x)) = K := Option.some.inj hK
  have hrows := all2_decode (P := rowOkRaw) (Q := fun js row => decide (RowOk js row)) (c := [])
    hJ hw fun _ _ _ _ h₁ h₂ => rowOkRaw_eq h₁ h₂
  have hpairs := allF_decode (P := apartEntries) (Q := fun row => row.2.2.all fun en =>
      rows.all fun row' => row'.2.2.all fun en' => decide (Apart row.1 en row'.1 en'))
    (c := w) hw fun _ _ hb => apartEntries_eq hb hw
  rw [checkRaw, hrows, hpairs, rowsRaw_eq hw, em, eK, decode_encodeNat,
    show decodeNat ([] : List Bool) = 0 from rfl]
  simp only [Certifies, List.forall₂_iff_zip, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, Prod.forall, and_assoc]

/-! ### The verifier is polynomial-time -/

private theorem polyMidPart {X : List Bool → List Bool} (hX : IsPolyTime X) (second : Bool) :
    IsPolyTime fun s => midPart (X s) second := by
  cases second
  · simpa [midPart, Function.comp_def] using
      ((hX.comp polyAfterFrame).comp polyFirstFrame).comp polyFirstFrame
  · simpa [midPart, Function.comp_def] using
      ((hX.comp polyAfterFrame).comp polyFirstFrame).comp polyAfterFrame

private theorem polyEntryOk : IsPolyTime fun s =>
    entryOkRaw (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) := by
  have ht := polyAfterFrame.comp polyFirstFrame
  have he := polyAfterFrame.comp polyAfterFrame
  have hp := ht.comp polyAfterFrame
  exact combine Bool.and (combine Bool.and (combine Bool.and
    (polyNatEq (polyEncodeAdd (polyMidPart he false) (ht.comp polyFirstFrame))
      (polyMidPart he true))
    (polyNatEq ((he.comp polyAfterFrame).comp polyAfterFrame) hp))
    (polyNatLt (polyConst []) hp)) (polyNotB (polyNatLt (polyConst (encodeNat 2)) hp))

private theorem polyFollows : IsPolyTime fun s =>
    followsRaw (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) := by
  have hr := polyFirstFrame
  have he := polyAfterFrame.comp polyFirstFrame
  have he' := polyAfterFrame.comp polyAfterFrame
  exact polyIteB (he'.comp polyIsEmpty)
    (polyNatEq (polyEncodeAdd (polyMidPart hr false) (polyMidPart he true)) (polyMidPart hr true))
    (combine Bool.and (combine Bool.and
      (polyNatLt (he.comp polyFirstFrame) (he'.comp polyFirstFrame))
      (polyNotB (polyNatLt (polyMidPart he' false) (polyMidPart he true))))
      (polyNotB (polyNatEq ((he.comp polyAfterFrame).comp polyAfterFrame)
        ((he'.comp polyAfterFrame).comp polyAfterFrame))))

private theorem polyRowOk : IsPolyTime fun s =>
    rowOkRaw (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) := by
  have hj := polyAfterFrame.comp polyFirstFrame
  have hr := polyAfterFrame.comp polyAfterFrame
  have hes := (hr.comp polyAfterFrame).comp polyAfterFrame
  exact combine Bool.and (combine Bool.and (polyAll2 polyEntryOk (polyConst []) hj hes)
    (polyNotB (hes.comp polyIsEmpty))) (polyAll2 polyFollows hr hes
      (StreamScan.polyAppend (hes.comp polyAfterFrame) (polyConst (delimit []))))

private theorem polyNextRow : IsPolyTime fun s =>
    nextRowRaw (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) := by
  have hK := polyFirstFrame
  have hr := polyAfterFrame.comp polyFirstFrame
  have hr' := polyAfterFrame.comp polyAfterFrame
  exact polyIteB (hr'.comp polyIsEmpty) (polyNotB (polyNatLt hK (polyMidPart hr true)))
    (combine Bool.and (polyNatLt (hr.comp polyFirstFrame) (hr'.comp polyFirstFrame))
      (polyNatEq (polyMidPart hr true) (polyMidPart hr' false)))

private theorem polyRows {K W : List Bool → List Bool} (hK : IsPolyTime K) (hW : IsPolyTime W) :
    IsPolyTime fun s => rowsRaw (K s) (W s) :=
  combine Bool.or (hW.comp polyIsEmpty) (combine Bool.and
    (polyNatEq (polyMidPart (polyFrameAt (polyConst []) hW) false) (polyConst []))
    (polyAll2 polyNextRow hK hW
      (StreamScan.polyAppend (hW.comp polyAfterFrame) (polyConst (delimit [])))))

private theorem polyApartRaw {a e b e' : List Bool → List Bool} (ha : IsPolyTime a)
    (he : IsPolyTime e) (hb : IsPolyTime b) (he' : IsPolyTime e') :
    IsPolyTime fun s => apartRaw (a s) (e s) (b s) (e' s) :=
  combine Bool.or (combine Bool.or (combine Bool.and (polyNatEq ha hb)
    (polyNatEq (he.comp polyFirstFrame) (he'.comp polyFirstFrame)))
    (polyNotB (polyNatEq ((he.comp polyAfterFrame).comp polyAfterFrame)
      ((he'.comp polyAfterFrame).comp polyAfterFrame))))
    (combine Bool.and (polyNotB (polyNatEq (polyMidPart he false) (polyMidPart he' false)))
      (combine Bool.or (polyNotB (polyNatLt (polyMidPart he' false) (polyMidPart he false)))
        (polyNotB (polyNatLt (polyMidPart he false) (polyMidPart he' true)))))

-- The four nested loops that compare every two entries of the raw rows `W` are polynomial-time.
private theorem polyPairs {W : List Bool → List Bool} (hW : IsPolyTime W) :
    IsPolyTime fun s => allF apartEntries (W s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hD := StreamScan.polyDelimit
  -- the innermost test, on the context `δ(a) δ(e) δ(b)` and an entry
  have hP : IsPolyTime fun s => apartRaw (firstFrame (firstFrame s))
      (firstFrame (afterFrame (firstFrame s))) (firstFrame (afterFrame (afterFrame (firstFrame s))))
      (afterFrame s) :=
    polyApartRaw (hF.comp hF) ((hF.comp hA).comp hF) (((hF.comp hA).comp hA).comp hF) hA
  have hRow : IsPolyTime fun s => apartRow (firstFrame s) (afterFrame s) :=
    polyAllF hP (StreamScan.polyAppend hF ((hA.comp hF).comp hD)) ((hA.comp hA).comp hA)
  have hRows : IsPolyTime fun s => apartRows (firstFrame s) (afterFrame s) :=
    polyAllF hRow (StreamScan.polyAppend ((hF.comp hF).comp hD) (hA.comp hD)) (hF.comp hA)
  have hEntries : IsPolyTime fun s => apartEntries (firstFrame s) (afterFrame s) :=
    polyAllF hRows (StreamScan.polyAppend ((hA.comp hF).comp hD) hF) ((hA.comp hA).comp hA)
  exact polyAllF hEntries hW hW

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hK := (hX.comp polyAfterFrame).comp polyAfterFrame
  have hJ := (hX.comp polyAfterFrame).comp polyFirstFrame
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (polyNatEq (hX.comp polyFirstFrame) (polyConst (encodeNat 2)))
    (polyNatLt (polyConst []) hK)) (polyAll2 polyRowOk (polyConst []) hJ hW)) (polyRows hK hW))
    (polyPairs hW)

-- The verifier on a raw instance `x` and a raw certificate `w`: the raw check holds, and both
-- decode.
private def verify : List Bool × List Bool → Bool
  | (x, w) => checkRaw x w && ((bitDecode (α := JobShopSchedulingInstance) x).isSome &&
      (bitDecode (α := List Row) w).isSome)

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have hn := polyDecodable_nat
  have hpair := polyDecodable_prod hn hn
  have hinst : PolyDecodable JobShopSchedulingInstance :=
    polyDecodable_prod hn (polyDecodable_prod (polyDecodable_list (polyDecodable_list hpair)) hn)
  have hentry : PolyDecodable Entry := polyDecodable_prod hn (polyDecodable_prod hpair hn)
  have hcert : PolyDecodable (List Row) := polyDecodable_list
    (polyDecodable_prod hn (polyDecodable_prod hpair (polyDecodable_list hentry)))
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  refine polyFromRaw (combine Bool.and (polyCheckRaw hX hW)
    (combine Bool.and (hinst _ hX) (hcert _ hW))) fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [Function.comp_apply, he, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode, verify]

/-! ### The certificate is short -/

-- The canonical encoding of a list frames the encoding of each entry.
private theorem length_bitEncode_list {α : Type} [BitstringEncoding α] (l : List α) :
    (bitEncode l).length = (l.map fun a => 2 * (bitEncode a).length + 1).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change (delimit (bitEncode a) ++ bitEncode l).length = _
    rw [List.length_append, length_delimit, ih, List.map_cons, List.sum_cons]

-- In a schedule whose jobs run their tasks in order, every task of a job ends by the completion
-- time of the job.
private theorem end_le_completion {jobs : List (List (ℕ × ℕ))} {K : ℕ}
    {σ : Task (2, jobs, K) → ℕ} {C : Fin jobs.length → ℕ}
    (hch : ∀ j (k k' : Fin (jobs.get j).length), k'.1 = k.1 + 1 →
      σ ⟨j, k⟩ + taskLength (2, jobs, K) ⟨j, k⟩ ≤ σ ⟨j, k'⟩)
    (hC : ∀ j (k : Fin (jobs.get j).length), k.1 + 1 = (jobs.get j).length →
      C j = σ ⟨j, k⟩ + taskLength (2, jobs, K) ⟨j, k⟩)
    (t : Task (2, jobs, K)) : σ t + taskLength (2, jobs, K) t ≤ C t.1 := by
  obtain ⟨j, k⟩ := t
  have hk : k.1 < (jobs.get j).length := k.2
  suffices h : ∀ d (k : Fin (jobs.get j).length), k.1 + d + 1 = (jobs.get j).length →
      σ ⟨j, k⟩ + taskLength (2, jobs, K) ⟨j, k⟩ ≤ C j from
    h ((jobs.get j).length - 1 - k.1) k (by omega)
  intro d
  induction d with
  | zero => exact fun k hk => (hC j k hk).ge
  | succ d ih =>
    intro k hk
    have hk' : k.1 + 1 < (jobs.get j).length := by omega
    exact (hch j k ⟨k.1 + 1, hk'⟩ rfl).trans
      ((Nat.le_add_right _ _).trans (ih ⟨k.1 + 1, hk'⟩ (by simp only; omega)))

-- On a bit string `x` that decodes to an instance with two processors, the certificate of a
-- schedule whose completion times sum to at most the bound has at most `|x| (48 |x| + 71)` bits.
private theorem length_certificate_le {x : List Bool} {jobs : List (List (ℕ × ℕ))} {K : ℕ}
    (hx : bitDecode x = some (2, jobs, K)) (σ : Task (2, jobs, K) → ℕ)
    (C : Fin jobs.length → ℕ)
    (hend : ∀ t : Task (2, jobs, K), σ t + taskLength (2, jobs, K) t ≤ C t.1)
    (hp : ∀ t : Task (2, jobs, K), taskProcessor (2, jobs, K) t ≤ 2) (hsum : ∑ j, C j ≤ K) :
    (bitEncode (List.ofFn (rowOf σ C))).length ≤ x.length * (48 * x.length + 71) := by
  -- the encodings of a triple `(t, (a, b), z)` and of a list given by `f`
  have htriple {β : Type} [BitstringEncoding β] (t a b : ℕ) (z : β) :
      (bitEncode (t, (a, b), z)).length =
        2 * t.size + 4 * a.size + 2 * b.size + (bitEncode z).length + 4 := by
    change (delimit (bitEncode t) ++
      (delimit (delimit (bitEncode a) ++ bitEncode b) ++ bitEncode z)).length = _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
    omega
  have hofFn {α : Type} [BitstringEncoding α] {n : ℕ} (f : Fin n → α) (M : Fin n → ℕ)
      (h : ∀ i, 2 * (bitEncode (f i)).length + 1 ≤ M i) :
      (bitEncode (List.ofFn f)).length ≤ ∑ i, M i := by
    rw [length_bitEncode_list, List.map_ofFn, List.sum_ofFn]
    exact Finset.sum_le_sum fun i _ => h i
  obtain ⟨Mp, r₁, rfl, -, hr₁⟩ := decoded_pair_parts hx
  obtain ⟨Jp, Kp, rfl, hJp, hKp⟩ := decoded_pair_parts hr₁
  set X := (delimit Mp ++ (delimit Jp ++ Kp)).length with hXdef
  have hX : X = 2 * Mp.length + 1 + (2 * Jp.length + 1 + Kp.length) := by
    simp only [hXdef, List.length_append, length_delimit]
  -- the sizes of the numbers of the certificate
  have hn : jobs.length ≤ Jp.length := decoded_list_length_le hJp
  have htasks : (jobs.map List.length).sum ≤ Jp.length :=
    sum_le_of_decode List.length (fun _ _ hb => decoded_list_length_le hb) hJp
  have hK : K.size ≤ X + 1 := by
    have h₁ := length_normalizeNat_le Kp
    rw [normalizeNat_eq_encode_decode, show decodeNat Kp = K from Option.some.inj hKp,
      BinaryNatEncoding.length_encodeNat] at h₁
    omega
  have hsize {v : ℕ} (hv : v ≤ K) : v.size ≤ X + 1 := (Nat.size_le_size hv).trans hK
  have hsmall {v : ℕ} (hv : v < X) : v.size ≤ X :=
    Nat.size_le.mpr (lt_of_lt_of_le hv Nat.lt_two_pow_self.le)
  have hCK (j : Fin jobs.length) : C j ≤ K :=
    (Finset.single_le_sum (fun i _ => Nat.zero_le (C i)) (Finset.mem_univ j)).trans hsum
  have hprefix (i : ℕ) : ((List.ofFn C).take i).sum ≤ K := by
    refine le_trans ?_ ((List.sum_ofFn (f := C)).symm ▸ hsum)
    exact (List.take_sublist i _).sum_le_sum fun _ _ => Nat.zero_le _
  have hlen (j : Fin jobs.length) : (jobs.get j).length ≤ X := by
    have := List.le_sum_of_mem (List.mem_map_of_mem (f := List.length) (List.get_mem jobs j))
    omega
  -- an entry, then a row
  have hentry (j : Fin jobs.length) (k : Fin (jobs.get j).length) :
      2 * (bitEncode ((k.1, (σ ⟨j, k⟩, σ ⟨j, k⟩ + taskLength (2, jobs, K) ⟨j, k⟩),
        taskProcessor (2, jobs, K) ⟨j, k⟩) : Entry)).length + 1 ≤ 16 * X + 25 := by
    rw [htriple, BinaryNatEncoding.length_bitEncode]
    have h₁ := hsmall (lt_of_lt_of_le k.2 (hlen j))
    have h₂ := hsize ((Nat.le_add_right _ _).trans ((hend ⟨j, k⟩).trans (hCK j)))
    have h₃ := hsize ((hend ⟨j, k⟩).trans (hCK j))
    have h₄ : (taskProcessor (2, jobs, K) ⟨j, k⟩).size ≤ 2 :=
      (Nat.size_le_size (hp ⟨j, k⟩)).trans (by decide)
    omega
  have hrow (j : Fin jobs.length) : 2 * (bitEncode (rowOf σ C j)).length + 1 ≤
      16 * X + 21 + 2 * ((jobs.get j).length * (16 * X + 25)) := by
    have hes := hofFn _ (fun _ => 16 * X + 25) (hentry j)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hes
    simp only [rowOf, entriesOf]
    rw [htriple]
    have h₁ := hsmall (lt_of_lt_of_le j.2 (by omega))
    have h₂ := hsize (hprefix j.1)
    have h₃ := hsize (hprefix (j.1 + 1))
    omega
  refine (hofFn _ _ hrow).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    ← Finset.mul_sum, ← Finset.sum_mul]
  have hsumlen : ∑ j : Fin jobs.length, (jobs.get j).length = (jobs.map List.length).sum := by
    rw [← List.sum_ofFn]
    congr 1
    exact List.ofFn_getElem_eq_map jobs List.length
  rw [hsumlen]
  have h₁ : jobs.length * (16 * X + 21) ≤ X * (16 * X + 21) := Nat.mul_le_mul_right _ (by omega)
  have h₂ : (jobs.map List.length).sum * (16 * X + 25) ≤ X * (16 * X + 25) :=
    Nat.mul_le_mul_right _ (by omega)
  nlinarith

/-- **TWO-PROCESSOR JOB-SHOP MEAN FLOW TIME (`J2||ΣC_i`) belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem twoProcessorJobShopMeanFlowTime_mem_NP :
    twoProcessorJobShopMeanFlowTimeDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.X * (Polynomial.C 48 * Polynomial.X + Polynomial.C 71), verify, polyVerify,
    fun x => ?_⟩
  cases hx : bitDecode (α := JobShopSchedulingInstance) x with
  | none => simp [twoProcessorJobShopMeanFlowTimeDec, verify, hx]
  | some i =>
    obtain ⟨m, jobs, K⟩ := i
    simp only [twoProcessorJobShopMeanFlowTimeDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, σ, hinj, hsep, hch, C, hC, hsum⟩
      obtain rfl : m = 2 := hw.2
      have hp (t : Task (2, jobs, K)) : taskProcessor (2, jobs, K) t ≤ 2 :=
        (hw.1.2.2.1 _ (List.get_mem _ _) _ (List.get_mem _ _)).2
      refine ⟨bitEncode (List.ofFn (rowOf σ C)),
        by simpa using length_certificate_le hx σ C (end_le_completion hch hC) hp hsum, ?_⟩
      simp only [verify, hx, bitDecode_bitEncode, Option.isSome_some, Bool.and_true]
      exact (checkRaw_iff hx (bitDecode_bitEncode _)).mpr
        ⟨rfl, certifies_of_feasible hw hinj hsep hch hC hsum⟩
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := List Row) w with
      | none => simp [verify, hw] at hv
      | some rows =>
        simp only [verify, hx, hw, Option.isSome_some, Bool.and_true] at hv
        obtain ⟨rfl, hc⟩ := (checkRaw_iff hx hw).mp hv
        exact feasible_of_certifies hc

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorJobShopMeanFlowTime
