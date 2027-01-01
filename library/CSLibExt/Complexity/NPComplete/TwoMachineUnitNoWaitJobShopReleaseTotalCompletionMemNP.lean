/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TwoMachineUnitNoWaitJobShopReleaseTotalCompletionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# `J2|p_ij = 1; r_i; no-wait|ΣC_i` belongs to NP

This module proves that `J2|p_ij = 1; r_i; no-wait|ΣC_i` belongs to `Cslib.Complexity.NP`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TwoMachineUnitNoWaitJobShopReleaseTotalCompletion

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

/-! ### The certificate on decoded data -/

-- A certificate: one row per job, in the order of the jobs, and a total `T`. The row of a job is
-- `(P, C, slots)`: the sum `P` of the completion times of the jobs before it, its completion time
-- `C`, and one slot `(m, t)` per operation, which runs on machine `m` from time `t`.
private abbrev Witness := List (ℕ × ℕ × List (ℕ × ℕ)) × ℕ

-- An operation `o = (p, m)` takes one unit of time on machine `1` or `2`, and the slot `s` uses
-- that machine.
private def opSlot (o s : ℕ × ℕ) : Bool :=
  decide (o.1 = 1) && (decide (o.2 = 1) || decide (o.2 = 2)) && decide (s.1 = o.2)

-- The slot `s'` comes right after the slot `s`: on the other machine, one unit of time later.
private def follows (s s' : ℕ × ℕ) : Bool := !decide (s.1 = s'.1) && decide (s'.2 = s.2 + 1)

-- The slots of a row from the second one on, then the end `(0, C)` of the job.
private def nextSlots (row : ℕ × ℕ × List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  row.2.2.tail ++ [(0, row.2.1)]

-- A job `(ops, r)` and its row: the job has operations, there is one slot per operation
-- (`opSlot`), no slot starts before `r`, and each slot is followed by the next one, the last one
-- by the end of the job.
private def jobRow (job : List (ℕ × ℕ) × ℕ) (row : ℕ × ℕ × List (ℕ × ℕ)) : Bool :=
  decide (0 < job.1.length) &&
    (decide (job.1.length = row.2.2.length) && (job.1.zip row.2.2).all fun q => opSlot q.1 q.2) &&
    row.2.2.all (fun s => decide (job.2 ≤ s.2)) &&
    (decide (row.2.2.length = (nextSlots row).length) &&
      (row.2.2.zip (nextSlots row)).all fun q => follows q.1 q.2)

-- The sums of the rows: each sum plus its completion time is the next row's sum, and the last
-- one is `T`.
private def totalsOk (rows : List (ℕ × ℕ × List (ℕ × ℕ))) (T : ℕ) : Bool :=
  !decide (0 < rows.length) ||
    (decide (rows.length = (rows.tail ++ [(T, 0, [])]).length) &&
      (rows.zip (rows.tail ++ [(T, 0, [])])).all fun q => decide (q.2.1 = q.1.1 + q.1.2.1))

-- Rows with different sums have no slots on a common machine at a common time.
private def apart (rows : List (ℕ × ℕ × List (ℕ × ℕ))) : Bool :=
  rows.all fun ρ => rows.all fun ρ' => decide (ρ.1 = ρ'.1) ||
    ρ.2.2.all fun s => ρ'.2.2.all fun s' => !(decide (s.1 = s'.1) && decide (s.2 = s'.2))

-- The certificate condition on decoded data: a row for each job passing `jobRow`, sums starting
-- at `0` and passing `totalsOk`, a total at most `K`, and rows passing `apart`.
private def Accepts (i : TwoMachineUnitNoWaitJobShopReleaseTotalCompletionInstance)
    (c : Witness) : Prop :=
  (decide (i.1.length = c.1.length) && (i.1.zip c.1).all fun p => jobRow p.1 p.2) = true ∧
    (∀ ρ ∈ c.1.head?, ρ.1 = 0) ∧ totalsOk c.1 c.2 = true ∧ c.2 ≤ i.2 ∧ apart c.1 = true

/-! ### Lists checked against their shifts -/

-- A list zipped with its shift by one, ended by `x`, pairs each entry with the next one and the
-- last one with `x`.
private theorem shift_all {α : Type} (f : α → α → Bool) (x : α) :
    ∀ (l : List α) (hl : 0 < l.length),
      (l.zip (l.tail ++ [x])).all (fun q => f q.1 q.2) = true ↔
        (∀ k (hk : k + 1 < l.length), f l[k] l[k + 1] = true) ∧
          f (l[l.length - 1]'(by omega)) x = true
  | [], hl => absurd hl (by simp)
  | [a], _ => by simp
  | a :: b :: l, _ => by
    have ih := shift_all f x (b :: l) (by simp)
    simp only [List.tail_cons, List.cons_append, List.zip_cons_cons, List.all_cons,
      Bool.and_eq_true] at ih ⊢
    rw [ih]
    simp only [List.length_cons, Nat.add_sub_cancel, List.getElem_cons_succ]
    constructor
    · rintro ⟨h0, h1, h2⟩
      refine ⟨fun k hk => ?_, h2⟩
      cases k with
      | zero => exact h0
      | succ k => exact h1 k (by simpa using hk)
    · rintro ⟨h1, h2⟩
      exact ⟨h1 0 (by simp), fun k hk => h1 (k + 1) (by simpa using hk), h2⟩

-- A zip of two lists of the same length checks each pair of entries with the same index.
private theorem zip_all {α β : Type} (f : α → β → Bool) {l : List α} {m : List β}
    (hlm : l.length = m.length) :
    (l.zip m).all (fun q => f q.1 q.2) = true ↔
      ∀ k (hk : k < l.length), f l[k] (m[k]'(hlm ▸ hk)) = true := by
  rw [List.all_eq_true]
  constructor
  · intro h k hk
    have hk' : k < (l.zip m).length := by simp only [List.length_zip]; omega
    have := h ((l.zip m)[k]'hk') (List.getElem_mem _)
    simpa using this
  · intro h q hq
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hq
    simp only [List.length_zip, Nat.lt_min] at hk
    simpa using h k hk.1

/-! ### Jobs and their rows -/

-- The row of a job, unpacked: the operations take one unit of time each on alternating machines
-- `1` and `2`, the slots use the machines of the operations and start at consecutive times from
-- some `s ≥ r`, and the completion time is `s` plus the number of operations.
private def RowSpec (job : List (ℕ × ℕ) × ℕ) (row : ℕ × ℕ × List (ℕ × ℕ)) : Prop :=
  0 < job.1.length ∧ ∃ hl : job.1.length = row.2.2.length,
    (∀ k (hk : k < job.1.length), job.1[k].1 = 1 ∧ (job.1[k].2 = 1 ∨ job.1[k].2 = 2) ∧
      (row.2.2[k]'(hl ▸ hk)).1 = job.1[k].2) ∧
    (∀ k (hk : k + 1 < job.1.length), job.1[k].2 ≠ job.1[k + 1].2) ∧
    ∃ s, job.2 ≤ s ∧ (∀ k (hk : k < row.2.2.length), (row.2.2[k]).2 = s + k) ∧
      row.2.1 = s + job.1.length

private theorem jobRow_iff (job : List (ℕ × ℕ) × ℕ) (row : ℕ × ℕ × List (ℕ × ℕ)) :
    jobRow job row = true ↔ RowSpec job row := by
  obtain ⟨ops, r⟩ := job
  obtain ⟨P, C, sl⟩ := row
  simp only [jobRow, RowSpec, nextSlots, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  constructor
  · rintro ⟨⟨⟨hpos, hlen, hops⟩, hrel⟩, -, hchain⟩
    have hsl : 0 < sl.length := hlen ▸ hpos
    rw [← List.all_eq_true, shift_all (fun s s' => follows s s') (0, C) sl hsl] at hchain
    rw [← List.all_eq_true, zip_all (fun o s => opSlot o s) hlen] at hops
    obtain ⟨hstep, hlast⟩ := hchain
    simp only [follows, opSlot, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      decide_eq_true_eq, Bool.or_eq_true] at hops hstep hlast
    have htime : ∀ k (hk : k < sl.length), (sl[k]).2 = (sl[0]'hsl).2 + k := by
      intro k hk
      induction k with
      | zero => rfl
      | succ k ih => rw [(hstep k hk).2, ih (by omega)]; omega
    refine ⟨hpos, hlen, fun k hk => ⟨(hops k hk).1.1, (hops k hk).1.2, (hops k hk).2⟩,
      fun k hk => ?_, (sl[0]'hsl).2, hrel _ (List.getElem_mem _), htime, ?_⟩
    · have h1 := (hops k (by omega)).2
      have h2 := (hops (k + 1) hk).2
      have h3 := (hstep k (by omega)).1
      rw [h1, h2] at h3
      exact h3
    · rw [hlast.2, htime _ (by omega)]
      omega
  · rintro ⟨hpos, hlen, hops, halt, s, hrs, htime, hC⟩
    have hsl : 0 < sl.length := hlen ▸ hpos
    refine ⟨⟨⟨hpos, hlen, ?_⟩, ?_⟩, by simp; omega, ?_⟩
    · rw [← List.all_eq_true, zip_all (fun o s => opSlot o s) hlen]
      intro k hk
      simp only [opSlot, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true]
      exact ⟨⟨(hops k hk).1, (hops k hk).2.1⟩, (hops k hk).2.2⟩
    · intro x hx
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hx
      rw [htime k hk]
      omega
    · rw [← List.all_eq_true, shift_all (fun s s' => follows s s') (0, C) sl hsl]
      simp only [follows, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
        decide_eq_true_eq]
      refine ⟨fun k hk => ⟨?_, ?_⟩, ?_, ?_⟩
      · rw [(hops k (by omega)).2.2, (hops (k + 1) (by omega)).2.2]
        exact halt k (by omega)
      · rw [htime k (by omega), htime (k + 1) hk]
        omega
      · have := (hops (ops.length - 1) (by omega)).2
        simp only [hlen] at this
        rw [this.2]
        omega
      · rw [htime _ (by omega), hC]
        omega

/-! ### Sums and conflicts -/

-- With the first sum `0`, `totalsOk` makes each row's sum the sum of the completion times before
-- it, and `T` at least the sum of all of them.
private theorem sums_of_totalsOk {rows : List (ℕ × ℕ × List (ℕ × ℕ))} {T : ℕ}
    (hhead : ∀ ρ ∈ rows.head?, ρ.1 = 0) (htot : totalsOk rows T = true) :
    (∀ j (hj : j < rows.length),
      rows[j].1 = ∑ i ∈ Finset.range j, (rows.getD i (0, 0, [])).2.1) ∧
    ∑ i ∈ Finset.range rows.length, (rows.getD i (0, 0, [])).2.1 ≤ T := by
  rcases Nat.eq_zero_or_pos rows.length with h0 | hpos
  · rw [List.length_eq_zero_iff] at h0
    subst h0
    simp
  simp only [totalsOk, hpos, decide_true, Bool.not_true, Bool.false_or, Bool.and_eq_true,
    decide_eq_true_eq] at htot
  rw [shift_all (fun ρ ρ' => decide (ρ'.1 = ρ.1 + ρ.2.1)) (T, 0, []) rows hpos] at htot
  obtain ⟨-, hstep, hlast⟩ := htot
  simp only [decide_eq_true_eq] at hstep hlast
  have hsum : ∀ j (hj : j < rows.length),
      rows[j].1 = ∑ i ∈ Finset.range j, (rows.getD i (0, 0, [])).2.1 := by
    intro j hj
    induction j with
    | zero =>
      have := hhead rows[0] (by rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hj]; rfl)
      simpa using this
    | succ j ih =>
      rw [hstep j hj, ih (by omega), Finset.sum_range_succ, List.getD_eq_getElem _ _ (by omega)]
  refine ⟨hsum, le_of_eq ?_⟩
  rw [hlast, hsum _ (by omega), ← List.getD_eq_getElem _ (0, 0, []) (by omega),
    ← Finset.sum_range_succ, Nat.sub_add_cancel hpos]

-- Rows with distinct sums have no slots on a common machine at a common time.
private theorem apart_getElem {rows : List (ℕ × ℕ × List (ℕ × ℕ))} (h : apart rows = true)
    {j j' : ℕ} (hj : j < rows.length) (hj' : j' < rows.length) (hP : rows[j].1 ≠ rows[j'].1)
    {k k' : ℕ} (hk : k < rows[j].2.2.length) (hk' : k' < rows[j'].2.2.length)
    (hm : (rows[j].2.2[k]).1 = (rows[j'].2.2[k']).1) :
    (rows[j].2.2[k]).2 ≠ (rows[j'].2.2[k']).2 := by
  simp only [apart, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    Bool.and_eq_false_imp, decide_eq_false_iff_not] at h
  rcases h _ (List.getElem_mem hj) _ (List.getElem_mem hj') with h | h
  · exact absurd h hP
  · exact h _ (List.getElem_mem hk) _ (List.getElem_mem hk') hm

/-! ### Soundness -/

private theorem sound {i : TwoMachineUnitNoWaitJobShopReleaseTotalCompletionInstance}
    {c : Witness} (h : Accepts i c) :
    WellFormed i ∧ TwoMachineUnitNoWaitJobShopReleaseTotalCompletionFeasible i := by
  obtain ⟨jobs, K⟩ := i
  obtain ⟨rows, T⟩ := c
  obtain ⟨hjr, hhead, htot, hTK, hap⟩ := h
  dsimp only at hjr hhead htot hTK hap
  rw [Bool.and_eq_true, decide_eq_true_eq] at hjr
  obtain ⟨hlen, hjr⟩ := hjr
  rw [zip_all (fun job row => jobRow job row) hlen] at hjr
  have hspec (j : ℕ) (hj : j < jobs.length) : RowSpec jobs[j] (rows[j]'(hlen ▸ hj)) :=
    (jobRow_iff _ _).1 (hjr j hj)
  obtain ⟨hsum, hT⟩ := sums_of_totalsOk hhead htot
  -- The sums increase strictly along the rows.
  have hlt : ∀ j j' (hjj : j < j') (hj' : j' < rows.length),
      (rows[j]'(by omega)).1 < rows[j'].1 := by
    intro j j' hjj hj'
    induction j' with
    | zero => omega
    | succ j' ih =>
      obtain ⟨hpos, hl, -, -, s, -, -, hC⟩ := hspec j' (by omega)
      have hstep : rows[j' + 1].1 = rows[j'].1 + rows[j'].2.1 := by
        rw [hsum _ hj', hsum _ (by omega), Finset.sum_range_succ,
          List.getD_eq_getElem _ _ (by omega)]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hjj with h | h
      · have := ih h (by omega)
        omega
      · subst h
        omega
  refine ⟨⟨⟨by simp, ?_, ?_, ?_, by simp⟩, ?_⟩, ?_⟩
  · intro ops hops
    obtain ⟨job, hjob, rfl⟩ := List.mem_map.1 hops
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hjob
    exact List.ne_nil_of_length_pos (hspec j hj).1
  · intro ops hops t ht
    obtain ⟨job, hjob, rfl⟩ := List.mem_map.1 hops
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hjob
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 ht
    obtain ⟨-, hl, hsp, -⟩ := hspec j hj
    have := (hsp k hk).2.1
    dsimp only at this ⊢
    omega
  · intro ops hops
    obtain ⟨job, hjob, rfl⟩ := List.mem_map.1 hops
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hjob
    exact List.isChain_iff_getElem.2 (hspec j hj).2.2.2.1
  · intro job hjob t ht
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hjob
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 ht
    obtain ⟨-, hl, hsp, -⟩ := hspec j hj
    exact (hsp k hk).1
  -- The schedule: each operation starts at the time of its slot.
  let st : ℕ → ℕ → ℕ := fun j k => ((rows.getD j (0, 0, [])).2.2.getD k (0, 0)).2
  have hst (j k : ℕ) (hj : j < jobs.length) (hk : k < jobs[j].1.length) :
      ∃ s, jobs[j].2 ≤ s ∧ st j k = s + k ∧ (rows[j]'(hlen ▸ hj)).2.1 = s + jobs[j].1.length ∧
        ∀ k' (hk' : k' < jobs[j].1.length), st j k' = s + k' := by
    obtain ⟨-, hl, -, -, s, hrs, htime, hC⟩ := hspec j hj
    have hst' (k' : ℕ) (hk' : k' < jobs[j].1.length) : st j k' = s + k' := by
      simp only [st, List.getD_eq_getElem _ _ (hlen ▸ hj), List.getD_eq_getElem _ _ (hl ▸ hk')]
      exact htime k' (hl ▸ hk')
    exact ⟨s, hrs, hst' k hk, hC, hst'⟩
  refine ⟨fun t => st t.1 t.2, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨j, k⟩ ⟨j', k'⟩ hp hσ
    have hj : (j : ℕ) < jobs.length := by simpa using j.isLt
    have hj' : (j' : ℕ) < jobs.length := by simpa using j'.isLt
    have hk : (k : ℕ) < jobs[(j : ℕ)].1.length := by simpa using k.isLt
    have hk' : (k' : ℕ) < jobs[(j' : ℕ)].1.length := by simpa using k'.isLt
    change (((jobs.map Prod.fst).get j).get k).2 = (((jobs.map Prod.fst).get j').get k').2 at hp
    simp only [List.get_eq_getElem, List.getElem_map] at hp
    dsimp only at hσ
    by_cases hjj : (j : ℕ) = j'
    · obtain rfl : j = j' := Fin.ext hjj
      obtain ⟨s, -, h1, -, hall⟩ := hst j k hj hk
      rw [h1, hall k' hk'] at hσ
      obtain rfl : k = k' := Fin.ext (by omega)
      rfl
    · exfalso
      have hP : (rows[(j : ℕ)]'(hlen ▸ hj)).1 ≠ (rows[(j' : ℕ)]'(hlen ▸ hj')).1 := by
        rcases Nat.lt_or_gt_of_ne hjj with h | h
        · exact (hlt _ _ h _).ne
        · exact (hlt _ _ h _).ne'
      obtain ⟨-, hl, hops, -⟩ := hspec j hj
      obtain ⟨-, hl', hops', -⟩ := hspec j' hj'
      refine apart_getElem hap (hlen ▸ hj) (hlen ▸ hj') hP (hl ▸ hk) (hl' ▸ hk') ?_ ?_
      · rw [(hops k hk).2.2, (hops' k' hk').2.2]
        exact hp
      · simpa only [st, List.getD_eq_getElem _ _ (hlen ▸ hj), List.getD_eq_getElem _ _ (hlen ▸ hj'),
          List.getD_eq_getElem _ _ (hl ▸ hk), List.getD_eq_getElem _ _ (hl' ▸ hk')] using hσ
  · rintro ⟨j, k⟩ ⟨j', k'⟩ - hσ
    have hj' : (j' : ℕ) < jobs.length := by simpa using j'.isLt
    have hk' : (k' : ℕ) < jobs[(j' : ℕ)].1.length := by simpa using k'.isLt
    obtain ⟨-, hl', hsp', -⟩ := hspec j' hj'
    change st j k ≥ st j' k' + (((jobs.map Prod.fst).get j').get k').1
    simp only [List.get_eq_getElem, List.getElem_map, (hsp' k' hk').1]
    exact hσ
  · rintro j ⟨k, hk⟩ ⟨k', hk'⟩ hkk
    have hj : (j : ℕ) < jobs.length := by simpa using j.isLt
    simp only [List.get_eq_getElem, List.getElem_map] at hk hk'
    dsimp only at hkk
    subst hkk
    obtain ⟨s, -, h1, -, hall⟩ := hst j k hj (by omega)
    obtain ⟨-, hl, hsp, -⟩ := hspec j hj
    change st j (k + 1) = st j k + (((jobs.map Prod.fst).get j).get ⟨k, by simpa using hk⟩).1
    simp only [List.get_eq_getElem, List.getElem_map, (hsp k (by omega)).1]
    rw [h1, hall (k + 1) hk']
    omega
  · rintro j ⟨k, hk⟩
    have hj : (j : ℕ) < jobs.length := by simpa using j.isLt
    simp only [List.get_eq_getElem, List.getElem_map] at hk
    obtain ⟨s, hrs, h1, -⟩ := hst j k hj hk
    simp only [releaseDate, List.get_eq_getElem, Fin.val_cast]
    rw [h1]
    omega
  · -- Each completion time is the one in the row, and their sum is at most `T ≤ K`.
    have hct (j : Fin (toJobShop (jobs, K)).2.1.length) :
        completionTime (jobs, K) (fun t => st t.1 t.2) j =
          (rows.getD j (0, 0, [])).2.1 := by
      have hj : (j : ℕ) < jobs.length := by simpa using j.isLt
      obtain ⟨s, -, -, hC, hall⟩ := hst j 0 hj (hspec j hj).1
      obtain ⟨hpos, hl, hsp, -⟩ := hspec j hj
      rw [List.getD_eq_getElem _ _ (hlen ▸ hj), hC]
      unfold completionTime
      apply le_antisymm
      · refine Finset.sup_le fun k _ => ?_
        have hk : (k : ℕ) < jobs[(j : ℕ)].1.length := by simpa using k.isLt
        change st j k + (((jobs.map Prod.fst).get j).get k).1 ≤ _
        simp only [List.get_eq_getElem, List.getElem_map, (hsp k hk).1]
        rw [hall k hk]
        omega
      · have hk : jobs[(j : ℕ)].1.length - 1 < ((toJobShop (jobs, K)).2.1.get j).length := by
          simp only [List.get_eq_getElem, List.getElem_map]
          omega
        refine Finset.le_sup_of_le (Finset.mem_univ ⟨_, hk⟩) ?_
        have h1 := (hsp (jobs[(j : ℕ)].1.length - 1) (by omega)).1
        change _ ≤ st j (jobs[(j : ℕ)].1.length - 1) + (((jobs.map Prod.fst).get j).get ⟨_, hk⟩).1
        simp only [List.get_eq_getElem, List.getElem_map]
        dsimp only at h1 ⊢
        rw [h1, hall _ (by omega)]
        omega
    simp only [hct]
    rw [Fin.sum_univ_eq_sum_range (fun j => (rows.getD j (0, 0, [])).2.1)]
    simp only [List.length_map, hlen]
    exact hT.trans hTK

/-! ### Completeness -/

private theorem exists_witness {i : TwoMachineUnitNoWaitJobShopReleaseTotalCompletionInstance}
    (hw : WellFormed i) (hf : TwoMachineUnitNoWaitJobShopReleaseTotalCompletionFeasible i) :
    ∃ c : Witness, Accepts i c ∧ (bitEncode c).length ≤ 80 * ((bitEncode i).length + 1) ^ 3 := by
  obtain ⟨jobs, K⟩ := i
  obtain ⟨⟨-, hne, hmach, hchain, -⟩, hunit⟩ := hw
  obtain ⟨σ, hinj, -, hnw, hrel, hsumK⟩ := hf
  -- The well-formedness conditions, job by job.
  have hne' (j : ℕ) (hj : j < jobs.length) : 0 < jobs[j].1.length :=
    List.length_pos_of_ne_nil (hne _ (List.mem_map_of_mem (List.getElem_mem hj)))
  have hmach' (j : ℕ) (hj : j < jobs.length) (k : ℕ) (hk : k < jobs[j].1.length) :
      jobs[j].1[k].2 = 1 ∨ jobs[j].1[k].2 = 2 := by
    have : 1 ≤ jobs[j].1[k].2 ∧ jobs[j].1[k].2 ≤ 2 :=
      hmach _ (List.mem_map_of_mem (List.getElem_mem hj)) _ (List.getElem_mem hk)
    omega
  have hchain' (j : ℕ) (hj : j < jobs.length) (k : ℕ) (hk : k + 1 < jobs[j].1.length) :
      jobs[j].1[k].2 ≠ jobs[j].1[k + 1].2 :=
    List.isChain_iff_getElem.1 (hchain _ (List.mem_map_of_mem (List.getElem_mem hj))) k hk
  have hunit' (j : ℕ) (hj : j < jobs.length) (k : ℕ) (hk : k < jobs[j].1.length) :
      jobs[j].1[k].1 = 1 := hunit _ (List.getElem_mem hj) _ (List.getElem_mem hk)
  -- Start times indexed by numbers.
  let st : ℕ → ℕ → ℕ := fun j k =>
    if hj : j < jobs.length then
      if hk : k < jobs[j].1.length then σ ⟨⟨j, by simpa using hj⟩, ⟨k, by simpa using hk⟩⟩
      else 0
    else 0
  have hst (j k : ℕ) (hj : j < jobs.length) (hk : k < jobs[j].1.length) :
      st j k = σ ⟨⟨j, by simpa using hj⟩, ⟨k, by simpa using hk⟩⟩ := by
    simp only [st, hj, hk, ↓reduceDIte]
  have hstep (j k : ℕ) (hj : j < jobs.length) (hk : k + 1 < jobs[j].1.length) :
      st j (k + 1) = st j k + 1 := by
    have hk' : k < jobs[j].1.length := by omega
    rw [hst j (k + 1) hj hk, hst j k hj hk']
    rw [hnw ⟨j, by simpa using hj⟩ ⟨k, by simpa using hk'⟩ ⟨k + 1, by simpa using hk⟩ rfl]
    congr 1
    change (((jobs.map Prod.fst)[j]'(by simpa using hj))[k]'(by simpa using hk')).1 = 1
    simpa only [List.getElem_map] using hunit' j hj k hk'
  have htime (j : ℕ) (hj : j < jobs.length) :
      ∀ k (hk : k < jobs[j].1.length), st j k = st j 0 + k := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih => rw [hstep j k hj hk, ih (by omega)]; omega
  have hrel' (j k : ℕ) (hj : j < jobs.length) (hk : k < jobs[j].1.length) :
      jobs[j].2 ≤ st j k := by
    rw [hst j k hj hk]
    have := hrel ⟨j, by simpa using hj⟩ ⟨k, by simpa using hk⟩
    simp only [releaseDate, List.get_eq_getElem, Fin.val_cast] at this
    exact this
  have hinj' (j j' k k' : ℕ) (hj : j < jobs.length) (hj' : j' < jobs.length)
      (hk : k < jobs[j].1.length) (hk' : k' < jobs[j'].1.length)
      (hm : jobs[j].1[k].2 = jobs[j'].1[k'].2) (ht : st j k = st j' k') : j = j' := by
    rw [hst j k hj hk, hst j' k' hj' hk'] at ht
    have heq := hinj _ _ (by
      change (((jobs.map Prod.fst)[j]'(by simpa using hj))[k]'(by simpa using hk)).2 =
        (((jobs.map Prod.fst)[j']'(by simpa using hj'))[k']'(by simpa using hk')).2
      simpa only [List.getElem_map] using hm) ht
    exact congrArg Fin.val (congrArg Sigma.fst heq)
  -- The completion times.
  let C : ℕ → ℕ := fun j => st j 0 + if hj : j < jobs.length then jobs[j].1.length else 0
  have hC (j : ℕ) (hj : j < jobs.length) : C j = st j 0 + jobs[j].1.length := by
    simp only [C, hj, ↓reduceDIte]
  have hct (j : Fin (toJobShop (jobs, K)).2.1.length) : completionTime (jobs, K) σ j = C j := by
    have hj : (j : ℕ) < jobs.length := by simpa using j.isLt
    have hpos := hne' j hj
    rw [hC j hj]
    unfold completionTime
    apply le_antisymm
    · refine Finset.sup_le fun k _ => ?_
      have hk : (k : ℕ) < jobs[(j : ℕ)].1.length := by simpa using k.isLt
      have e1 : σ ⟨j, k⟩ = st j k := (hst j k hj hk).symm
      change σ ⟨j, k⟩ + (((jobs.map Prod.fst).get j).get k).1 ≤ _
      simp only [List.get_eq_getElem, List.getElem_map, hunit' j hj k hk]
      rw [e1, htime j hj k hk]
      omega
    · have hk : jobs[(j : ℕ)].1.length - 1 < ((toJobShop (jobs, K)).2.1.get j).length := by
        simp only [List.get_eq_getElem, List.getElem_map]
        omega
      refine Finset.le_sup_of_le (Finset.mem_univ ⟨_, hk⟩) ?_
      have e1 : σ ⟨j, ⟨_, hk⟩⟩ = st j (jobs[(j : ℕ)].1.length - 1) :=
        (hst j _ hj (by omega)).symm
      change _ ≤ σ ⟨j, ⟨_, hk⟩⟩ + (((jobs.map Prod.fst).get j).get ⟨_, hk⟩).1
      simp only [List.get_eq_getElem, List.getElem_map,
        hunit' j hj (jobs[(j : ℕ)].1.length - 1) (by omega)]
      rw [e1, htime j hj (jobs[(j : ℕ)].1.length - 1) (by omega)]
      omega
  have hTK : ∑ j ∈ Finset.range jobs.length, C j ≤ K := by
    have h1 : ∑ j : Fin (toJobShop (jobs, K)).2.1.length, completionTime (jobs, K) σ j =
        ∑ j : Fin (toJobShop (jobs, K)).2.1.length, C j :=
      Finset.sum_congr rfl fun j _ => hct j
    rw [h1, Fin.sum_univ_eq_sum_range C] at hsumK
    simpa using hsumK
  -- The certificate.
  let slots : Fin jobs.length → List (ℕ × ℕ) := fun j =>
    (List.finRange (jobs[j.1]'j.isLt).1.length).map fun (k : Fin (jobs[j.1]'j.isLt).1.length) =>
      (((jobs[j.1]'j.isLt).1[k.1]'k.isLt).2, st j.1 k.1)
  let rows : List (ℕ × ℕ × List (ℕ × ℕ)) :=
    (List.finRange jobs.length).map fun (j : Fin jobs.length) =>
      (∑ i ∈ Finset.range j.1, C i, C j.1, slots j)
  have hrows : rows.length = jobs.length := by simp [rows]
  have hrow (j : ℕ) (hj : j < rows.length) :
      rows[j] = (∑ i ∈ Finset.range j, C i, C j, slots ⟨j, hrows ▸ hj⟩) := by
    simp only [rows, List.getElem_map, List.getElem_finRange, Fin.cast_mk]
  have hslen (j : Fin jobs.length) : (slots j).length = jobs[(j : ℕ)].1.length := by
    simp [slots]
  have hslot (j : Fin jobs.length) (k : ℕ) (hk : k < (slots j).length) :
      (slots j)[k] = (((jobs[(j : ℕ)]'j.isLt).1[k]'(hslen j ▸ hk)).2, st j k) := by
    simp only [slots, List.getElem_map, List.getElem_finRange, Fin.val_cast]
  refine ⟨(rows, ∑ j ∈ Finset.range jobs.length, C j), ⟨?_, ?_, ?_, hTK, ?_⟩, ?_⟩
  · rw [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨hrows.symm, ?_⟩
    rw [zip_all (fun job row => jobRow job row) hrows.symm]
    intro j hj
    rw [jobRow_iff, hrow j (by omega)]
    refine ⟨hne' j hj, (hslen ⟨j, hj⟩).symm, fun k hk => ⟨hunit' j hj k hk, hmach' j hj k hk, ?_⟩,
      hchain' j hj, st j 0, hrel' j 0 hj (hne' j hj), fun k hk => ?_, hC j hj⟩
    · simp only [hslot]
    · simp only [hslot]
      exact htime j hj k (by rw [hslen] at hk; exact hk)
  · intro ρ hρ
    rcases Nat.eq_zero_or_pos jobs.length with h0 | hpos
    · have : rows = [] := List.eq_nil_of_length_eq_zero (by omega)
      simp [this] at hρ
    · have h0' : 0 < rows.length := by omega
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem h0', Option.mem_def,
        Option.some.injEq] at hρ
      subst hρ
      rw [hrow 0 (by omega)]
      simp
  · simp only [totalsOk]
    rcases Nat.eq_zero_or_pos jobs.length with h0 | hpos
    · simp [hrows, h0]
    · have hrl : 0 < rows.length := by omega
      simp only [hrl, decide_true, Bool.not_true, Bool.false_or, Bool.and_eq_true,
        decide_eq_true_eq]
      refine ⟨by simp; omega, ?_⟩
      rw [shift_all (fun ρ ρ' => decide (ρ'.1 = ρ.1 + ρ.2.1)) _ rows hrl]
      simp only [decide_eq_true_eq]
      refine ⟨fun k hk => ?_, ?_⟩
      · rw [hrow k (by omega), hrow (k + 1) hk, Finset.sum_range_succ]
      · rw [hrow _ (by omega)]
        dsimp only
        rw [← Finset.sum_range_succ, Nat.sub_add_cancel hrl, hrows]
  · simp only [apart, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      Bool.and_eq_false_imp, decide_eq_false_iff_not]
    intro ρ hρ ρ' hρ'
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hρ
    obtain ⟨j', hj', rfl⟩ := List.mem_iff_getElem.1 hρ'
    by_cases hjj : j = j'
    · subst hjj
      exact Or.inl rfl
    · refine Or.inr fun s hs s' hs' hm ht => hjj ?_
      rw [hrow j hj] at hs
      rw [hrow j' hj'] at hs'
      dsimp only at hs hs'
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hs
      obtain ⟨k', hk', rfl⟩ := List.mem_iff_getElem.1 hs'
      rw [hslot _ k hk, hslot _ k' hk'] at hm ht
      exact hinj' j j' k k' (by omega) (by omega) _ _ hm ht
  · -- The length of the certificate.
    set y := (bitEncode (jobs, K)).length + 1
    have hjobs : (bitEncode jobs).length ≤ y :=
      (PolyRaw.length_encode_fst_le (jobs, K)).trans (Nat.le_succ _)
    have hn : jobs.length ≤ y := (PolyRaw.length_le_encode_list jobs).trans hjobs
    have hK : K.size ≤ y := by
      rw [← BinaryNatEncoding.length_bitEncode]
      exact (PolyRaw.length_encode_snd_le (jobs, K)).trans (Nat.le_succ _)
    have hlen (j : ℕ) (hj : j < jobs.length) : jobs[j].1.length ≤ y :=
      (PolyRaw.length_le_encode_list jobs[j].1).trans <|
        (PolyRaw.length_encode_fst_le jobs[j]).trans <|
          (PolyRaw.length_encode_mem_le (List.getElem_mem hj)).trans hjobs
    have hsz {m : ℕ} (hm : m ≤ K) : m.size ≤ y := (Nat.size_le_size hm).trans hK
    have hCT (j : ℕ) (hj : j < jobs.length) : C j ≤ ∑ i ∈ Finset.range jobs.length, C i :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hj)
    have hPT (j : ℕ) (hj : j ≤ jobs.length) :
        ∑ i ∈ Finset.range j, C i ≤ ∑ i ∈ Finset.range jobs.length, C i :=
      Finset.sum_le_sum_of_subset (Finset.range_mono hj)
    have hrowlen : ∀ ρ ∈ rows, (bitEncode ρ).length ≤ 2 * y ^ 2 + 15 * y + 2 := by
      intro ρ hρ
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hρ
      have hjn : j < jobs.length := by omega
      rw [hrow j hj]
      have hslotlen : ∀ q ∈ slots ⟨j, hjn⟩, (bitEncode q).length ≤ y + 5 := by
        intro q hq
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hq
        rw [hslot _ k hk]
        have hk' : k < jobs[j].1.length := by rw [hslen] at hk; exact hk
        simp only [PolyRaw.length_encode_prod, BinaryNatEncoding.length_bitEncode]
        have h2 : jobs[j].1[k].2.size ≤ 2 := by
          rcases hmach' j hjn k hk' with h | h <;> rw [h] <;> decide
        have h3 : (st j k).size ≤ y := by
          refine hsz (le_trans ?_ ((hCT j hjn).trans hTK))
          rw [hC j hjn, htime j hjn k hk']
          omega
        omega
      have hsl := PolyRaw.length_encode_list_le _ _ hslotlen
      have hsll : (slots ⟨j, hjn⟩).length ≤ y := by
        rw [hslen]
        exact hlen j hjn
      simp only [PolyRaw.length_encode_prod, BinaryNatEncoding.length_bitEncode]
      have h1 := hsz ((hPT j hjn.le).trans hTK)
      have h2 := hsz ((hCT j hjn).trans hTK)
      have h3 := Nat.mul_le_mul_right (2 * (y + 5) + 1) hsll
      nlinarith
    have hrs := PolyRaw.length_encode_list_le _ _ hrowlen
    have hT := hsz hTK
    simp only [PolyRaw.length_encode_prod, BinaryNatEncoding.length_bitEncode]
    have hry : rows.length ≤ y := hrows ▸ hn
    have h4 := Nat.mul_le_mul_right (2 * (2 * y ^ 2 + 15 * y + 2) + 1) hry
    have hy1 : 1 ≤ y := by omega
    nlinarith

/-! ### Membership -/

-- A missing first row imposes no condition on the initial sum.
private def checkWitness (z : TwoMachineUnitNoWaitJobShopReleaseTotalCompletionInstance × Witness) :
    Bool :=
  let i := z.1
  let c := z.2
  (decide (i.1.length = c.1.length) && (i.1.zip c.1).all fun p => jobRow p.1 p.2) &&
    decide ((c.1.headD (0, 0, [])).1 = 0) && totalsOk c.1 c.2 && decide (c.2 ≤ i.2) && apart c.1

private theorem checkWitness_iff (i : TwoMachineUnitNoWaitJobShopReleaseTotalCompletionInstance)
    (c : Witness) : checkWitness (i, c) = true ↔ Accepts i c := by
  obtain ⟨_ | ⟨ρ, rest⟩, T⟩ := c <;> simp [checkWitness, Accepts, and_assoc]

-- The bit-string verifier used by `mem_NP_of_polyRaw`, exposed here for the encoding tests.
private def checks (z : List Bool) : Bool := (bitDecode z).elim false checkWitness

private def verifier (q : List Bool × List Bool) : Bool := checks (delimit q.1 ++ q.2)

private theorem checks_iff {z : List Bool}
    {i : TwoMachineUnitNoWaitJobShopReleaseTotalCompletionInstance} {c : Witness}
    (h : bitDecode z = some (i, c)) : checks z = true ↔ Accepts i c := by
  rw [checks, h]
  exact checkWitness_iff i c

attribute [local fun_prop] PolyRaw.zip in
/-- **`J2|p_ij = 1; r_i; no-wait|ΣC_i` belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem twoMachineUnitNoWaitJobShopReleaseTotalCompletion_mem_NP :
    twoMachineUnitNoWaitJobShopReleaseTotalCompletionDec ∈ Cslib.Complexity.NP := by
  classical
  have hV : PolyRaw checkWitness := by
    unfold checkWitness jobRow totalsOk apart opSlot nextSlots follows
    simp only [← List.drop_one, ← Nat.not_lt, decide_not]
    fun_prop
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  have cl := polyCanonical_list (polyCanonical_prod cn cn)
  have dl := polyDecodable_list (polyDecodable_prod dn dn)
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧
      TwoMachineUnitNoWaitJobShopReleaseTotalCompletionFeasible i)
    (polyCanonical_prod (polyCanonical_list (polyCanonical_prod cl cn)) cn)
    (polyDecodable_prod (polyDecodable_list (polyDecodable_prod dl dn)) dn)
    (polyCanonical_prod (polyCanonical_list (polyCanonical_prod cn (polyCanonical_prod cn cl))) cn)
    (polyDecodable_prod (polyDecodable_list (polyDecodable_prod dn (polyDecodable_prod dn dl))) dn)
    (fun x => ?_) hV (fun i c h => sound ((checkWitness_iff i c).mp h))
    (Polynomial.C 80 * (Polynomial.X + 1) ^ 3) ?_
  · unfold twoMachineUnitNoWaitJobShopReleaseTotalCompletionDec
    cases bitDecode (α := TwoMachineUnitNoWaitJobShopReleaseTotalCompletionInstance) x <;> simp
  · rintro i ⟨hw, hf⟩
    obtain ⟨c, hc, hlen⟩ := exists_witness hw hf
    exact ⟨c, (checkWitness_iff i c).mpr hc, by simpa using hlen⟩

end MetaMathlibExt.Complexity.NPComplete.TwoMachineUnitNoWaitJobShopReleaseTotalCompletion
