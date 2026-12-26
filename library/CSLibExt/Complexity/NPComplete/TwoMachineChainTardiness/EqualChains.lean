/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopChainsTardinessDefs
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Equal chains for a graph

Each vertex contributes one chain of unit jobs. For each edge the two possible marker
positions are consecutive. An endpoint uses the second position. The extra unit of work
at each such marker is offset by the terminal due date.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopChainsTardiness

open Finset

/-- An edge list on numbered vertices, with vertex count `n` and requested set size `k`.
The construction is defined even for parameters outside the graph encoding. -/
structure Shop where
  n : ℕ
  k : ℕ
  edges : List (ℕ × ℕ)

namespace Shop

variable (d : Shop)

/-- Number of edge windows. -/
def m := d.edges.length

/-- Length of all windows and the terminal job together. -/
def span := 2 * d.m + 1

/-- Allowance of `n * span` per marker and terminal job on a chain. -/
def allowance := (d.m + 1) * (d.n * d.span)

/-- Total of the individual allowances. -/
def slack := d.n * d.allowance

/-- Number of ordinary initial jobs on each chain. -/
def pad := d.slack + d.n * d.span + d.m + 1

/-- Number of jobs per vertex. -/
def len := d.pad + d.span

/-- Indicator of incidence of vertex number `v` with the edge at zero-based index `r`.
It vanishes outside the list. -/
def weight (v r : ℕ) : ℕ :=
  if ∃ e ∈ (d.edges.drop r).take 1, v = e.1 ∨ v = e.2 then 1 else 0

/-- Number of windows in which the later position is used. -/
def degree (v : ℕ) := ∑ r ∈ range d.m, d.weight v r

/-- A set selects at most one endpoint per edge. -/
def Compatible (S : Finset (Fin d.n)) : Prop :=
  ∀ r < d.m, ∑ v ∈ S, d.weight v r ≤ 1

/-- Zero-based position of a vertex's marker in window `r`. -/
def mark (v r : ℕ) := d.pad + 2 * r + d.weight v r

/-- Common deadline of the markers in window `r`. -/
def limit (r : ℕ) := d.k * (d.pad + 2 * r + 1) + 1

/-- Due date at zero-based position `j` in the chain of vertex number `v`. -/
def date (v j : ℕ) :=
  let r := (j - d.pad) / 2
  if j + 1 = d.len then d.k * d.len + d.degree v
  else if j = d.mark v r then d.limit r else d.n * d.len

/-- Reference cost at rank `k`, the first serial chain when `k < n`. -/
def fixedCost :=
  let h := d.m * (d.m - 1) / 2
  d.m * d.pad + 2 * h + 2 * d.k * (d.m * d.m - h) + d.len

/-- Total cost assigned to the serial suffix. -/
def budget :=
  let t := d.n - d.k
  t * d.fixedCost + (d.m + 1) * (t * (t - 1) / 2) * d.len

/-- Consecutive job identifiers are linked except at the ends of the chains. -/
def arcs :=
  ((List.range (d.n * d.len)).filter fun i => i % d.len + 1 < d.len).map fun i => (i, i + 1)

/-- One stage using both machines, with one equal-length chain per vertex. -/
def instanceOf : MultiprocessorTaskOpenShopChainsTardinessInstance :=
  (2, [[0, 1]], (List.range (d.n * d.len)).map fun i =>
    ([1], d.date (i / d.len) (i % d.len)), d.arcs, d.budget)

/-- Every incidence indicator is at most one. -/
theorem weight_le (v r : ℕ) : d.weight v r ≤ 1 := by
  unfold weight
  split <;> omega

/-- The terminal correction is at most the number of edges. -/
theorem degree_le (v : ℕ) : d.degree v ≤ d.m := by
  simpa [degree] using sum_le_sum (s := range d.m) (fun r _ => d.weight_le v r)

/-- For an edge index below `m`, its marker precedes the terminal job. -/
theorem mark_lt (v : ℕ) {r : ℕ} (hr : r < d.m) : d.mark v r < d.len - 1 := by
  unfold mark len span
  have := d.weight_le v r
  omega

/-- The window number is recovered from the marker's position. -/
theorem mark_div (v r : ℕ) : (d.mark v r - d.pad) / 2 = r := by
  unfold mark
  have := d.weight_le v r
  omega

/-- In-range markers have the prescribed common date. -/
theorem date_mark (v : ℕ) {r : ℕ} (hr : r < d.m) :
    d.date v (d.mark v r) = d.limit r := by
  have := d.mark_lt v hr
  simp [date, mark_div, show d.mark v r + 1 ≠ d.len by omega]

/-- Each chain has a terminal job, by `Nat.zero_lt_succ` applied to its last index. -/
theorem len_pos : 0 < d.len := Nat.zero_lt_succ (d.pad + 2 * d.m)

/-- The terminal date includes the incidence correction. -/
theorem date_last (v : ℕ) : d.date v (d.len - 1) = d.k * d.len + d.degree v := by
  simp [date, Nat.sub_add_cancel d.len_pos]

/-- An unmarked job before the terminal has the full horizon as its due date. -/
theorem date_other (v j : ℕ) (hj : j < d.len - 1)
    (h : ∀ r < d.m, j ≠ d.mark v r) : d.date v j = d.n * d.len := by
  simp only [date, ite_eq_right (show j + 1 ≠ d.len by omega)]
  split
  · rename_i he
    exfalso
    apply h _ _ he
    unfold mark at he
    unfold len span at hj
    omega
  · rfl

/-- Exact arc criterion in terms of a job identifier and its remainder. -/
theorem mem_arcs (i j : ℕ) :
    (i, j) ∈ d.arcs ↔ i < d.n * d.len ∧ i % d.len + 1 < d.len ∧ i + 1 = j := by
  simp [arcs, and_assoc]

/-- There are exactly `n * len` jobs. -/
theorem job_count : d.instanceOf.2.2.1.length = d.n * d.len := by simp [instanceOf]

/-- The output has two machines, one valid stage, unit jobs and disjoint chains. -/
theorem wellFormed : WellFormed d.instanceOf := by
  refine ⟨rfl, by simp [instanceOf, MultipurposeFlowShopPrecedenceMakespan.StagesWellFormed],
    by simp [instanceOf, UnitFlowShopPrecedenceMakespan.UnitJobs], ?_⟩
  rw [job_count]
  change F3UnitChainsLateJobs.ChainsWellFormed _ d.arcs
  have step {i j : ℕ} (h : (i, j) ∈ d.arcs) := ((d.mem_arcs i j).mp h).2.2
  refine ⟨(List.nodup_range.filter _).map (fun _ _ h => congrArg Prod.fst h), ?_, ?_, ?_, ?_⟩
  · rintro ⟨i, j⟩ h
    obtain ⟨hi, hr, rfl⟩ := (d.mem_arcs i j).mp h
    refine ⟨hi, ?_⟩
    have hl := (Nat.div_lt_iff_lt_mul d.len_pos).mpr hi
    have hq := Nat.mul_le_mul_left d.len hl
    rw [Nat.mul_succ, Nat.mul_comm d.len d.n] at hq
    have := Nat.div_add_mod i d.len
    dsimp
    omega
  · rintro ⟨a, b⟩ h ⟨i, j⟩ g e
    exact Prod.ext e ((step h).symm.trans ((congrArg Nat.succ e).trans (step g)))
  · rintro ⟨a, b⟩ h ⟨i, j⟩ g e
    exact Prod.ext (Nat.succ.inj ((step h).trans (e.trans (step g).symm))) e
  · intro i h
    suffices ∀ {x y}, Relation.TransGen (fun a b => (a, b) ∈ d.arcs) x y → x < y from
      (this h).false
    intro x y hxy
    induction hxy with
    | single h => exact Nat.le_of_eq (step h)
    | tail _ h ih => exact ih.trans (Nat.le_of_eq (step h))

end Shop

end MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopChainsTardiness
