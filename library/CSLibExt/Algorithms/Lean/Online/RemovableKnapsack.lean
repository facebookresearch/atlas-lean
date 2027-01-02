/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Real.GoldenRatio
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Online knapsack with and without removal: lower bounds for deterministic rules

Items arrive one at a time, each with a size in $(0, 1]$ that is also its value, and a rule decides
at once, without knowing the items to come, which items to hold in a knapsack of capacity $1$. It is
compared with the best set of all the items that fits. Without removal a rule may only add the new
item to the items it holds; with removal it may also discard held items, which then cannot come
back. Without removal, no deterministic rule holds a fixed share of the best value: two items can
make the best value more than any given multiple of what the rule holds. With removal, no
deterministic rule guarantees more than $1/\varphi$ of the best value, with the golden ratio
$\varphi = (1 + \sqrt5)/2$: three items suffice to beat any factor $\rho < \varphi$.

* `Rule`, `run`, `value`: a deterministic online rule, the items it holds at the end of a run with
  or without removal, and their total size.
* `exists_lt_without_removal`: for every deterministic rule without removal and every real number
  $R$, at most two items in $(0, 1]$ have a set that fits and is worth more than $R$ times what the
  rule holds at the end.
* `exists_lt_with_removal`: for every deterministic rule with removal and every $\rho < \varphi$, at
  most three items in $(0, 1]$ have a set that fits and is worth more than $\rho$ times what the
  rule holds at the end.

**Reading.** Without removal, the rule that takes every item that fits holds $1/10$ of the items
$1/10$ and $1$, against the best value $1$. With removal, the rule that keeps the largest item holds
$0.618$ of the items $0.618$, $0.392$ and $0.608$, whose last two fill the knapsack, and the rule
that keeps the newest item holds $0.392$ of the items $0.618$ and $0.392$, against $0.618$ (tests).

## References

* A. Marchetti-Spaccamela and C. Vercellis, *Stochastic on-line knapsack problems*, Mathematical
  Programming 68 (1995).
* K. Iwama and S. Taketomi, *Removable online knapsack problems*, ICALP 2002, Lecture Notes in
  Computer Science 2380 (2002).
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.Online.RemovableKnapsack

open Finset
open scoped goldenRatio

/-- **A deterministic online rule for the knapsack.** A rule gives, for the sizes of the earlier
items, the set of the items it holds, numbered $0, 1, 2, \dots$ by their arrival, and the size of
the new item, the set of items it holds next.

Source: introduced here, as notation, for the online knapsack of A. Marchetti-Spaccamela and C.
Vercellis, *Stochastic on-line knapsack problems*, Mathematical Programming 68 (1995). -/
abbrev Rule := List ℝ → Finset ℕ → ℝ → Finset ℕ

/-- **The items held after a run, with or without removal.** From the sizes of the earlier items,
the items to come and the set of items held, each new item is offered to the rule. Its choice is
carried out when it takes only held items and the new one, keeps every held item when removal is not
allowed, and fits in the capacity $1$; otherwise the rule keeps what it held. With removal an item
that is discarded cannot come back, since the next choice takes only held items and the new one.

Source: introduced here, as notation. -/
noncomputable def run (removal : Bool) (r : Rule) : List ℝ → List ℝ → Finset ℕ → Finset ℕ
  | _, [], H => H
  | past, x :: xs, H =>
    let H' := r past H x
    run removal r (past ++ [x]) xs
      (if H' ⊆ insert past.length H ∧ (removal = true ∨ H ⊆ H') ∧
          ∑ i ∈ H', (past ++ [x]).getD i 0 ≤ 1 then H' else H)

/-- **The value a rule holds at the end.** The total size of the items that the rule holds after all
the items of the list have arrived, starting with an empty knapsack.

Source: introduced here, as notation. -/
noncomputable def value (removal : Bool) (r : Rule) (xs : List ℝ) : ℝ :=
  ∑ i ∈ run removal r [] xs ∅, xs.getD i 0

-- One step of a run: the choice of the rule if it is allowed, else the items held before.
private noncomputable def step (removal : Bool) (r : Rule) (past : List ℝ) (H : Finset ℕ)
    (x : ℝ) : Finset ℕ :=
  if r past H x ⊆ insert past.length H ∧ (removal = true ∨ H ⊆ r past H x) ∧
      ∑ i ∈ r past H x, (past ++ [x]).getD i 0 ≤ 1 then r past H x else H

private lemma run_nil (removal : Bool) (r : Rule) (past : List ℝ) (H : Finset ℕ) :
    run removal r past [] H = H := rfl

private lemma run_cons (removal : Bool) (r : Rule) (past : List ℝ) (x : ℝ) (xs : List ℝ)
    (H : Finset ℕ) :
    run removal r past (x :: xs) H = run removal r (past ++ [x]) xs (step removal r past H x) :=
  rfl

-- A step takes only held items and the new one, keeps every held item without removal, and fits.
private lemma step_spec (removal : Bool) (r : Rule) (past : List ℝ) (H : Finset ℕ) (x : ℝ)
    (hH : ∑ i ∈ H, (past ++ [x]).getD i 0 ≤ 1) :
    step removal r past H x ⊆ insert past.length H ∧
      (removal = false → H ⊆ step removal r past H x) ∧
      ∑ i ∈ step removal r past H x, (past ++ [x]).getD i 0 ≤ 1 := by
  unfold step
  split_ifs with h
  · refine ⟨h.1, fun hr => ?_, h.2.2⟩
    rcases h.2.1 with h' | h'
    · simp [hr] at h'
    · exact h'
  · exact ⟨subset_insert _ _, fun _ => subset_rfl, hH⟩

-- The subsets of `{0, 1}` and of `{0, 2}`.
private lemma subset_cases {k : ℕ} (hk : k = 1 ∨ k = 2) {H : Finset ℕ} (h : H ⊆ {0, k}) :
    H = ∅ ∨ H = {0} ∨ H = {k} ∨ H = {0, k} := by
  have h' : H ∈ ({0, k} : Finset ℕ).powerset := mem_powerset.2 h
  rcases hk with rfl | rfl
  · rw [show ({0, 1} : Finset ℕ).powerset = {∅, {0}, {1}, {0, 1}} by decide] at h'
    simpa using h'
  · rw [show ({0, 2} : Finset ℕ).powerset = {∅, {0}, {2}, {0, 2}} by decide] at h'
    simpa using h'

-- The subsets of `{0}`.
private lemma subset_zero_cases {H : Finset ℕ} (h : H ⊆ {0}) : H = ∅ ∨ H = {0} :=
  Finset.subset_singleton_iff.1 h

/-- **For every deterministic rule without removal and every real number $R$, at most two items in
$(0, 1]$ have a set that fits and is worth more than $R$ times what the rule holds at the end.** Let
a rule add new items to the items it holds and never discard one. Then for every real number $R$
there is a list of at most two sizes in $(0, 1]$ and a set of these items of total size at most $1$
whose total size exceeds $R$ times the value the rule holds at the end.

Source: in substance, A. Marchetti-Spaccamela and C. Vercellis, *Stochastic on-line knapsack
problems*, Mathematical Programming 68 (1995). Derived here: the statement in this form. -/
theorem exists_lt_without_removal (r : Rule) (R : ℝ) :
    ∃ xs : List ℝ, xs.length ≤ 2 ∧ (∀ x ∈ xs, 0 < x ∧ x ≤ 1) ∧
      ∃ B ⊆ range xs.length, ∑ i ∈ B, xs.getD i 0 ≤ 1 ∧
        R * value false r xs < ∑ i ∈ B, xs.getD i 0 := by
  set ε : ℝ := 1 / (|R| + 2) with hε
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ 1 := by
    rw [hε, div_le_one (by positivity)]
    linarith [abs_nonneg R]
  have hRε : R * ε < 1 := by
    rw [hε, mul_one_div, div_lt_one (by positivity)]
    linarith [le_abs_self R]
  obtain ⟨h1sub, -, -⟩ := step_spec false r [] ∅ ε (by simp)
  rcases subset_zero_cases (by simpa using h1sub) with h1 | h1
  · -- the rule leaves the first item: it holds nothing
    refine ⟨[ε], by simp, by simp [hε0, hε1], {0}, by simp, by simp [hε1], ?_⟩
    simp [value, run_cons, run_nil, h1, hε0]
  · -- the rule takes the first item and cannot take the item of size 1
    obtain ⟨h2sub, h2keep, h2fit⟩ := step_spec false r [ε] {0} 1 (by simp [hε1])
    have h2 : step false r [ε] {0} 1 = {0} := by
      rcases subset_cases (Or.inl rfl) (by simpa [pair_comm] using h2sub) with h | h | h | h
      · rw [h] at h2keep; simp at h2keep
      · exact h
      · rw [h] at h2keep; simp at h2keep
      · rw [h] at h2fit; simp at h2fit; linarith
    refine ⟨[ε, 1], by simp, by simp [hε0, hε1], {1}, by simp, by simp, ?_⟩
    simp [value, run_cons, run_nil, h1, h2, hRε]

/-- **For every deterministic rule with removal and every $\rho < \varphi$, at most three items in
$(0, 1]$ have a set that fits and is worth more than $\rho$ times what the rule holds at the end.**
Let a rule add new items and discard held items, with the golden ratio $\varphi = (1 + \sqrt5)/2$.
Then for every real number $\rho < \varphi$ there is a list of at most three sizes in $(0, 1]$ and a
set of these items of total size at most $1$ whose total size exceeds $\rho$ times the value the
rule holds at the end.

Source: in substance, K. Iwama and S. Taketomi, *Removable online knapsack problems*, ICALP 2002,
Lecture Notes in Computer Science 2380 (2002). Derived here: the statement in this form. -/
theorem exists_lt_with_removal (r : Rule) {ρ : ℝ} (hρ : ρ < φ) :
    ∃ xs : List ℝ, xs.length ≤ 3 ∧ (∀ x ∈ xs, 0 < x ∧ x ≤ 1) ∧
      ∃ B ⊆ range xs.length, ∑ i ∈ B, xs.getD i 0 ≤ 1 ∧
        ρ * value true r xs < ∑ i ∈ B, xs.getD i 0 := by
  have hφ2 := Real.goldenRatio_sq
  have hφ1 := Real.one_lt_goldenRatio
  have hφ3 := Real.goldenRatio_lt_two
  have hφφ : φ * (φ - 1) = 1 := by rw [mul_sub, mul_one, ← sq, hφ2]; ring
  have hφ16 : (8 : ℝ) / 5 < φ := by
    by_contra h
    rw [not_lt] at h
    have : φ * (φ - 1) ≤ 8 / 5 * (φ - 1) := mul_le_mul_of_nonneg_right h (by linarith)
    linarith
  set ρ' := max ρ 0 with hρ'
  have hρ'0 : 0 ≤ ρ' := le_max_right _ _
  have hρ'φ : ρ' < φ := max_lt hρ (by linarith)
  have hρρ' : ρ ≤ ρ' := le_max_left _ _
  set ε : ℝ := (2 - φ) * (φ - ρ') / (2 * φ) with hε
  have hε0 : 0 < ε := by
    rw [hε]
    apply div_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  have hεle : ε ≤ (2 - φ) / 2 := by
    rw [hε, div_le_div_iff₀ (by linarith) (by norm_num)]
    have : (2 - φ) * (φ - ρ') ≤ (2 - φ) * φ := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith
  set a : ℝ := φ - 1 with ha
  set b : ℝ := 2 - φ + ε with hb
  set c : ℝ := φ - 1 - ε with hc
  have ha0 : 0 < a := by linarith
  have ha1 : a ≤ 1 := by linarith
  have hb0 : 0 < b := by linarith
  have hb1 : b ≤ 1 := by linarith
  have hc0 : 0 < c := by linarith
  have hc1 : c ≤ 1 := by linarith
  have hab : 1 < a + b := by linarith
  have hac : 1 < a + c := by linarith
  have hbc : b + c = 1 := by ring
  -- a value at most `a` is beaten by the total `1`
  have hval : ∀ v : ℝ, 0 ≤ v → v ≤ a → ρ * v < 1 := by
    intro v hv0 hva
    have : ρ' * v ≤ ρ' * a := mul_le_mul_of_nonneg_left hva hρ'0
    have : ρ' * a < 1 := by
      have : ρ' * (φ - 1) < φ * (φ - 1) := mul_lt_mul_of_pos_right hρ'φ (by linarith)
      rw [ha]
      linarith
    linarith [mul_le_mul_of_nonneg_right hρρ' hv0]
  -- holding the second item alone is beaten by the first item
  have hρb : ρ * b < a := by
    have h1 : ρ' * b < a := by
      have : ρ' * ε < (2 - φ) * (φ - ρ') := by
        rw [hε, mul_div_assoc', div_lt_iff₀ (by linarith)]
        have : 0 < (2 - φ) * (φ - ρ') := mul_pos (by linarith) (by linarith)
        have := mul_lt_mul_of_pos_left (show ρ' < 2 * φ by linarith) this
        linarith
      have e1 : ρ' * b = ρ' * (2 - φ) + ρ' * ε := by rw [hb]; ring
      have e2 : ρ' * (2 - φ) + (2 - φ) * (φ - ρ') = a := by rw [ha]; linear_combination (-1) * hφ2
      linarith
    linarith [mul_le_mul_of_nonneg_right hρρ' hb0.le]
  clear_value a b c ε ρ'
  have hA : 0 < a ∧ a ≤ 1 := ⟨ha0, ha1⟩
  have hB : 0 < b ∧ b ≤ 1 := ⟨hb0, hb1⟩
  have hC : 0 < c ∧ c ≤ 1 := ⟨hc0, hc1⟩
  obtain ⟨h1sub, -, -⟩ := step_spec true r [] ∅ a (by simp)
  rcases subset_zero_cases (by simpa using h1sub) with h1 | h1
  · refine ⟨[a], by simp, by simp only [List.forall_mem_cons]; exact ⟨hA, by simp⟩, {0}, by simp,
      by simp [ha1], ?_⟩
    simp [value, run_cons, run_nil, h1, ha0]
  obtain ⟨h2sub, -, h2fit⟩ := step_spec true r [a] {0} b (by simp [ha1])
  rcases subset_cases (Or.inl rfl) (by simpa [pair_comm] using h2sub) with h2 | h2 | h2 | h2
  · refine ⟨[a, b], by simp, by simp only [List.forall_mem_cons]; exact ⟨hA, hB, by simp⟩, {0},
      by simp, by simp [ha1], ?_⟩
    simp [value, run_cons, run_nil, h1, h2, ha0]
  · -- the rule keeps the first item: the third item fills the knapsack with the second
    obtain ⟨h3sub, -, h3fit⟩ := step_spec true r [a, b] {0} c (by simp [ha1])
    refine ⟨[a, b, c], by simp, by simp only [List.forall_mem_cons]; exact ⟨hA, hB, hC, by simp⟩,
      {1, 2}, by simp [subset_iff], by simp [hbc], ?_⟩
    have hsum : ∑ i ∈ ({1, 2} : Finset ℕ), [a, b, c].getD i 0 = 1 := by simp [hbc]
    rw [hsum]
    rcases subset_cases (Or.inr rfl) (by simpa [h2, pair_comm] using h3sub) with h3 | h3 | h3 | h3
    · simp [value, run_cons, run_nil, h1, h2, h3]
    · simp only [value, run_cons, run_nil, List.nil_append, List.cons_append, h1, h2, h3]
      simpa using hval a ha0.le le_rfl
    · simp only [value, run_cons, run_nil, List.nil_append, List.cons_append, h1, h2, h3]
      simpa using hval c hc0.le (by linarith)
    · rw [h3] at h3fit; simp at h3fit; linarith
  · refine ⟨[a, b], by simp, by simp only [List.forall_mem_cons]; exact ⟨hA, hB, by simp⟩, {0},
      by simp, by simp [ha1], ?_⟩
    simpa [value, run_cons, run_nil, h1, h2] using hρb
  · rw [h2] at h2fit; simp at h2fit; linarith

end Cslib.Algorithms.Lean.Online.RemovableKnapsack
