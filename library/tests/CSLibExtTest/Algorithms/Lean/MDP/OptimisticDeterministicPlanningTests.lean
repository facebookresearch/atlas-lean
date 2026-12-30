/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Algorithms.Lean.MDP.OptimisticDeterministicPlanning
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.Set.Finite.List
import Mathlib.Data.Vector.Basic
import Mathlib.Data.Fintype.BigOperators

/-!
# Tests for optimistic planning in a deterministic simulator

The discount `γ = 0`; two runs that differ by a tie; no action, no expansion and one expansion; the
one near-optimal word of length `0`; one action, where every run goes straight down and both bounds
on the loss through the number of near-optimal words apply; the straight line with two actions,
`γ = 9/10` and `3` expansions; the straight line with `1000` expansions, against a planner that
expands the words level by level.
-/

namespace CSLibExtTest.Algorithms.Lean.MarkovDecision.OptimisticDeterministicPlanningTests

open Finset Cslib.Algorithms.Lean.MarkovDecision.OptimisticDeterministicPlanning

/-! ## The discount `γ = 0` -/

/-- For `γ = 0`, every expanded word of positive length has a collected reward at least the best
value: `γ ^ |w| = 0` for `|w| ≥ 1`. -/
example {A : Type*} {ρ : List A → ℝ} (hρ : ∀ w, ρ w ∈ Set.Icc (0 : ℝ) 1) {n : ℕ}
    {e : ℕ → List A} (hrun : IsOptimisticRun ρ 0 n e) {t : ℕ} (ht : t < n)
    (hne : e t ≠ []) : bestValue ρ 0 - collected ρ 0 (e t) ≤ 0 := by
  have h := expanded_words_promising hρ le_rfl one_pos hrun ht
  rwa [zero_pow (by simpa using hne), zero_div] at h

/-- For `γ = 0`, the root has the bound `0 ^ 0 / (1 - 0) = 1`. -/
example {A : Type*} {ρ : List A → ℝ} (hρ : ∀ w, ρ w ∈ Set.Icc (0 : ℝ) 1) {n : ℕ}
    {e : ℕ → List A} (hrun : IsOptimisticRun ρ 0 n e) {t : ℕ} (ht : t < n) (h0 : e t = []) :
    bestValue ρ 0 - collected ρ 0 (e t) ≤ 1 := by
  have h := expanded_words_promising hρ le_rfl one_pos hrun ht
  simpa [h0] using h

/-! ## Two runs that differ by a tie -/

/-- With every reward `0`, the collected reward of every word is `0`. -/
theorem collected_zero {A : Type*} (γ : ℝ) (w : List A) :
    collected (fun _ => (0 : ℝ)) γ w = 0 := by
  simp [collected]

/-- The run that expands the root, then the word `true`. -/
def eTrue : ℕ → List Bool := fun t => if t = 0 then [] else [true]

/-- The run that expands the root, then the word `false`. -/
def eFalse : ℕ → List Bool := fun t => if t = 0 then [] else [false]

/-- For every word `x` of one action, expanding the root and then `x` is a run with budget `2`
when every reward is `0`: the two leaves `true` and `false` tie. -/
theorem isOptimisticRun_tie (x : Bool) :
    IsOptimisticRun (fun _ => (0 : ℝ)) (1 / 2) 2 fun t => if t = 0 then [] else [x] := by
  intro t ht
  interval_cases t
  · refine ⟨⟨mem_wordTree.2 (Or.inl rfl), fun a ha => ?_⟩, fun w hw => ?_⟩
    · obtain ⟨s, hs, -⟩ := append_mem_wordTree.1 ha
      omega
    · rcases mem_wordTree.1 hw.1 with rfl | ⟨s, hs, -⟩
      · simp
      · omega
  · refine ⟨⟨mem_wordTree.2 (Or.inr ⟨0, by norm_num, x, by simp⟩), fun a ha => ?_⟩,
      fun w hw => ?_⟩
    · obtain ⟨s, hs, hes⟩ := append_mem_wordTree.1 ha
      obtain rfl : s = 0 := by omega
      simp at hes
    · rcases mem_wordTree.1 hw.1 with rfl | ⟨s, hs, b, rfl⟩
      · exact absurd (append_mem_wordTree.2 ⟨0, by norm_num, by simp⟩) (hw.2 x)
      · obtain rfl : s = 0 := by omega
        simp [optimisticBound, collected_zero]

/-- Both runs exist and are different, and in each of them the word expanded second has optimistic
bound at least the best value. -/
example : IsOptimisticRun (fun _ => (0 : ℝ)) (1 / 2) 2 eTrue ∧
    IsOptimisticRun (fun _ => (0 : ℝ)) (1 / 2) 2 eFalse ∧ eTrue 1 ≠ eFalse 1 ∧
    bestValue (fun _ : List Bool => (0 : ℝ)) (1 / 2) -
      collected (fun _ : List Bool => (0 : ℝ)) (1 / 2) (eTrue 1) ≤ 1 ∧
    bestValue (fun _ : List Bool => (0 : ℝ)) (1 / 2) -
      collected (fun _ : List Bool => (0 : ℝ)) (1 / 2) (eFalse 1) ≤ 1 := by
  have key : ∀ x : Bool, bestValue (fun _ : List Bool => (0 : ℝ)) (1 / 2) -
      collected (fun _ : List Bool => (0 : ℝ)) (1 / 2) (if 1 = 0 then [] else [x]) ≤ 1 :=
    fun x => by
      have h := expanded_words_promising (fun _ => ⟨le_rfl, zero_le_one⟩) (by norm_num)
        (by norm_num) (isOptimisticRun_tie x) (t := 1) (by norm_num)
      have e1 : (1 / 2 : ℝ) ^ (if 1 = 0 then ([] : List Bool) else [x]).length / (1 - 1 / 2) = 1 :=
        by norm_num
      linarith
  exact ⟨isOptimisticRun_tie true, isOptimisticRun_tie false, by decide, key true, key false⟩

/-! ## No action, no expansion, one expansion -/

/-- **With no action the root is expanded at every step**: the constant sequence of empty words is a
run with budget `2`, its largest expanded depth is `0`, at most one word of length `0` is
near-optimal, and `2 ≤ 1` is false, so `card_le_sum_nearOptimalCount` needs an action. -/
example (ρ : List Empty → ℝ) (hρ : ∀ w, ρ w ∈ Set.Icc (0 : ℝ) 1) :
    IsOptimisticRun ρ (1 / 2) 2 (fun _ => []) ∧
    maxExpandedDepth (fun _ => ([] : List Empty)) 2 = 0 ∧
    nearOptimalCount ρ (1 / 2) 0 ≤ 1 ∧
    ¬ 2 ≤ ∑ d ∈ range (maxExpandedDepth (fun _ => ([] : List Empty)) 2 + 1),
      nearOptimalCount ρ (1 / 2) d ∧
    bestValue ρ (1 / 2) - collected ρ (1 / 2) [] ≤ (1 / 2) ^ 0 / (1 - 1 / 2) := by
  have hnil : ∀ w : List Empty, w = [] := fun w => by
    cases w with
    | nil => rfl
    | cons a _ => exact a.elim
  have hrun : IsOptimisticRun ρ (1 / 2) 2 (fun _ => []) := fun t _ =>
    ⟨⟨mem_wordTree.2 (Or.inl rfl), fun a => a.elim⟩, fun w _ => by rw [hnil w]⟩
  have hd : maxExpandedDepth (fun _ => ([] : List Empty)) 2 = 0 := by
    simp [maxExpandedDepth]
  have hN : nearOptimalCount ρ (1 / 2) 0 ≤ 1 :=
    (Set.ncard_le_ncard (t := {[]}) (fun w _ => hnil w)
      (Set.finite_singleton _)).trans (Set.ncard_singleton _).le
  refine ⟨hrun, hd, hN, ?_, ?_⟩
  · rw [hd, zero_add, sum_range_one]
    omega
  · exact expanded_words_promising hρ (by norm_num) (by norm_num) hrun (t := 0) (by norm_num)

/-- For `n = 0` the count of `card_le_sum_nearOptimalCount` says nothing: `0 ≤ N_0`. -/
example {A : Type*} [Finite A] [Nonempty A] {ρ : List A → ℝ} (hρ : ∀ w, ρ w ∈ Set.Icc (0 : ℝ) 1)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (e : ℕ → List A) :
    maxExpandedDepth e 0 = 0 ∧
    0 ≤ ∑ d ∈ range (maxExpandedDepth e 0 + 1), nearOptimalCount ρ γ d :=
  ⟨by simp [maxExpandedDepth],
    card_le_sum_nearOptimalCount (e := e) hρ hγ0 hγ1 fun _ ht => absurd ht (Nat.not_lt_zero _)⟩

/-- For `n = 1` the run expands the root, `d_1 = 0`, and `loss_le` gives the bound
`γ ^ 0 / (1 - γ) = 1 / (1 - γ)`. -/
example {A : Type*} {ρ : List A → ℝ} (hρ : ∀ w, ρ w ∈ Set.Icc (0 : ℝ) 1) {γ : ℝ} (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) {e : ℕ → List A} (hrun : IsOptimisticRun ρ γ 1 e) {w : List A}
    (hw : w ∈ wordTree e 1) (hmax : ∀ v ∈ wordTree e 1, collected ρ γ v ≤ collected ρ γ w) :
    e 0 = [] ∧ bestValue ρ γ - collected ρ γ w ≤ 1 / (1 - γ) := by
  have h0 : e 0 = [] := by
    rcases mem_wordTree.1 (hrun 0 one_pos).1.1 with h | ⟨s, hs, -⟩
    · exact h
    · omega
  have hd : maxExpandedDepth e 1 = 0 := by simp [maxExpandedDepth, h0]
  have h := ((loss_le hρ hγ0 hγ1 le_rfl hrun).2 w hw hmax).1
  rw [hd, pow_zero] at h
  exact ⟨h0, h⟩

/-- **There is exactly one near-optimal word of length `0`**, for rewards in `[0, 1]` and
`0 ≤ γ < 1`: the empty word, whose optimistic bound `1 / (1 - γ)` is at least the best value. The
root alone is a run with budget `1`. -/
theorem nearOptimalCount_zero {A : Type*} {ρ : List A → ℝ} (hρ : ∀ w, ρ w ∈ Set.Icc (0 : ℝ) 1)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) : nearOptimalCount ρ γ 0 = 1 := by
  have he : IsOptimisticRun ρ γ 1 (fun _ => []) := fun t ht => by
    obtain rfl : t = 0 := by omega
    refine ⟨⟨mem_wordTree.2 (Or.inl rfl), fun a ha => ?_⟩, fun w hw => ?_⟩
    · obtain ⟨s, hs, -⟩ := append_mem_wordTree.1 ha
      omega
    · rcases mem_wordTree.1 hw.1 with rfl | ⟨s, hs, -⟩
      · exact le_rfl
      · omega
  have h := expanded_words_promising hρ hγ0 hγ1 he one_pos
  have hset : {w : List A | w.length = 0 ∧
      bestValue ρ γ - collected ρ γ w ≤ γ ^ 0 / (1 - γ)} = {[]} := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, List.length_eq_zero_iff]
    exact ⟨fun hw => hw.1, fun hw => ⟨hw, by rw [hw]; exact h⟩⟩
  rw [nearOptimalCount, hset, Set.ncard_singleton]

/-! ## One action -/

section OneAction

variable {ρ : List Unit → ℝ} {γ : ℝ}

/-- A word of the only action `()` is `()` repeated its length times. -/
theorem eq_replicate (w : List Unit) : w = List.replicate w.length () :=
  List.eq_replicate_iff.2 ⟨rfl, fun _ _ => rfl⟩

/-- With one action, every run expands the word of `t` actions at step `t`. -/
theorem run_unit {n : ℕ} {e : ℕ → List Unit} (hrun : IsOptimisticRun ρ γ n e) :
    ∀ t < n, e t = List.replicate t () := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro htn
    have hleaf := (hrun t htn).1
    -- `e t` has length `j ≤ t`; if `j < t`, it was expanded at step `j`.
    obtain ⟨j, hj, hjt⟩ : ∃ j ≤ t, e t = List.replicate j () := by
      rcases mem_wordTree.1 hleaf.1 with h0 | ⟨s, hs, a, hsa⟩
      · exact ⟨0, Nat.zero_le t, h0⟩
      · refine ⟨s + 1, hs, ?_⟩
        rw [← hsa, ih s hs (by omega), List.replicate_succ']
    rcases hj.lt_or_eq with hlt | rfl
    · exact absurd (append_mem_wordTree.2 ⟨j, hlt, by rw [hjt, ih j hlt (by omega)]⟩)
        (hleaf.2 ())
    · exact hjt

/-- With one action, there is at most one near-optimal word of each length. -/
theorem nearOptimalCount_unit_le_one (d : ℕ) : nearOptimalCount ρ γ d ≤ 1 := by
  refine (Set.ncard_le_ncard (t := {List.replicate d ()}) (fun w hw => ?_)
    (Set.finite_singleton _)).trans (Set.ncard_singleton _).le
  rw [Set.mem_singleton_iff, eq_replicate w, hw.1]

/-- The collected reward along the word of `j` actions does not decrease as `j` grows. -/
theorem collected_replicate_mono (hρ : ∀ w, ρ w ∈ Set.Icc (0 : ℝ) 1) (hγ0 : 0 ≤ γ) {j m : ℕ}
    (hjm : j ≤ m) :
    collected ρ γ (List.replicate j ()) ≤ collected ρ γ (List.replicate m ()) := by
  have key : ∀ k, collected ρ γ (List.replicate k ()) =
      ∑ i ∈ range k, γ ^ i * ρ (List.replicate (i + 1) ()) := fun k => by
    rw [collected, List.length_replicate]
    refine sum_congr rfl fun i hi => ?_
    rw [List.take_replicate, min_eq_left (by simp at hi; omega)]
  rw [key, key]
  exact sum_le_sum_of_subset_of_nonneg (range_subset_range.2 hjm)
    fun i _ _ => mul_nonneg (pow_nonneg hγ0 i) (hρ _).1

/-- **With one action, rewards in `[0, 1]`, `0 < γ < 1` and `n ≥ 1` expansions, the word of `n`
actions is in the tree and loses at most `γ ^ (n - 1) / (1 - γ)`.** Both bounds of
`loss_of_nearOptimalCount_le` apply with `C = 1` (and `κ = 2` for the second), since
`nearOptimalCount ρ γ d ≤ 1`, and `n ≤ d_n + 1` by `card_le_sum_nearOptimalCount`. -/
example (hρ : ∀ w, ρ w ∈ Set.Icc (0 : ℝ) 1) (hγ0 : 0 < γ) (hγ1 : γ < 1) {n : ℕ} (hn : 1 ≤ n)
    {e : ℕ → List Unit} (hrun : IsOptimisticRun ρ γ n e) :
    n ≤ maxExpandedDepth e n + 1 ∧
    bestValue ρ γ - collected ρ γ (List.replicate n ()) ≤ γ ^ ((n : ℝ) - 1) / (1 - γ) ∧
    bestValue ρ γ - collected ρ γ (List.replicate n ()) ≤
      (n * (2 - 1) / (1 * 2)) ^ (Real.log γ / Real.log 2) / (1 - γ) := by
  have he := run_unit hrun
  -- The word of `n` actions is the child of the word expanded last.
  have hw : List.replicate n () ∈ wordTree e n := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [List.replicate_succ']
    exact append_mem_wordTree.2 ⟨k, by omega, he k (by omega)⟩
  -- It has the largest collected reward in the tree.
  have hmax : ∀ v ∈ wordTree e n,
      collected ρ γ v ≤ collected ρ γ (List.replicate n ()) := fun v hv => by
    rw [eq_replicate v]
    refine collected_replicate_mono hρ hγ0.le ?_
    rcases mem_wordTree.1 hv with rfl | ⟨s, hs, a, rfl⟩
    · exact Nat.zero_le n
    · simp only [List.length_append, List.length_singleton, he s hs, List.length_replicate]
      omega
  have hcount := card_le_sum_nearOptimalCount hρ hγ0.le hγ1 hrun
  have hsum : ∑ d ∈ range (maxExpandedDepth e n + 1), nearOptimalCount ρ γ d ≤
      maxExpandedDepth e n + 1 := by
    calc _ ≤ ∑ _d ∈ range (maxExpandedDepth e n + 1), 1 :=
          sum_le_sum fun d _ => nearOptimalCount_unit_le_one d
      _ = _ := by simp
  obtain ⟨h1, h2⟩ := loss_of_nearOptimalCount_le hρ hγ0 hγ1 hn hrun hw hmax
  have h1' := h1 1 nearOptimalCount_unit_le_one
  rw [Nat.cast_one, div_one] at h1'
  refine ⟨hcount.trans hsum, h1', h2 1 2 one_lt_two fun d => ?_⟩
  have := nearOptimalCount_unit_le_one (ρ := ρ) (γ := γ) d
  have h2d : (1 : ℝ) ≤ 2 ^ d := one_le_pow₀ one_le_two
  have : (nearOptimalCount ρ γ d : ℝ) ≤ 1 := by exact_mod_cast this
  linarith

end OneAction

/-! ## Every action count bounds the near-optimal words -/

/-- With `K` actions there are `K ^ d` words of length `d`, so at most `K ^ d` near-optimal ones. -/
theorem nearOptimalCount_le_pow {A : Type*} [Fintype A] (ρ : List A → ℝ) (γ : ℝ) (d : ℕ) :
    nearOptimalCount ρ γ d ≤ Fintype.card A ^ d := by
  have hrange : {w : List A | w.length = d} = Set.range fun v : List.Vector A d => v.toList := by
    ext w
    exact ⟨fun hw => ⟨⟨w, hw⟩, rfl⟩, fun ⟨v, hv⟩ => hv ▸ v.toList_length⟩
  have hcard : {w : List A | w.length = d}.ncard = Fintype.card A ^ d := by
    rw [hrange, Set.ncard_range_of_injective List.Vector.toList_injective, Nat.card_eq_fintype_card,
      card_vector]
  rw [← hcard]
  exact Set.ncard_le_ncard (fun w hw => hw.1) (List.finite_length_eq A d)

/-- **With `K ≥ 2` actions, rewards in `[0, 1]`, `0 < γ < 1` and `n ≥ 1` expansions, a word `w` of
the tree of largest collected reward has `V* - u(w) ≤ (n (K - 1) / K) ^ (log γ / log K) / (1 - γ)`,
of order `n ^ (-log(1/γ) / log K)`: the second bound of `loss_of_nearOptimalCount_le` with `C = 1`
and `κ = K`, since every `N_d ≤ K ^ d`.** -/
example {A : Type*} [Fintype A] (hK : 2 ≤ Fintype.card A) {ρ : List A → ℝ}
    (hρ : ∀ w, ρ w ∈ Set.Icc (0 : ℝ) 1) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) {n : ℕ} (hn : 1 ≤ n)
    {e : ℕ → List A} (hrun : IsOptimisticRun ρ γ n e) {w : List A} (hw : w ∈ wordTree e n)
    (hmax : ∀ v ∈ wordTree e n, collected ρ γ v ≤ collected ρ γ w) :
    bestValue ρ γ - collected ρ γ w ≤
      (n * ((Fintype.card A : ℝ) - 1) / (1 * Fintype.card A)) ^
        (Real.log γ / Real.log (Fintype.card A)) / (1 - γ) := by
  have : Nonempty A := Fintype.card_pos_iff.1 (by omega)
  have hK' : (1 : ℝ) < Fintype.card A := by exact_mod_cast (by omega : 1 < Fintype.card A)
  refine (loss_of_nearOptimalCount_le hρ hγ0 hγ1 hn hrun hw hmax).2 1 _ hK' fun d => ?_
  rw [one_mul]
  exact_mod_cast nearOptimalCount_le_pow ρ γ d

/-! ## The straight line -/

/-- The rewards of the straight line with the action `false`: `1` as long as only `false` is
played. -/
noncomputable def line : List Bool → ℝ := {w | ∀ x ∈ w, x = false}.indicator 1

/-- **On the straight line with `γ = 9/10`, the run with budget `3` expands the root, `false` and
`false false`; the best value is `10`, the word `false false false` of its tree loses
`729/100`, and `loss_le` bounds the loss of the word expanded last by `(9/10)^2/(1/10)`.** -/
example : IsOptimisticRun line (9 / 10) 3 (fun t => List.replicate t false) ∧
    (fun t => List.replicate t false) 2 = [false, false] ∧
    bestValue line (9 / 10) = 10 ∧
    bestValue line (9 / 10) - collected line (9 / 10) (List.replicate 3 false) = 729 / 100 ∧
    maxExpandedDepth (fun t => List.replicate t false) 3 = 2 ∧
    bestValue line (9 / 10) - collected line (9 / 10) [false, false] ≤
      (9 / 10) ^ 2 / (1 - 9 / 10) := by
  obtain ⟨hbest, hrun, -, hgap, -⟩ := straight_line (γ := 9 / 10) false (by norm_num) (by norm_num)
  have hbest' : bestValue line (9 / 10) = 1 / (1 - 9 / 10) := hbest
  have hgap' : bestValue line (9 / 10) - collected line (9 / 10) (List.replicate 3 false) =
      (9 / 10) ^ 3 / (1 - 9 / 10) := hgap 3
  have hrun' : IsOptimisticRun line (9 / 10) 3 fun t => List.replicate t false := hrun 3
  have hd : maxExpandedDepth (fun t => List.replicate t false) 3 = 2 := by
    simp only [maxExpandedDepth, List.length_replicate]
    decide
  refine ⟨hrun', rfl, by rw [hbest']; norm_num, by rw [hgap']; norm_num, hd, ?_⟩
  have hρ : ∀ w, line w ∈ Set.Icc (0 : ℝ) 1 := fun w => by
    simp only [line, Set.indicator, Set.mem_ofPred_eq, Pi.one_apply]
    split_ifs <;> norm_num
  obtain ⟨t, ht, hlen, hloss⟩ := (loss_le hρ (by norm_num) (by norm_num) (by norm_num) hrun').1
  rw [hd] at hlen hloss
  have ht2 : t = 2 := by simpa using hlen
  subst ht2
  exact hloss

set_option exponentiation.threshold 1100 in
/-- **With `1000` expansions, the optimistic planner on the straight line with `γ = 9/10` finds the
word of `1000` actions `false`, which loses `0.9 ^ 1000 / 0.1 < 2 · 10 ^ (-45)`.** -/
example {e : ℕ → List Bool} (hrun : IsOptimisticRun line (9 / 10) 1000 e) :
    List.replicate 1000 false ∈ wordTree e 1000 ∧
    bestValue line (9 / 10) - collected line (9 / 10) (List.replicate 1000 false) <
      2 / 10 ^ 45 := by
  obtain ⟨-, -, hruns, hgap, -⟩ :=
    straight_line (γ := 9 / 10) false (by norm_num) (by norm_num)
  refine ⟨?_, ?_⟩
  · rw [List.replicate_succ']
    exact append_mem_wordTree.2 ⟨999, by norm_num, hruns 1000 e hrun 999 (by norm_num)⟩
  · have hgap' : bestValue line (9 / 10) - collected line (9 / 10) (List.replicate 1000 false) =
        (9 / 10) ^ 1000 / (1 - 9 / 10) := hgap 1000
    rw [hgap']
    have h : ((5 * 9 ^ 1000 * 10 ^ 45 : ℕ) : ℝ) < ((10 ^ 1000 : ℕ) : ℝ) := by
      exact_mod_cast (by norm_num : (5 * 9 ^ 1000 * 10 ^ 45 : ℕ) < 10 ^ 1000)
    push_cast at h
    rw [div_lt_div_iff₀ (by norm_num) (by positivity), div_pow]
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    have h2 : (2 : ℝ) * (1 - 9 / 10) = 1 / 5 := by norm_num
    rw [h2]
    linarith

/-- **A planner that expands the words level by level, with `1000` expansions on the straight line
with two actions and `γ = 9/10`, has only words `w` with `V* - u(w) > 3.48` in its tree.** Its
expanded words have length at most `9`, since a word of length `10` comes after the
`2^10 - 1 = 1023` shorter words. -/
example {e : ℕ → List Bool}
    (hlevel : ∀ t < 1000, ∀ w : List Bool, w.length < (e t).length → ∃ s < t, e s = w) :
    ∀ w ∈ wordTree e 1000, 348 / 100 < bestValue line (9 / 10) - collected line (9 / 10) w := by
  obtain ⟨-, -, -, -, hfar⟩ := straight_line (γ := 9 / 10) false (by norm_num) (by norm_num)
  have hshort : ∀ t < 1000, (e t).length ≤ 9 := fun t ht => by
    by_contra hlong
    push Not at hlong
    have h1 := level_by_level e t (hlevel t ht)
    have h2 : ∑ i ∈ range 10, Fintype.card Bool ^ i ≤
        ∑ i ∈ range (e t).length, Fintype.card Bool ^ i :=
      sum_le_sum_of_subset_of_nonneg (range_subset_range.2 hlong) fun _ _ _ => Nat.zero_le _
    have h3 : ∑ i ∈ range 10, Fintype.card Bool ^ i = 1023 := by
      simp [Fintype.card_bool, sum_range_succ]
    omega
  intro w hw
  have hlen : w.length ≤ 10 := by
    rcases mem_wordTree.1 hw with rfl | ⟨s, hs, a, rfl⟩
    · simp
    · have := hshort s hs
      simp only [List.length_append, List.length_singleton]
      omega
  have : (9 / 10 : ℝ) ^ 10 / (1 - 9 / 10) ≤
      bestValue line (9 / 10) - collected line (9 / 10) w := hfar 10 w hlen
  have h10 : (348 / 100 : ℝ) < (9 / 10) ^ 10 / (1 - 9 / 10) := by norm_num
  linarith

end CSLibExtTest.Algorithms.Lean.MarkovDecision.OptimisticDeterministicPlanningTests
