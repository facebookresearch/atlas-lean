/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Planning.DeterministicSearch
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.FinEnum
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Depth-first iterative deepening

A pass tests the root, then searches the subtrees of its applicable actions in enumeration
order, stopping on the first goal. Successive passes restart at the initial state and use limits
`0, 1, …` up to an inclusive cap. The search tree counts different legal paths separately,
even if they reach the same state. The counter records nodes as they are generated and tested,
including each pass's root, not just nodes expanded to produce children.

This formalizes the shortest-length argument and generated-node count from Richard E. Korf,
*Depth-first iterative-deepening: an optimal admissible tree search*, Artificial Intelligence
27 (1985), 97–109, §4, pp. 100–101, proof of Theorem 4.2. The count includes the roots omitted
from the paper's sum. Neither memory usage nor asymptotic optimality is asserted here.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Planning.DeterministicSearch

variable {State : Type*} {P : Problem State}

/-- The number of applicable actions in a legal plan. -/
def Problem.Plan.length {s : State} : P.Plan s → Nat
  | .nil _ => 0
  | .cons _ p => p.length + 1

namespace IterativeDeepening

variable (P)

local instance : DecidablePred P.goal := P.goalDecidable

/-- Run depth-limited DFS from `s`, allowing at most `limit` actions. Test `s` even when
`limit = 0`, and, below the cutoff, visit each child's subtree before generating the next
child. Return the first solution and the number of generated nodes, including `s`. -/
def depthLimited (actions : ∀ s, FinEnum (P.Action s)) :
    (limit : Nat) → (s : State) → Option (P.Solution s) × Nat
  | 0, s => if h : P.goal s then (some ⟨.nil s, h⟩, 1) else (none, 1)
  | n + 1, s =>
    if h : P.goal s then (some ⟨.nil s, h⟩, 1)
    else
      let children := visitActions s (fun a => depthLimited actions n (P.step s a))
        (@FinEnum.toList _ (actions s))
      (children.1, 1 + children.2)
where
  /-- Visit child subtrees in order, stopping at the first success. -/
  visitActions (s : State)
      (visit : (a : P.Action s) → Option (P.Solution (P.step s a)) × Nat) :
      List (P.Action s) → Option (P.Solution s) × Nat
    | [] => (none, 0)
    | a :: rest =>
      let (answer, count) := visit a
      match answer with
      | some p => (some ⟨.cons a p.1, p.2⟩, count)
      | none =>
        let next := visitActions s visit rest
        (next.1, count + next.2)

private theorem searchActions_length_le (s : State)
    (visit : (a : P.Action s) → Option (P.Solution (P.step s a)) × Nat)
    (xs : List (P.Action s)) {n : Nat}
    (h : ∀ a p, (visit a).1 = some p → p.1.length ≤ n)
    {p : P.Solution s} (hp : (depthLimited.visitActions P s visit xs).1 = some p) :
    p.1.length ≤ n + 1 := by
  induction xs with
  | nil => simp [depthLimited.visitActions] at hp
  | cons a xs ih =>
    cases hv : visit a with
    | mk answer count =>
      cases answer with
      | none => exact ih (by simpa [depthLimited.visitActions, hv] using hp)
      | some q =>
        simp only [depthLimited.visitActions, hv] at hp
        injection hp with heq
        rw [← heq]
        exact Nat.succ_le_succ (h a q (congrArg Prod.fst hv))

private theorem searchActions_none_iff (s : State)
    (visit : (a : P.Action s) → Option (P.Solution (P.step s a)) × Nat)
    (xs : List (P.Action s)) :
    (depthLimited.visitActions P s visit xs).1 = none ↔ ∀ a ∈ xs, (visit a).1 = none := by
  induction xs with
  | nil => simp [depthLimited.visitActions]
  | cons a xs ih =>
    cases hv : visit a with
    | mk answer count => cases answer <;> simp [depthLimited.visitActions, hv, ih]

/-- A successful depth-limited pass never returns a plan longer than its limit. -/
theorem depthLimited_length_le (actions : ∀ s, FinEnum (P.Action s))
    {n : Nat} {s : State} {p : P.Solution s} (hp : (depthLimited P actions n s).1 = some p) :
    p.1.length ≤ n := by
  induction n generalizing s with
  | zero =>
    by_cases hg : P.goal s
    · simp only [depthLimited, dite_eq_left hg] at hp
      injection hp with heq
      rw [← heq]
      exact Nat.le_refl 0
    · simp [depthLimited, hg] at hp
  | succ n ih =>
    by_cases hg : P.goal s
    · simp only [depthLimited, dite_eq_left hg] at hp
      injection hp with heq
      rw [← heq]
      exact Nat.zero_le _
    · simp only [depthLimited, dite_eq_right hg] at hp
      exact searchActions_length_le P s _ _ (fun _ _ h => ih h) hp

/-- A depth-limited pass returns no solution exactly when all solutions exceed its limit. -/
theorem depthLimited_none_iff (actions : ∀ s, FinEnum (P.Action s)) (n : Nat) (s : State) :
    (depthLimited P actions n s).1 = none ↔ ∀ p : P.Solution s, n < p.1.length := by
  refine ⟨?_, ?_⟩
  · induction n generalizing s with
    | zero =>
      intro hn ⟨p, hg⟩
      cases p with
      | nil =>
        change P.goal s at hg
        simp [depthLimited, hg] at hn
      | cons => exact Nat.succ_pos _
    | succ n ih =>
      intro hn ⟨p, hg⟩
      have notGoal : ¬ P.goal s := by
        intro hs
        simp [depthLimited, hs] at hn
      cases p with
      | nil => exact (notGoal hg).elim
      | cons a tail =>
        have ha : (depthLimited P actions n (P.step s a)).1 = none := by
          simp only [depthLimited, dite_eq_right notGoal, searchActions_none_iff] at hn
          exact hn a (@FinEnum.mem_toList _ (actions s) a)
        exact Nat.succ_lt_succ (ih _ ha ⟨tail, hg⟩)
  · intro h
    cases hp : (depthLimited P actions n s).1 with
    | none => rfl
    | some p => exact (Nat.not_lt_of_ge (depthLimited_length_le P actions hp) (h p)).elim

/-- Iterative deepening from the initial state. Run DFS with limits `0, 1, …, cap`, stopping
at the first successful pass. Return its solution (or `none` on bounded exhaustion) and the
cumulative number of generated nodes, counting each pass's root separately. -/
def search (actions : ∀ s, FinEnum (P.Action s)) (cap : Nat) :
    Option (P.Solution P.initial) × Nat :=
  run cap 0 0
where
  /-- Run the current pass, with `extra` further limits and an accumulated generated-node count. -/
  run : (extra limit generated : Nat) → Option (P.Solution P.initial) × Nat
    | 0, limit, generated =>
      let pass := depthLimited P actions limit P.initial
      (pass.1, generated + pass.2)
    | extra + 1, limit, generated =>
      let pass := depthLimited P actions limit P.initial
      let total := generated + pass.2
      match pass.1 with
      | none => run extra (limit + 1) total
      | some p => (some p, total)

private theorem run_spec (actions : ∀ s, FinEnum (P.Action s)) (extra limit generated : Nat)
    (prior : ∀ p : P.Solution P.initial, limit ≤ p.1.length) :
    match (search.run P actions extra limit generated).1 with
    | none => ∀ p : P.Solution P.initial, limit + extra < p.1.length
    | some p =>
      p.1.length ≤ limit + extra ∧ ∀ q : P.Solution P.initial, p.1.length ≤ q.1.length := by
  induction extra generalizing limit generated with
  | zero =>
    cases hp : (depthLimited P actions limit P.initial).1 with
    | none => simpa [search.run, hp] using (depthLimited_none_iff P actions limit P.initial).mp hp
    | some p =>
      have hl := depthLimited_length_le P actions hp
      simpa [search.run, hp] using And.intro hl (fun q => hl.trans (prior q))
  | succ extra ih =>
    cases hp : (depthLimited P actions limit P.initial).1 with
    | none =>
      have hl := (depthLimited_none_iff P actions limit P.initial).mp hp
      simpa only [search.run, hp, Nat.add_assoc, Nat.add_comm 1 extra] using
        ih (limit + 1) (generated + (depthLimited P actions limit P.initial).2) hl
    | some p =>
      have hl := depthLimited_length_le P actions hp
      have hle : p.1.length ≤ limit + (extra + 1) := hl.trans (Nat.le_add_right _ _)
      simpa [search.run, hp] using And.intro hle (fun q => hl.trans (prior q))

/-- Iterative deepening either certifies bounded exhaustion or returns a solution within the
cap with the fewest actions among all solutions. Step costs do not enter this comparison. -/
theorem search_spec (actions : ∀ s, FinEnum (P.Action s)) (cap : Nat) :
    match (search P actions cap).1 with
    | none => ∀ p : P.Solution P.initial, cap < p.1.length
    | some p => p.1.length ≤ cap ∧ ∀ q : P.Solution P.initial, p.1.length ≤ q.1.length := by
  simpa only [search, Nat.zero_add] using run_spec P actions cap 0 0 (fun _ => Nat.zero_le _)

private theorem run_eq_of_success (actions : ∀ s, FinEnum (P.Action s))
    {extra extra' : Nat} (h : extra ≤ extra') (limit generated : Nat)
    {p : P.Solution P.initial} (hp : (search.run P actions extra limit generated).1 = some p) :
    search.run P actions extra' limit generated = search.run P actions extra limit generated := by
  induction extra generalizing extra' limit generated with
  | zero =>
    cases ha : (depthLimited P actions limit P.initial).1 with
    | none => simp [search.run, ha] at hp
    | some q => cases extra' <;> simp [search.run, ha]
  | succ extra ih =>
    cases extra' with
    | zero => omega
    | succ extra' =>
      cases ha : (depthLimited P actions limit P.initial).1 with
      | none =>
        simp only [search.run, ha] at hp ⊢
        exact ih (Nat.le_of_succ_le_succ h) _ _ hp
      | some q => simp [search.run, ha]

open Finset

private def treeBudget (b n : Nat) : Nat := ∑ i ∈ range (n + 1), b ^ i

private theorem treeBudget_succ (b n : Nat) : treeBudget b (n + 1) = 1 + b * treeBudget b n := by
  rw [treeBudget, sum_range_succ', treeBudget, mul_sum]
  simp [pow_succ', Nat.add_comm]

private theorem searchActions_generated_le (s : State)
    (visit : (a : P.Action s) → Option (P.Solution (P.step s a)) × Nat)
    (xs : List (P.Action s)) (budget : Nat) (h : ∀ a, (visit a).2 ≤ budget) :
    (depthLimited.visitActions P s visit xs).2 ≤ xs.length * budget := by
  induction xs with
  | nil => simp [depthLimited.visitActions]
  | cons a xs ih =>
    rw [List.length_cons, Nat.succ_mul]
    cases hv : visit a with
    | mk answer count =>
      have hc : count ≤ budget := by simpa [hv] using h a
      cases answer with
      | none => simpa [depthLimited.visitActions, hv, Nat.add_comm] using Nat.add_le_add hc ih
      | some p =>
        simpa [depthLimited.visitActions, hv] using hc.trans (Nat.le_add_left _ _)

private theorem depthLimited_generated_le (actions : ∀ s, FinEnum (P.Action s))
    {b : Nat} (hbranch : ∀ s, (actions s).card ≤ b) (n : Nat) (s : State) :
    (depthLimited P actions n s).2 ≤ treeBudget b n := by
  induction n generalizing s with
  | zero => by_cases hg : P.goal s <;> simp [depthLimited, hg, treeBudget]
  | succ n ih =>
    rw [treeBudget_succ]
    by_cases hg : P.goal s
    · simp [depthLimited, hg]
    · simp only [depthLimited, dite_eq_right hg]
      apply Nat.add_le_add_left
      refine (searchActions_generated_le P s _ _ _ (fun a => ih (P.step s a))).trans ?_
      apply Nat.mul_le_mul_right
      simpa [FinEnum.toList] using hbranch s

private theorem run_generated_le (actions : ∀ s, FinEnum (P.Action s))
    {b : Nat} (hbranch : ∀ s, (actions s).card ≤ b) (extra limit generated : Nat) :
    (search.run P actions extra limit generated).2 ≤
      generated + ∑ k ∈ range (extra + 1), treeBudget b (limit + k) := by
  induction extra generalizing limit generated with
  | zero =>
    simpa [search.run] using
      Nat.add_le_add_left (depthLimited_generated_le P actions hbranch limit P.initial) generated
  | succ extra ih =>
    rw [sum_range_succ']
    have hc := depthLimited_generated_le P actions hbranch limit P.initial
    cases ho : (depthLimited P actions limit P.initial).1 with
    | none =>
      simp only [search.run, ho, Nat.add_zero]
      refine (ih (limit + 1) _).trans ?_
      have hsum : (∑ k ∈ range (extra + 1), treeBudget b (limit + 1 + k)) =
          ∑ k ∈ range (extra + 1), treeBudget b (limit + (k + 1)) := by
        apply sum_congr rfl
        intro k _
        congr 1
        omega
      rw [hsum]
      omega
    | some p =>
      simp only [search.run, ho, Nat.add_zero]
      omega

-- The weighted sum `∑ i ≤ d + 1, (d + 2 - i) * b ^ i` is `∑ i ≤ d, (d + 1 - i) * b ^ i` plus the
-- geometric sum `∑ i ≤ d + 1, b ^ i`.
theorem sum_weighted_pow_succ (b d : Nat) :
    (∑ i ∈ range (d + 1 + 1), (d + 1 + 1 - i) * b ^ i) =
      (∑ i ∈ range (d + 1), (d + 1 - i) * b ^ i) + ∑ i ∈ range (d + 1 + 1), b ^ i := by
  rw [sum_range_succ (fun i => b ^ i) (d + 1),
    sum_range_succ (fun i => (d + 1 + 1 - i) * b ^ i) (d + 1)]
  have h : (∑ i ∈ range (d + 1), (d + 1 + 1 - i) * b ^ i) =
      (∑ i ∈ range (d + 1), (d + 1 - i) * b ^ i) + ∑ i ∈ range (d + 1), b ^ i := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    have hle := Nat.le_of_lt (mem_range.mp hi)
    rw [show d + 1 + 1 - i = (d + 1 - i) + 1 by omega, Nat.add_mul, Nat.one_mul]
  rw [h, Nat.add_sub_cancel_left, Nat.one_mul, Nat.add_assoc]

private theorem sum_treeBudget (b d : Nat) :
    (∑ k ∈ range (d + 1), treeBudget b k) = ∑ i ∈ range (d + 1), (d + 1 - i) * b ^ i := by
  induction d with
  | zero => simp [treeBudget]
  | succ d ih =>
    rw [sum_range_succ (fun k => treeBudget b k) (d + 1), ih, treeBudget, sum_weighted_pow_succ]

/-- If the minimum solution depth is `d` and each state has at most `b` actions, iterative
 deepening with any cap at least `d` finds a solution of length `d` and generates at most
`∑ i ∈ range (d + 1), (d + 1 - i) * b ^ i` nodes. This counts the root once in each
pass, and the last pass may stop short of generating its entire depth-limited tree. -/
theorem search_of_minimum_depth (actions : ∀ s, FinEnum (P.Action s)) {b d cap : Nat}
    (hbranch : ∀ s, (actions s).card ≤ b) (hcap : d ≤ cap)
    (q : P.Solution P.initial) (hq : q.1.length = d)
    (hmin : ∀ r : P.Solution P.initial, d ≤ r.1.length) :
    ∃ p : P.Solution P.initial, (search P actions cap).1 = some p ∧ p.1.length = d ∧
      (search P actions cap).2 ≤ ∑ i ∈ range (d + 1), (d + 1 - i) * b ^ i := by
  have hs := search_spec P actions d
  cases hp : (search P actions d).1 with
  | none =>
    have h := (show ∀ r : P.Solution P.initial, d < r.1.length by simpa [hp] using hs) q
    exact (Nat.ne_of_lt h hq.symm).elim
  | some p =>
    have hspec : p.1.length ≤ d ∧ ∀ r : P.Solution P.initial, p.1.length ≤ r.1.length := by
      simpa [hp] using hs
    have heq : search P actions cap = search P actions d := run_eq_of_success P actions hcap 0 0 hp
    have hb := run_generated_le P actions hbranch d 0 0
    rw [heq]
    exact ⟨p, hp, Nat.le_antisymm hspec.1 (hmin p), by simpa [search, sum_treeBudget] using hb⟩

/-- A goal at the initial state is detected at limit zero, with just the root generated. -/
theorem search_of_goal (actions : ∀ s, FinEnum (P.Action s)) (cap : Nat) (h : P.goal P.initial) :
    search P actions cap = (some ⟨.nil P.initial, h⟩, 1) := by
  cases cap <;> simp [search, search.run, depthLimited, h]

end IterativeDeepening
end Cslib.Planning.DeterministicSearch
