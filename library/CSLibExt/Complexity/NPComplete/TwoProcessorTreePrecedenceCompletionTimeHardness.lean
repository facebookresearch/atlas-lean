/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# SAT reduction to two-processor tree-precedence scheduling with total completion time

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [SS13] SCHEDULING TO MINIMIZE
WEIGHTED COMPLETION TIME, comment: if precedence constraints are allowed, the problem is
NP-complete in the strong sense even if all weights are equal, `m = 2`, and the partial order is
either an "in-tree" or an "out-tree";
R. Sethi, "On the complexity of mean flow time scheduling", Mathematics of Operations Research 2
(1977), 320-330, doi:10.1287/moor.2.4.320.
-/
module

public import CSLibExt.Complexity.NPComplete.TwoProcessorTreePrecedenceCompletionTimeDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.Karp.PartitionComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.SatVerifierTM
import MathlibExt.Data.List.SublistSum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Ring

/-!
# SAT reduction to two-processor tree-precedence scheduling with total completion time

This is the variant of SCHEDULING TO MINIMIZE WEIGHTED COMPLETION TIME ([SS13]) with precedence
constraints, equal weights, `m = 2`, and an in-tree or out-tree partial order.

INSTANCE: a set `T` of tasks, `m = 2` processors, for each task `t ∈ T` a length `l(t) ∈ ℤ⁺` and a
weight `w(t) ∈ ℤ⁺`, all weights equal, a partial order `<` on `T` that is an "in-tree" (no task
has more than one immediate successor) or an "out-tree" (no task has more than one immediate
predecessor), and a positive integer `K`. QUESTION: is there a 2-processor schedule `σ` for `T`
that obeys the precedence constraints (`t < t'` implies `σ(t) + l(t) ≤ σ(t')`) and such that the
sum, over all `t ∈ T`, of `(σ(t) + l(t)) · w(t)` is no more than `K`?

This adds precedence constraints to SCHEDULING TO MINIMIZE WEIGHTED COMPLETION TIME
(`CSLibExt.Complexity.NPComplete.SchedulingToMinimizeWeightedCompletionTimeDefs`): an instance
is that problem's instance (`toParent`) plus the list of pairs `(t, t')` with `t < t'`. Its
well-formedness condition, the tasks running at each time (`running`), task lengths and the
weighted completion time are reused unchanged. The precedence constraint is the source's
`t < t'` implies `σ(t) + l(t) ≤ σ(t')` (as in [SS2]). The listed pairs must form a strict partial
order (Mathlib's `IsStrictOrder`), and `t` is an immediate predecessor of `t'` (and `t'` an
immediate successor of `t`) when `t < t'` and no task `c` has `t < c < t'`; the in-tree and
out-tree conditions are the source's parenthetical definitions ([SS11]). Binary encoding of all
numbers (the problem is NP-complete in the strong sense).

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

This module states the polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed` from
SAT (`Cslib.CookLevin.satDec`). Membership in `Cslib.Complexity.NP` is proved in
`CSLibExt.Complexity.NPComplete.TwoProcessorTreePrecedenceCompletionTimeMemNP`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorTreePrecedenceCompletionTime

open Finset

/-! ### Schedules on two processors -/

section Schedule

-- Task `t` has length `l t` and runs from time `σ t`.
variable (l σ : ℕ → ℕ)

-- At most two tasks of `S` run at any time.
private def AtMostTwo (S : Finset ℕ) : Prop :=
  ∀ u, (S.filter fun t => σ t ≤ u ∧ u < σ t + l t).card ≤ 2

-- Any time by which the tasks of `A` are complete is at least their total length.
private def Serial (A : Finset ℕ) : Prop :=
  ∀ u, (∀ t ∈ A, σ t + l t ≤ u) → ∑ t ∈ A, l t ≤ u

variable {l σ}

private theorem AtMostTwo.mono {S T : Finset ℕ} (h : AtMostTwo l σ T) (hS : S ⊆ T) :
    AtMostTwo l σ S :=
  fun u => (card_le_card (filter_subset_filter _ hS)).trans (h u)

-- Two processors suffice: by increasing start time, one of them is free for the next task.
private theorem AtMostTwo.split (hl : ∀ t, 0 < l t) {S : Finset ℕ} (hS : AtMostTwo l σ S) :
    ∃ A ⊆ S, Serial l σ A ∧ Serial l σ (S \ A) := by
  induction S using Finset.induction_on_max_value σ with
  | empty => exact ⟨∅, Subset.rfl, by simp [Serial]⟩
  | insert t S ht hmax ih =>
    obtain ⟨A, hA, ha, hb⟩ := ih (hS.mono (subset_insert t S))
    have extend {B : Finset ℕ} (hB : B ⊆ S) (h : Serial l σ B)
        (hle : ∀ s ∈ B, σ s + l s ≤ σ t) : Serial l σ (insert t B) := by
      intro u hu
      rw [sum_insert fun h => ht (hB h)]
      have h₁ := h _ hle
      have h₂ := hu t (mem_insert_self _ _)
      omega
    have free : (∀ s ∈ A, σ s + l s ≤ σ t) ∨ ∀ s ∈ S \ A, σ s + l s ≤ σ t := by
      by_contra! h
      obtain ⟨⟨a, haA, h₁⟩, b, hb, h₂⟩ := h
      obtain ⟨hbS, hbA⟩ := mem_sdiff.mp hb
      have haS := hA haA
      exact absurd (hS (σ t)) (not_le.mpr (two_lt_card.mpr
        ⟨t, mem_filter.mpr ⟨mem_insert_self _ _, le_rfl, Nat.lt_add_of_pos_right (hl t)⟩,
          a, mem_filter.mpr ⟨mem_insert_of_mem haS, hmax a haS, h₁⟩,
          b, mem_filter.mpr ⟨mem_insert_of_mem hbS, hmax b hbS, h₂⟩,
          fun h => ht (h ▸ haS), fun h => ht (h ▸ hbS), fun h => hbA (h ▸ haA)⟩))
    rcases free with h | h
    · refine ⟨insert t A, insert_subset_insert t hA, extend hA ha h, ?_⟩
      rwa [insert_sdiff_insert, sdiff_insert_of_notMem ht]
    · refine ⟨A, hA.trans (subset_insert _ _), ha, ?_⟩
      rw [insert_sdiff_of_notMem _ fun h => ht (hA h)]
      exact extend sdiff_subset hb h

-- The completion times of the last two tasks add up to at least the total length.
private theorem AtMostTwo.last_two (hl : ∀ t, 0 < l t) {S : Finset ℕ} (hS : AtMostTwo l σ S)
    (hc : 1 < S.card) :
    ∃ a ∈ S, ∃ b ∈ S.erase a, ∑ t ∈ S, l t ≤ (σ a + l a) + (σ b + l b) := by
  obtain ⟨A, hA, h₁, h₂⟩ := hS.split hl
  obtain ⟨a, haS, ha⟩ := S.exists_max_image (fun t => σ t + l t) (card_pos.mp (by omega))
  obtain ⟨b, hbS, hb⟩ := (S.erase a).exists_max_image (fun t => σ t + l t)
    (card_pos.mp (by rw [card_erase_of_mem haS]; omega))
  refine ⟨a, haS, b, hbS, ?_⟩
  rw [← sum_sdiff hA]
  by_cases h : a ∈ A
  · have h₁ := h₁ _ fun t ht => ha t (hA ht)
    have h₂ := h₂ _ fun t ht => hb t (mem_erase.mpr
      ⟨fun e => (mem_sdiff.mp ht).2 (e ▸ h), (mem_sdiff.mp ht).1⟩)
    omega
  · have h₁ := h₁ _ fun t ht => hb t (mem_erase.mpr ⟨fun e => h (e ▸ ht), hA ht⟩)
    have h₂ := h₂ _ fun t ht => ha t (mem_sdiff.mp ht).1
    omega

-- The first tasks are the shortest.
private theorem sum_range_card_le (hm : Monotone l) (S : Finset ℕ) :
    ∑ t ∈ range S.card, l t ≤ ∑ t ∈ S, l t := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert a S ha ih =>
    have hc : S.card ≤ a := by
      simpa using card_le_card fun x hx => mem_range.mpr (ha x hx)
    have hn : a ∉ S := fun h => (ha a h).false
    rw [card_insert_of_notMem hn, sum_range_succ, sum_insert hn, add_comm]
    exact add_le_add (hm hc) ih

private theorem sum_pairs (f : ℕ → ℕ) (k : ℕ) :
    ∑ t ∈ range (2 * k), f t = ∑ i ∈ range k, (f (2 * i) + f (2 * i + 1)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, sum_range_succ, sum_range_succ, sum_range_succ,
      ih, add_assoc]

variable (l) in
-- The total completion time of the tasks `0, …, 2 * k - 1` if the two tasks `2 * i` and `2 * i + 1`
-- of each pair run on different processors, in order and without idle time.
private def pairCost (k : ℕ) : ℕ := ∑ i ∈ range k, ∑ t ∈ range (2 * (i + 1)), l t

-- If the lengths are nondecreasing, no `2 * k` tasks have a smaller total completion time.
private theorem AtMostTwo.pairCost_le (hl : ∀ t, 0 < l t) (hm : Monotone l) {k : ℕ} {S : Finset ℕ}
    (hS : AtMostTwo l σ S) (hc : S.card = 2 * k) : pairCost l k ≤ ∑ t ∈ S, (σ t + l t) := by
  induction k generalizing S with
  | zero => simp [pairCost]
  | succ k ih =>
    obtain ⟨a, ha, b, hb, h⟩ := hS.last_two hl (by omega)
    have h₁ := ih (hS.mono ((erase_subset b _).trans (erase_subset a _)))
      (by rw [card_erase_of_mem hb, card_erase_of_mem ha]; omega)
    have h₂ := sum_range_card_le hm S
    rw [hc] at h₂
    rw [pairCost, sum_range_succ, ← pairCost, ← add_sum_erase S _ ha, ← add_sum_erase _ _ hb]
    omega

-- With a last task `2 * n` that waits for the others, the bound allows only equal loads.
private theorem half_of_schedule (hl : ∀ t, 0 < l t) (hm : Monotone l) {n : ℕ}
    (hr : AtMostTwo l σ (range (2 * n + 1))) (hp : ∀ t < 2 * n, σ t + l t ≤ σ (2 * n))
    (hc : ∑ t ∈ range (2 * n + 1), (σ t + l t) ≤
      pairCost l n + (∑ t ∈ range (2 * n), l t) / 2 + l (2 * n)) :
    ∃ A ⊆ range (2 * n), 2 * ∑ t ∈ A, l t = ∑ t ∈ range (2 * n), l t := by
  have hr := hr.mono (range_mono (Nat.le_succ (2 * n)))
  obtain ⟨A, hA, ha, hb⟩ := hr.split hl
  have h₁ := hr.pairCost_le hl hm (card_range _)
  have h₂ := ha _ fun t ht => hp t (mem_range.mp (hA ht))
  have h₃ := hb _ fun t ht => hp t (mem_range.mp (mem_sdiff.mp ht).1)
  have h₄ := sum_sdiff hA (f := l)
  rw [sum_range_succ] at hc
  exact ⟨A, hA, by omega⟩

variable (l) in
-- The load of processor `d` after `k` pairs, if task `2 * i + (c i + d) % 2` of each pair `i` runs
-- on it.
private def load (c : ℕ → ℕ) (d k : ℕ) : ℕ := ∑ i ∈ range k, l (2 * i + (c i + d) % 2)

private theorem load_succ (c : ℕ → ℕ) (d k : ℕ) :
    load l c d (k + 1) = load l c d k + l (2 * k + (c k + d) % 2) :=
  sum_range_succ _ _

private theorem load_mono (c : ℕ → ℕ) (d : ℕ) : Monotone (load l c d) :=
  fun _ _ h => sum_le_sum_of_subset (range_mono h)

private theorem load_add (c : ℕ → ℕ) (k : ℕ) :
    load l c 0 k + load l c 1 k = ∑ t ∈ range (2 * k), l t := by
  rw [sum_pairs, load, load, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rcases Nat.mod_two_eq_zero_or_one (c i) with h | h
  · rw [show (c i + 0) % 2 = 0 by omega, show (c i + 1) % 2 = 1 by omega, add_zero]
  · rw [show (c i + 0) % 2 = 1 by omega, show (c i + 1) % 2 = 0 by omega, add_zero, add_comm]

-- Conversely, equal loads attain the bound.
private theorem schedule_of_half {n : ℕ} {c : ℕ → ℕ}
    (h : 2 * ∑ i ∈ range n, l (2 * i + c i % 2) = ∑ t ∈ range (2 * n), l t) :
    ∃ σ : ℕ → ℕ, AtMostTwo l σ (range (2 * n + 1)) ∧ (∀ t < 2 * n, σ t + l t ≤ σ (2 * n)) ∧
      ∑ t ∈ range (2 * n + 1), (σ t + l t) ≤
        pairCost l n + (∑ t ∈ range (2 * n), l t) / 2 + l (2 * n) := by
  let side (t : ℕ) := (t + c (t / 2)) % 2
  let σ (t : ℕ) := load l c (side t) (t / 2)
  have finish (t : ℕ) : σ t + l t = load l c (side t) (t / 2 + 1) := by
    have ht : 2 * (t / 2) + (c (t / 2) + side t) % 2 = t := by
      unfold side
      omega
    rw [load_succ, ht]
  have total (d : ℕ) (hd : d < 2) : load l c d n = (∑ t ∈ range (2 * n), l t) / 2 := by
    have h₀ : load l c 0 n = ∑ i ∈ range n, l (2 * i + c i % 2) := by simp [load]
    have h₁ := load_add (l := l) c n
    obtain rfl | rfl : d = 0 ∨ d = 1 := by omega
    all_goals omega
  have last : σ (2 * n) = (∑ t ∈ range (2 * n), l t) / 2 := by
    unfold σ
    rw [show 2 * n / 2 = n by omega]
    exact total _ (Nat.mod_lt _ two_pos)
  have cost : ∑ t ∈ range (2 * n), (σ t + l t) = pairCost l n := by
    rw [sum_pairs, pairCost]
    refine sum_congr rfl fun i _ => ?_
    rw [finish, finish, ← load_add c]
    simp only [side, show 2 * i / 2 = i by omega, show (2 * i + 1) / 2 = i by omega]
    rcases Nat.mod_two_eq_zero_or_one (c i) with h | h
    · rw [show (2 * i + c i) % 2 = 0 by omega, show (2 * i + 1 + c i) % 2 = 1 by omega]
    · rw [show (2 * i + c i) % 2 = 1 by omega, show (2 * i + 1 + c i) % 2 = 0 by omega, add_comm]
  refine ⟨σ, fun u => ?_, fun t ht => ?_, ?_⟩
  · refine (card_le_card_of_injOn side (t := range 2)
      (fun t _ => mem_coe.mpr (mem_range.mpr (Nat.mod_lt _ two_pos))) ?_).trans_eq (card_range 2)
    intro a ha b hb hab
    obtain ⟨-, ha₁, ha₂⟩ := mem_filter.mp (mem_coe.mp ha)
    obtain ⟨-, hb₁, hb₂⟩ := mem_filter.mp (mem_coe.mp hb)
    rw [finish] at ha₂ hb₂
    simp only [σ, hab] at ha₁ ha₂ hb₁
    have order {i j : ℕ} (h₁ : load l c (side b) i ≤ u) (h₂ : u < load l c (side b) (j + 1)) :
        i ≤ j := by
      by_contra! hij
      exact absurd (h₁.trans_lt h₂) (not_lt.mpr (load_mono c _ hij))
    have hdiv : a / 2 = b / 2 := le_antisymm (order ha₁ hb₂) (order hb₁ ha₂)
    simp only [side, hdiv] at hab
    omega
  · rw [finish, last, ← total (side t) (Nat.mod_lt _ two_pos)]
    exact load_mono c _ (by omega)
  · rw [sum_range_succ, cost, last]
    omega

end Schedule

/-! ### The instance -/

section Star

open SchedulingToMinimizeWeightedCompletionTime
  (running taskLength weight weightedCompletionTime)

-- Tasks `0, …, r` of lengths `l t` and weight `1`; the tasks below `r` precede the task `r`.
private def star (l : ℕ → ℕ) (r K : ℕ) : TwoProcessorTreePrecedenceCompletionTimeInstance :=
  (2, (List.range (r + 1)).map (fun t => (l t, 1)), K, (List.range r).map (fun t => (t, r)))

variable {l : ℕ → ℕ} {r K : ℕ}

private theorem prec_star (t t' : Task (star l r K)) :
    Prec (star l r K) t t' ↔ t.val < r ∧ t'.val = r := by
  simp only [Prec, star, List.mem_map, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨j, hj, h, h'⟩
    exact ⟨h ▸ hj, h'.symm⟩
  · rintro ⟨h, h'⟩
    exact ⟨t, h, rfl, h'.symm⟩

private theorem wellFormed_star (hl : ∀ t, 0 < l t) (hK : 0 < K) : WellFormed (star l r K) := by
  have hj : ∀ p ∈ (star l r K).2.1, 0 < p.1 ∧ p.2 = 1 := by
    intro p hp
    obtain ⟨t, -, rfl⟩ := List.mem_map.mp hp
    exact ⟨hl t, rfl⟩
  refine ⟨⟨two_pos, fun p hp => ⟨(hj p hp).1, (hj p hp).2 ▸ one_pos⟩, hK⟩, rfl,
    fun p hp q hq => (hj p hp).2.trans (hj q hq).2.symm, fun p hp => ?_,
    { irrefl := fun a h => ?_, trans := fun a b c h h' => ?_ }, Or.inl fun t a b ha hb => ?_⟩
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hp
    have := List.mem_range.mp ht
    simp only [star, List.length_map, List.length_range]
    omega
  · have := (prec_star a a).mp h
    omega
  · have := (prec_star a b).mp h
    have := (prec_star b c).mp h'
    omega
  · exact Fin.ext (((prec_star t a).mp ha.1).2.trans ((prec_star t b).mp hb.1).2.symm)

-- Only the start times of the tasks `0, …, r` matter, so they can be given on all of `ℕ`.
private theorem feasible_star :
    TwoProcessorTreePrecedenceCompletionTimeFeasible (star l r K) ↔
      ∃ σ : ℕ → ℕ, AtMostTwo l σ (range (r + 1)) ∧ (∀ t < r, σ t + l t ≤ σ r) ∧
        ∑ t ∈ range (r + 1), (σ t + l t) ≤ K := by
  have hn : (star l r K).2.1.length = r + 1 := by simp [star]
  have hl (t : Task (star l r K)) : (star l r K).2.1.get t = (l t, 1) :=
    (List.getElem_map _).trans (by rw [List.getElem_range])
  have hsurj : Function.Surjective fun (σ : ℕ → ℕ) (t : Task (star l r K)) => σ t :=
    Fin.val_injective.surjective_comp_right
  rw [TwoProcessorTreePrecedenceCompletionTimeFeasible, hsurj.exists]
  refine exists_congr fun σ => and_congr (forall_congr' fun u => ?_) (and_congr ?_ ?_)
  · have h : (running (toParent (star l r K)) (fun t => σ t) u).card =
        ((range (r + 1)).filter fun t => σ t ≤ u ∧ u < σ t + l t).card := by
      simp only [running, taskLength, hl, card_filter]
      rw [← hn]
      exact Fin.sum_univ_eq_sum_range (fun t => if σ t ≤ u ∧ u < σ t + l t then 1 else 0) _
    rw [h]
    rfl
  · simp only [prec_star, taskLength, hl]
    constructor
    · intro h t ht
      exact h ⟨t, by omega⟩ ⟨r, by omega⟩ ⟨ht, rfl⟩
    · rintro h t t' ⟨ht, ht'⟩
      rw [ht']
      exact h t ht
  · have h : weightedCompletionTime (toParent (star l r K)) (fun t => σ t) =
        ∑ t ∈ range (r + 1), (σ t + l t) := by
      simp only [weightedCompletionTime, weight, taskLength, hl, mul_one]
      rw [← hn]
      exact Fin.sum_univ_eq_sum_range (fun t => σ t + l t) _
    rw [h]
    rfl

end Star

/-! ### PARTITION -/

open Partition (PartitionFeasible)

-- Tasks `2 * i` and `2 * i + 1` differ in length by the entry `i`. The multiple of
-- `2 * xs.sum + 1` in each length keeps the lengths in order and vanishes modulo that number.
private def len (xs : List ℕ) (t : ℕ) : ℕ :=
  (2 * xs.sum + 1) * (t / 2 + 1) + t % 2 * xs.getD (t / 2) 0

private theorem range_getD (xs : List ℕ) :
    (List.range xs.length).map (fun i => xs.getD i 0) = xs := by
  apply List.ext_getElem <;> simp +contextual

private theorem sum_getD (xs : List ℕ) : ∑ i ∈ range xs.length, xs.getD i 0 = xs.sum :=
  congrArg List.sum (range_getD xs)

private theorem partition_iff (xs : List ℕ) : PartitionFeasible xs ↔
    ∃ S ⊆ range xs.length, 2 * ∑ i ∈ S, xs.getD i 0 = xs.sum := by
  have h := List.exists_sublist_map_sum_eq_iff (List.range xs.length) List.nodup_range
    (fun i => xs.getD i 0)
  rw [range_getD] at h
  constructor
  · rintro ⟨ys, hs, he⟩
    obtain ⟨S, hS, hy⟩ := (h _).mp ⟨ys, hs, rfl⟩
    exact ⟨S, fun i hi => mem_range.mpr (List.mem_range.mp (hS i hi)), by rw [hy, mul_comm, he]⟩
  · rintro ⟨S, hS, he⟩
    obtain ⟨ys, hs, hy⟩ := (h _).mpr
      ⟨S, fun i hi => List.mem_range.mpr (mem_range.mp (hS hi)), rfl⟩
    exact ⟨ys, hs, by rw [hy, mul_comm, he]⟩

private theorem len_pos (xs : List ℕ) (t : ℕ) : 0 < len xs t :=
  Nat.add_pos_left (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) _

private theorem len_mono (xs : List ℕ) : Monotone (len xs) := by
  refine monotone_nat_of_le_succ fun t => ?_
  have hx : xs.getD (t / 2) 0 ≤ xs.sum := by
    by_cases h : t / 2 < xs.length
    · rw [← sum_getD xs]
      exact single_le_sum (f := fun i => xs.getD i 0) (fun _ _ => Nat.zero_le _) (mem_range.mpr h)
    · rw [List.getD_eq_default _ _ (not_lt.mp h)]
      exact Nat.zero_le _
  unfold len
  rcases Nat.mod_two_eq_zero_or_one t with h | h
  · rw [show (t + 1) / 2 = t / 2 by omega, h, zero_mul]
    omega
  · rw [show (t + 1) / 2 = t / 2 + 1 by omega, show (t + 1) % 2 = 0 by omega, h, one_mul,
      zero_mul, Nat.mul_succ _ (t / 2 + 1)]
    omega

private theorem sum_len {xs : List ℕ} {n : ℕ} {A : Finset ℕ} (hA : A ⊆ range (2 * n)) :
    ∑ t ∈ A, len xs t = (2 * xs.sum + 1) * ∑ t ∈ A, (t / 2 + 1) +
      ∑ i ∈ (range n).filter (2 * · + 1 ∈ A), xs.getD i 0 := by
  unfold len
  rw [sum_add_distrib, mul_sum]
  congr 1
  rw [← inter_eq_right.mpr hA, ← sum_ite_mem, sum_pairs, sum_filter, inter_eq_right.mpr hA]
  refine sum_congr rfl fun i _ => ?_
  rw [show 2 * i % 2 = 0 by omega, show (2 * i + 1) % 2 = 1 by omega,
    show (2 * i + 1) / 2 = i by omega, zero_mul, one_mul, ite_self, zero_add]

private theorem sum_len_range (xs : List ℕ) :
    ∑ t ∈ range (2 * xs.length), len xs t =
      (2 * xs.sum + 1) * ∑ t ∈ range (2 * xs.length), (t / 2 + 1) + xs.sum := by
  rw [sum_len Subset.rfl, filter_true_of_mem, sum_getD]
  intro i hi
  have := mem_range.mp hi
  exact mem_range.mpr (by omega)

-- Modulo `2 * xs.sum + 1`, equal loads leave equal sums of entries.
private theorem partition_of_half {xs : List ℕ} {A : Finset ℕ} (hA : A ⊆ range (2 * xs.length))
    (h : 2 * ∑ t ∈ A, len xs t = ∑ t ∈ range (2 * xs.length), len xs t) :
    PartitionFeasible xs := by
  refine (partition_iff xs).mpr ⟨(range xs.length).filter (2 * · + 1 ∈ A), filter_subset _ _, ?_⟩
  have hle : ∑ i ∈ (range xs.length).filter (2 * · + 1 ∈ A), xs.getD i 0 ≤ xs.sum :=
    (sum_le_sum_of_subset (filter_subset _ _)).trans_eq (sum_getD xs)
  rw [sum_len hA, sum_len_range, mul_add, mul_left_comm] at h
  have hm := congrArg (· % (2 * xs.sum + 1)) h
  simp only [Nat.mul_add_mod] at hm
  rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hm

-- Conversely, the longer task of the pair `i` goes to the side that holds the entry `i`.
private theorem half_of_partition {xs : List ℕ} (h : PartitionFeasible xs) :
    ∃ c : ℕ → ℕ, 2 * ∑ i ∈ range xs.length, len xs (2 * i + c i % 2) =
      ∑ t ∈ range (2 * xs.length), len xs t := by
  obtain ⟨S, hS, h⟩ := (partition_iff xs).mp h
  refine ⟨fun i => if i ∈ S then 1 else 0, ?_⟩
  have hlen (i : ℕ) : len xs (2 * i + (if i ∈ S then 1 else 0) % 2) =
      (2 * xs.sum + 1) * (i + 1) + if i ∈ S then xs.getD i 0 else 0 := by
    unfold len
    split_ifs
    · rw [show (2 * i + 1 % 2) / 2 = i by omega, show (2 * i + 1 % 2) % 2 = 1 by omega, one_mul]
    · rw [show (2 * i + 0 % 2) / 2 = i by omega, show (2 * i + 0 % 2) % 2 = 0 by omega, zero_mul]
  have hpairs (n : ℕ) : ∑ t ∈ range (2 * n), (t / 2 + 1) = 2 * ∑ i ∈ range n, (i + 1) := by
    rw [sum_pairs, mul_sum]
    exact sum_congr rfl fun i _ => by omega
  have hsum : ∑ i ∈ range xs.length, len xs (2 * i + (if i ∈ S then 1 else 0) % 2) =
      (2 * xs.sum + 1) * ∑ i ∈ range xs.length, (i + 1) + ∑ i ∈ S, xs.getD i 0 := by
    rw [sum_congr rfl fun i _ => hlen i, sum_add_distrib, ← mul_sum, sum_ite_mem,
      inter_eq_right.mpr hS]
  rw [hsum, sum_len_range, hpairs, mul_add, h, mul_left_comm]

-- The bound is the least total completion time of the pairs, plus the completion time of the last
-- task if it starts at half their total length.
private def inst (xs : List ℕ) : TwoProcessorTreePrecedenceCompletionTimeInstance :=
  star (len xs) (2 * xs.length) (pairCost (len xs) xs.length +
    (∑ t ∈ range (2 * xs.length), len xs t) / 2 + len xs (2 * xs.length))

private theorem inst_wellFormed (xs : List ℕ) : WellFormed (inst xs) :=
  wellFormed_star (len_pos xs) (Nat.add_pos_right _ (len_pos xs _))

private theorem inst_feasible (xs : List ℕ) :
    TwoProcessorTreePrecedenceCompletionTimeFeasible (inst xs) ↔ PartitionFeasible xs := by
  rw [inst, feasible_star]
  constructor
  · rintro ⟨σ, hr, hp, hc⟩
    obtain ⟨A, hA, h⟩ := half_of_schedule (len_pos xs) (len_mono xs) hr hp hc
    exact partition_of_half hA h
  · intro h
    obtain ⟨c, hc⟩ := half_of_partition h
    exact schedule_of_half hc

/-! ### Polynomial time -/

open BitstringEncoding ComplexityTheory Cslib.Complexity.PolynomialEncoding
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyEncode)
open PolyRaw (pair fst snd const natAdd natMul natSub natDiv listMap)

private theorem polySum : PolyRaw fun xs : List ℕ => xs.sum :=
  ⟨_, Partition.MembershipMachine.isPolyTime_reduceToSubsetSum.comp FrameLoop.polyFirstFrame,
    fun xs => by simp [Partition.reduceToSubsetSum, Cslib.Complexity.Karp.encodeSS]⟩

private theorem polyGetD : PolyRaw fun p : List ℕ × ℕ => p.1.getD p.2 0 :=
  (PolyRaw.dropTakeOne.comp polySum).congr fun p => by
    rw [List.take_one, List.head?_drop, List.getD_eq_getElem?_getD]
    cases p.1[p.2]? <;> simp

private theorem polyLen : PolyRaw fun p : List ℕ × ℕ => len p.1 p.2 := by
  have half : PolyRaw fun p : List ℕ × ℕ => p.2 / 2 := natDiv snd (const 2)
  have odd : PolyRaw fun p : List ℕ × ℕ => p.2 % 2 :=
    (pair snd (const 2)).comp BinaryNatArith.natMod_raw
  exact natAdd (natMul (natAdd (natMul (const 2) (fst.comp polySum)) (const 1))
    (natAdd half (const 1))) (natMul odd ((pair fst half).comp polyGetD))

private theorem polyRange (c : ℕ) :
    PolyRaw fun xs : List ℕ => List.range (2 * xs.length + c) :=
  PolyRaw.range (natAdd (natMul (const 2) PolyRaw.length) (const c))
    (Polynomial.C 2 * Polynomial.X + Polynomial.C c) fun xs => by
      have := PolyRaw.length_le_encode_list xs
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      omega

private theorem pairCost_eq (l : ℕ → ℕ) (n : ℕ) :
    ∑ t ∈ range (2 * n), l t * (n - t / 2) = pairCost l n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h : ∑ t ∈ range (2 * n), l t * (n + 1 - t / 2) =
        ∑ t ∈ range (2 * n), (l t * (n - t / 2) + l t) := sum_congr rfl fun t ht => by
      have := mem_range.mp ht
      rw [show n + 1 - t / 2 = n - t / 2 + 1 by omega, Nat.mul_succ]
    rw [pairCost, sum_range_succ, ← pairCost, ← ih, show 2 * (n + 1) = 2 * n + 1 + 1 by ring]
    simp only [sum_range_succ, h, sum_add_distrib, show n + 1 - 2 * n / 2 = 1 by omega,
      show n + 1 - (2 * n + 1) / 2 = 1 by omega]
    omega

private theorem polyInst : PolyRaw inst := by
  have last : PolyRaw fun xs : List ℕ => 2 * xs.length := natMul (const 2) PolyRaw.length
  have jobs := listMap (f := fun xs t => (len xs t, 1)) (polyRange 1) (pair polyLen (const 1))
  have arcs := listMap (f := fun (xs : List ℕ) t => (t, 2 * xs.length)) (polyRange 0)
    (pair snd (fst.comp last))
  have total := (listMap (f := len) (polyRange 0) polyLen).comp polySum
  have cost := (listMap (f := fun xs t => len xs t * (xs.length - t / 2)) (polyRange 0)
    (natMul polyLen (natSub (fst.comp PolyRaw.length) (natDiv snd (const 2))))).comp polySum
  have cost := cost.congr fun xs => pairCost_eq (len xs) xs.length
  have bound := natAdd (natAdd cost (natDiv total (const 2)))
    ((pair PolyRaw.id last).comp polyLen)
  exact pair (const 2) (pair jobs (pair bound arcs))

private theorem partition_reduction : Cslib.Complexity.PolyManyOneRed Partition.partitionDec
    twoProcessorTreePrecedenceCompletionTimeDec := by
  classical
  -- Strings that decode to no list go to an instance with no processors.
  have h := PolyRaw.decodeElim (polyCanonical_list polyCanonical_nat)
    (FrameLoop.polyDecodable_list FrameLoop.polyDecodable_nat) polyInst (0, [], 0, [])
  refine ⟨_, h.comp polyEncode, fun x => ?_⟩
  rw [Function.comp_apply, Bool.eq_iff_iff]
  cases hx : bitDecode (α := List ℕ) x with
  | none =>
    simp [Partition.partitionDec, twoProcessorTreePrecedenceCompletionTimeDec, hx,
      bitDecode_bitEncode, WellFormed]
  | some xs =>
    simp [Partition.partitionDec, twoProcessorTreePrecedenceCompletionTimeDec, hx,
      bitDecode_bitEncode, inst_wellFormed, inst_feasible]

/-- **SAT reduces to TWO-PROCESSOR TREE-PRECEDENCE SCHEDULING TO MINIMIZE TOTAL COMPLETION TIME.**
The reduction is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [SS13], comment; Sethi (1977). -/
public theorem satDec_polyManyOneRed_twoProcessorTreePrecedenceCompletionTime :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec twoProcessorTreePrecedenceCompletionTimeDec :=
  (Partition.partition_npComplete.2 _
    Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP).trans partition_reduction

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorTreePrecedenceCompletionTime
