/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Online.AdWords
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.Induction
import Mathlib.Tactic.Linarith

/-!
# Greedy is 1/2-competitive for AdWords

In the truncated-spend AdWords model (`Cslib.Algorithms.Lean.Online.AdWords`), each arriving
query pays the smaller of its bid and the remaining budget of the bidder it is assigned to.
Greedy assigns each query to a bidder maximizing this effective payment. Its revenue is at least
half of what any offline assignment of the queries to the bidders earns in the same model, with
no assumption that bids are small.

## Main results

* `greedy_half_competitive`: every policy that collects, on each query, at least the effective
  payment of every bidder earns at least half the revenue of every offline assignment.

## Implementation notes

* A policy is greedy when, on every prefix of the input, the revenue it collects on the next query
  is at least $\min(b_{tj}, r_j)$ for every bidder $j$, where $r_j$ is $j$'s remaining budget.
  This says that its proposal maximizes the effective payment, or that it proposes no bidder
  when every effective payment is zero; ties may be broken in any way.
* An offline assignment is a family of pairwise disjoint sets $A_j$ of queries. In the truncated
  model, bidder $j$ pays $\min(B_j, \sum_{t \in A_j} b_{tj})$ for its queries.
* The proof charges, bidder by bidder, the offline revenue on $A_j$ to Greedy's payments on $A_j$
  and to $j$'s final spend $S_j$: if some query of $A_j$ found $j$'s remaining budget below its
  bid, Greedy's payment on that query and $S_j$ together reach the budget $B_j$; otherwise Greedy
  paid at least the full bid on every query of $A_j$. Summing over the bidders, the offline revenue
  is at most the total spend plus Greedy's total payment, which are both its revenue.

## References

* [A. Mehta, *Online Matching and Ad Allocation*
  (§5.2, Algorithm 8 and Theorem 5.1)][mehta2013online]
-/

public section

namespace Cslib.Algorithms.Lean.Online.AdWords

variable {q b : ℕ}

/-- A truncated step lowers the proposed bidder's remaining budget by the payment. -/
private theorem remaining_step_truncated (L : Ledger b) (row : Fin b → ℝ) (p : Option (Fin b))
    (j : Fin b) :
    (L.step .truncated row p).remaining j =
      L.remaining j - if p = some j then min (row j) (L.remaining j) else 0 := by
  rcases p with _ | k
  · rw [Ledger.step_of_skipped L .truncated row none (Or.inl rfl)]
    simp
  · rw [Ledger.step_of_accepted L .truncated row k (Or.inl rfl)]
    by_cases h : j = k
    · subst h
      simp
    · simp [Function.update_of_ne h, Ne.symm h]

/-- A truncated step adds the payment to the revenue. -/
private theorem revenue_step_truncated (L : Ledger b) (row : Fin b → ℝ) (p : Option (Fin b)) :
    (L.step .truncated row p).revenue =
      L.revenue + ∑ j, if p = some j then min (row j) (L.remaining j) else 0 := by
  rcases p with _ | k
  · rw [Ledger.step_of_skipped L .truncated row none (Or.inl rfl)]
    simp
  · rw [Ledger.step_of_accepted L .truncated row k (Or.inl rfl)]
    simp

/-- Along a truncated run on nonnegative rows from nonnegative budgets `B`, each remaining
budget stays in `[0, B j]`, and the revenue is the total spend `∑ j, (B j - remaining j)`. -/
private theorem run_truncated_spec (A : List (Fin b → ℝ) → Option (Fin b)) (B : Fin b → ℝ)
    (hB : ∀ j, 0 ≤ B j) (rows : List (Fin b → ℝ)) (hrows : ∀ r ∈ rows, ∀ j, 0 ≤ r j) :
    (∀ j, 0 ≤ (run .truncated A B rows).remaining j ∧
      (run .truncated A B rows).remaining j ≤ B j) ∧
      (run .truncated A B rows).revenue = ∑ j, (B j - (run .truncated A B rows).remaining j) := by
  induction rows using List.reverseRecOn with
  | nil => simp [run_nil, hB]
  | append_singleton rows r ih =>
    have hr : ∀ j, 0 ≤ r j := hrows r (by simp)
    obtain ⟨hrem, hrev⟩ := ih fun x hx => hrows x (by simp [hx])
    rw [run_append_singleton]
    refine ⟨fun j => ?_, ?_⟩
    · rw [remaining_step_truncated]
      obtain ⟨h0, h1⟩ := hrem j
      split_ifs
      · exact ⟨by linarith [min_le_right (r j) ((run .truncated A B rows).remaining j)],
          by linarith [le_min (hr j) h0]⟩
      · simpa using ⟨h0, h1⟩
    · rw [revenue_step_truncated, hrev]
      simp only [remaining_step_truncated]
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring

/-- Along a truncated run on nonnegative rows from nonnegative budgets, remaining budgets never
increase. -/
private theorem remaining_run_truncated_append_le (A : List (Fin b → ℝ) → Option (Fin b))
    (B : Fin b → ℝ) (hB : ∀ j, 0 ≤ B j) (rows rest : List (Fin b → ℝ))
    (hrows : ∀ r ∈ rows ++ rest, ∀ j, 0 ≤ r j) (j : Fin b) :
    (run .truncated A B (rows ++ rest)).remaining j ≤ (run .truncated A B rows).remaining j := by
  induction rest using List.reverseRecOn with
  | nil => simp
  | append_singleton rest r ih =>
    have h' : ∀ x ∈ rows ++ rest, ∀ j, 0 ≤ x j := fun x hx => hrows x (by
      simp only [List.mem_append] at hx ⊢
      tauto)
    have hr : ∀ j, 0 ≤ r j := hrows r (by simp)
    have h0 := ((run_truncated_spec A B hB (rows ++ rest) h').1 j).1
    refine le_trans ?_ (ih h')
    rw [← List.append_assoc, run_append_singleton, remaining_step_truncated]
    split_ifs
    · linarith [le_min (hr j) h0]
    · simp

/-- A truncated step on a nonnegative row from nonnegative remaining budgets collects a
nonnegative payment. -/
private theorem revenue_run_truncated_append_singleton_sub_nonneg
    (A : List (Fin b → ℝ) → Option (Fin b)) (B : Fin b → ℝ) (rows : List (Fin b → ℝ))
    (row : Fin b → ℝ) (hrem : ∀ j, 0 ≤ (run .truncated A B rows).remaining j)
    (hrow : ∀ j, 0 ≤ row j) :
    0 ≤ (run .truncated A B (rows ++ [row])).revenue - (run .truncated A B rows).revenue := by
  rw [run_append_singleton, revenue_step_truncated, add_sub_cancel_left]
  refine Finset.sum_nonneg fun j _ => ?_
  split_ifs
  · exact le_min (hrow j) (hrem j)
  · exact le_rfl

/-- **Greedy is 1/2-competitive for AdWords.** Let $I$ be an AdWords instance with $q$ queries,
$b$ bidders, budgets $B_j > 0$ and bids $0 \le b_{tj} \le B_j$, the queries arriving in the order
of their indices $t = 0, 1, \dots, q - 1$, and let a policy be run on them in the truncated-spend
model, where a query assigned to bidder $j$ pays $\min(b_{tj}, r_j)$, with $r_j$ the remaining
budget of $j$. Suppose the policy is greedy: on every prefix of the input, the revenue it
collects on the next query is at least $\min(b_{tj}, r_j)$ for every bidder $j$, that is, it
proposes a bidder maximizing this effective payment, or no bidder when every effective payment
is zero. Then for all pairwise disjoint sets $A_j$ of queries, its revenue is at least
$\frac12 \sum_j \min(B_j, \sum_{t \in A_j} b_{tj})$, half the revenue of the offline assignment
of the queries in $A_j$ to bidder $j$ in the same model. No small-bid assumption is needed.

Mehta's Theorem 5.1 assumes bids are capped by budgets ($b_{tj} \le B_j$); the general bound
for all nonnegative bids (without the cap) is proved here.

Source: [A. Mehta, *Online Matching and Ad Allocation* (§5.2, Algorithm 8 and Theorem 5.1, with
its proof)][mehta2013online]. -/
theorem greedy_half_competitive (I : Instance q b)
    (policy : List (Fin b → ℝ) → Option (Fin b))
    (hpolicy : ∀ rows row rest, rows ++ row :: rest = List.ofFn I.bid → ∀ j,
      min (row j) ((run .truncated policy I.budget rows).remaining j) ≤
        (run .truncated policy I.budget (rows ++ [row])).revenue -
          (run .truncated policy I.budget rows).revenue)
    (A : Fin b → Finset (Fin q)) (hA : Pairwise (Function.onFun Disjoint A)) :
    (∑ j, min (I.budget j) (∑ t ∈ A j, I.bid t j)) / 2 ≤
      (run .truncated policy I.budget (List.ofFn I.bid)).revenue := by
  classical
  have hB : ∀ j, 0 ≤ I.budget j := fun j => (I.budget_pos j).le
  have hσ : ∀ r ∈ List.ofFn I.bid, ∀ j, 0 ≤ r j := by
    intro r hr j
    obtain ⟨t, rfl⟩ := List.mem_ofFn.mp hr
    exact I.bid_nonneg t j
  have htake : ∀ k, ∀ r ∈ (List.ofFn I.bid).take k, ∀ j, 0 ≤ r j :=
    fun k r hr => hσ r (List.mem_of_mem_take hr)
  have hsnoc : ∀ t : Fin q,
      (List.ofFn I.bid).take t ++ [I.bid t] = (List.ofFn I.bid).take ((t : ℕ) + 1) := by
    intro t
    rw [List.take_add_one]
    simp
  have hsplit : ∀ t : Fin q,
      (List.ofFn I.bid).take t ++ I.bid t :: (List.ofFn I.bid).drop ((t : ℕ) + 1) =
        List.ofFn I.bid := by
    intro t
    have h := List.take_append_drop ((t : ℕ) + 1) (List.ofFn I.bid)
    rw [← hsnoc t] at h
    simpa using h
  have hfull : (List.ofFn I.bid).take q = List.ofFn I.bid :=
    List.take_of_length_le (by simp)
  -- the ledger before query `k`, and Greedy's payment on query `t`
  let pre : ℕ → Ledger b := fun k => run .truncated policy I.budget ((List.ofFn I.bid).take k)
  let g : Fin q → ℝ := fun t => (pre ((t : ℕ) + 1)).revenue - (pre t).revenue
  have hspec : ∀ k, (∀ j, 0 ≤ (pre k).remaining j ∧ (pre k).remaining j ≤ I.budget j) ∧
      (pre k).revenue = ∑ j, (I.budget j - (pre k).remaining j) :=
    fun k => run_truncated_spec policy I.budget hB _ (htake k)
  have hgreedy : ∀ t : Fin q, ∀ j, min (I.bid t j) ((pre t).remaining j) ≤ g t := by
    intro t j
    have h := hpolicy _ _ _ (hsplit t) j
    rw [hsnoc t] at h
    exact h
  have hg : ∀ t : Fin q, 0 ≤ g t := by
    intro t
    have h := revenue_run_truncated_append_singleton_sub_nonneg policy I.budget
      ((List.ofFn I.bid).take t) (I.bid t) (fun j => ((hspec t).1 j).1) (I.bid_nonneg t)
    rw [hsnoc t] at h
    exact h
  have hfinal : ∀ t : Fin q, ∀ j, (pre q).remaining j ≤ (pre t).remaining j := by
    intro t j
    have h := remaining_run_truncated_append_le policy I.budget hB ((List.ofFn I.bid).take t)
      ((List.ofFn I.bid).drop t) (by rw [List.take_append_drop]; exact hσ) j
    rw [List.take_append_drop] at h
    change (run .truncated policy I.budget ((List.ofFn I.bid).take q)).remaining j ≤ _
    rw [hfull]
    exact h
  -- Greedy's revenue is the sum of its payments
  have htotal : ∑ t, g t = (pre q).revenue := by
    have h := Fin.sum_univ_eq_sum_range (fun k => (pre (k + 1)).revenue - (pre k).revenue) q
    have h2 := Finset.sum_range_sub (fun k => (pre k).revenue) q
    rw [h2] at h
    rw [h]
    simp [pre, run_nil]
  -- the offline revenue of bidder `j` is charged to its spend and to Greedy's payments on `A j`
  have hcharge : ∀ j, min (I.budget j) (∑ t ∈ A j, I.bid t j) ≤
      (I.budget j - (pre q).remaining j) + ∑ t ∈ A j, g t := by
    intro j
    have hspend : 0 ≤ I.budget j - (pre q).remaining j := sub_nonneg.mpr ((hspec q).1 j).2
    by_cases h : ∃ t ∈ A j, (pre t).remaining j < I.bid t j
    · obtain ⟨t, ht, hlt⟩ := h
      have h1 : (pre t).remaining j ≤ g t := by
        have := hgreedy t j
        rwa [min_eq_right hlt.le] at this
      have h2 := hfinal t j
      have h3 : g t ≤ ∑ t' ∈ A j, g t' := Finset.single_le_sum (fun t' _ => hg t') ht
      calc min (I.budget j) (∑ t ∈ A j, I.bid t j) ≤ I.budget j := min_le_left _ _
        _ ≤ _ := by linarith
    · simp only [not_exists, not_and, not_lt] at h
      have hle : ∑ t ∈ A j, I.bid t j ≤ ∑ t ∈ A j, g t := Finset.sum_le_sum fun t ht => by
        have := hgreedy t j
        rwa [min_eq_left (h t ht)] at this
      calc min (I.budget j) (∑ t ∈ A j, I.bid t j) ≤ ∑ t ∈ A j, I.bid t j := min_le_right _ _
        _ ≤ _ := by linarith
  -- the payments on the disjoint sets `A j` add up to at most Greedy's total payment
  have hdisj : ∑ j, ∑ t ∈ A j, g t ≤ ∑ t, g t := by
    rw [← Finset.sum_biUnion fun i _ j _ hij => hA hij]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun t _ _ => hg t
  have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hcharge j
  rw [Finset.sum_add_distrib, ← (hspec q).2] at hsum
  have hrev : (pre q).revenue = (run .truncated policy I.budget (List.ofFn I.bid)).revenue := by
    change (run .truncated policy I.budget ((List.ofFn I.bid).take q)).revenue = _
    rw [hfull]
  linarith

end Cslib.Algorithms.Lean.Online.AdWords
