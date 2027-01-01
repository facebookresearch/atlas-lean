/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Online.ListUpdate
public import CSLibExt.MachineLearning.DistinctTries
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic

/-!
# The mean cost of move-to-front after a number of independent requests, and its limit

A list holds $n$ items. Each request names an item, independently of the others, item $x$ with
probability $p_x > 0$; the request costs the position of the item in the list, and move-to-front
then moves the item to the front. How much does a request cost on average after $t$ requests, and
how fast does this mean forget the initial order?

* `meanCost`: the mean cost of the request after $t$ independent requests of law $p$, from an
  initial list $M$.
* `sum_before_mtfFinal`: for real weights with $\sum_k p_k = 1$, distinct items $j, k$ with
  $r = p_j + p_k \ne 0$ and an initial list $M$ holding every item once, the request sequences of
  length $t$ after which $j$ is before $k$ have total weight
  $(p_j/r) (1 - (1 - r)^t) + b (1 - r)^t$, where $b$ is $1$ if $j$ is before $k$ in $M$ and $0$
  otherwise; for probabilities, this is the probability that $j$ is before $k$.
* `meanCost_eq`: for probabilities $p_x > 0$ summing to $1$ and an initial list $M$ holding every
  item once, the mean cost after $t$ requests is the mean number of distinct tries for the weights
  $p$ plus a sum of terms $p_x (1 - p_x - p_j)^t (b_{jx} - p_j/(p_x + p_j))$ over the items
  $j \ne x$, where $b_{jx}$ is $1$ if $j$ is before $x$ in $M$ and $0$ otherwise.
* `tendsto_meanCost`: for probabilities $p_x > 0$ summing to $1$ and an initial list holding every
  item once, the mean cost tends to $1 + \sum_{i \ne j} p_i p_j / (p_i + p_j)$.

**Reading.** For two items of probabilities $1/4$ and $3/4$, with the rare one first in the list,
the first request costs $7/4$ on average and every later one $11/8$. For three items of probability
$1/3$, in the initial list $(1, 2, 3)$, the mean cost after $t$ requests is $2$ for every $t$
(tests).

## References

* J. McCabe, *On serial files with relocatable records*, Operations Research 13(4), 1965.
* R. L. Rivest, *On self-organizing sequential search heuristics*, Communications of the ACM 19(2),
  1976.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.Online.MoveToFrontRandomRequests

open Finset Filter Topology Cslib.Algorithms.Lean.Online.ListUpdate
  Cslib.MachineLearning.DistinctTries

variable {n : ℕ}

/-- **The mean cost of the request after $t$ independent requests of law $p$.** Let $p$ give each of
the $n$ items a real weight and let $M$ be a list of the items. A sequence of $t$ requests
$\sigma = (\sigma_1, \dots, \sigma_t)$ gets the weight $\prod_s p_{\sigma_s}$, and move-to-front
serves it from $M$ in this order. The mean cost is

$$\sum_{\sigma} \prod_s p_{\sigma_s} \sum_x p_x\, c(L_\sigma, x),$$

where $L_\sigma$ is the list after the $t$ requests and $c(L, x)$ is the position of $x$ in $L$,
counting from $1$, or the length of $L$ plus $1$ when $x$ is not in $L$. When the $p_x$ are
probabilities summing to $1$, it is the mean cost of request $t + 1$ when the requests are
independent, item $x$ with probability $p_x$.

Source: introduced here, as notation, for the cost of move-to-front under independent requests of J.
McCabe, *On serial files with relocatable records*, Operations Research 13(4), 1965. -/
noncomputable def meanCost (p : Fin n → ℝ) (M : List (Fin n)) (t : ℕ) : ℝ :=
  ∑ σ : Fin t → Fin n, (∏ s, p (σ s)) *
    ∑ x, p x * (accessCost (mtfFinal M (List.ofFn σ)) x : ℝ)

-- A sum over the request sequences of length `t + 1` splits off the first request.
private lemma sum_succ (p : Fin n → ℝ) (t : ℕ) (g : List (Fin n) → ℝ) :
    ∑ σ : Fin (t + 1) → Fin n, (∏ s, p (σ s)) * g (List.ofFn σ) =
      ∑ x, p x * ∑ σ : Fin t → Fin n, (∏ s, p (σ s)) * g (x :: List.ofFn σ) := by
  rw [← (Fin.consEquiv fun _ => Fin n).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun σ _ => ?_
  simp [Fin.consEquiv, Fin.prod_univ_succ, List.ofFn_succ, mul_assoc]

-- The weights of the request sequences of length `t` add up to `(∑ p)^t`.
private lemma sum_prod (p : Fin n → ℝ) (t : ℕ) :
    ∑ σ : Fin t → Fin n, ∏ s, p (σ s) = (∑ x, p x) ^ t := by
  rw [← Fintype.prod_sum (fun _ x => p x)]
  simp

-- Move-to-front keeps a list that holds every item once.
private lemma mtfFinal_perm {M : List (Fin n)} (hM : M.Nodup) (hall : ∀ x, x ∈ M) :
    ∀ σ : List (Fin n), (mtfFinal M σ).Nodup ∧ ∀ x, x ∈ mtfFinal M σ := by
  intro σ
  induction σ generalizing M with
  | nil => exact ⟨hM, hall⟩
  | cons y σ ih =>
    have hp := mtf_perm (hall y) (M := M)
    exact ih (hp.nodup_iff.2 hM) fun x => hp.mem_iff.2 (hall x)

-- Before `i`: the indicator that `j` comes before `i` in a list.
private noncomputable def before (L : List (Fin n)) (i j : Fin n) : ℝ :=
  if L.idxOf j < L.idxOf i then 1 else 0

-- After one move-to-front step, the weighted indicator that `j` is before `i`.
private lemma sum_before_mtf {p : Fin n → ℝ} (hp : ∑ k, p k = 1) {M : List (Fin n)}
    (hM : M.Nodup) (hall : ∀ x, x ∈ M) {i j : Fin n} (hij : i ≠ j) :
    ∑ x, p x * before (mtf M x) i j = p j + (1 - p i - p j) * before M i j := by
  have hf : ∀ x, before (mtf M x) i j = before M i j +
      ((if x = j then 1 - before M i j else 0) + (if x = i then -before M i j else 0)) := by
    intro x
    by_cases hxj : x = j
    · subst hxj
      have : (mtf M x).idxOf x < (mtf M x).idxOf i := by
        rw [mtf, List.idxOf_cons_self, List.idxOf_cons_ne _ (Ne.symm hij)]
        omega
      simp [before, this, Ne.symm hij]
    by_cases hxi : x = i
    · subst hxi
      simp [before, mtf, hxj]
    · have h := idxOf_mtf_lt_iff hM (hall x) (hall j) (hall i) (Ne.symm hxj) (Ne.symm hxi)
      simp only [before, hxi, hxj, ite_false, add_zero, h]
  simp_rw [hf, mul_add, sum_add_distrib, mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true,
    ← sum_mul, hp]
  ring

/-- **After $t$ independent requests of law $p$ from a list holding every item once, an item
$j \ne k$ is before item $k$ with probability $(p_j/r) (1 - (1 - r)^t) + b (1 - r)^t$, where
$r = p_j + p_k \ne 0$ and $b$ is $1$ if $j$ is before $k$ in the initial list and $0$ otherwise.**
Let $p$ give each of the $n$ items a real weight with $\sum_k p_k = 1$, let $M$ be a list holding
every item once, and let $j \ne k$ be items with $r = p_j + p_k \ne 0$. Item $j$ is before item $i$
after the requests exactly when the last request for $j$ or $k$ was a request for $j$, or when
neither was requested and $j$ was before $i$ in $M$. Summed over the request sequences $\sigma$ of
length $t$ with the weights $\prod_s p_{\sigma_s}$, the indicator that $j$ is before $k$ in the list
after the requests is

$$\frac{p_j}{r} \bigl(1 - (1 - r)^t\bigr) + b\, (1 - r)^t,$$

with $b = 1$ if $j$ is before $k$ in $M$ and $b = 0$ otherwise. For probabilities, this is the
probability that $j$ is before $k$ after $t$ independent requests.

Source: in substance, J. McCabe, *On serial files with relocatable records*, Operations Research
13(4), 1965, and R. L. Rivest, *On self-organizing sequential search heuristics*, Communications of
the ACM 19(2), 1976, for the limit $p_j/(p_j + p_k)$. Derived here: the formula for every $t$. -/
theorem sum_before_mtfFinal {p : Fin n → ℝ} (hp : ∑ k, p k = 1) {M : List (Fin n)}
    (hM : M.Nodup) (hall : ∀ x, x ∈ M) {j k : Fin n} (hkj : k ≠ j) (hr : p k + p j ≠ 0)
    (t : ℕ) :
    ∑ σ : Fin t → Fin n, (∏ s, p (σ s)) *
        (if (mtfFinal M (List.ofFn σ)).idxOf j < (mtfFinal M (List.ofFn σ)).idxOf k
          then 1 else 0) =
      p j / (p k + p j) * (1 - (1 - p k - p j) ^ t) +
        (if M.idxOf j < M.idxOf k then 1 else 0) * (1 - p k - p j) ^ t := by
  change ∑ σ : Fin t → Fin n, (∏ s, p (σ s)) * before (mtfFinal M (List.ofFn σ)) k j =
    p j / (p k + p j) * (1 - (1 - p k - p j) ^ t) + before M k j * (1 - p k - p j) ^ t
  induction t generalizing M with
  | zero => simp [mtfFinal]
  | succ t ih =>
    rw [sum_succ p t (fun L => before (mtfFinal M L) k j)]
    simp only [mtfFinal]
    have hx : ∀ x, ∑ σ : Fin t → Fin n, (∏ s, p (σ s)) * before (mtfFinal (mtf M x)
        (List.ofFn σ)) k j = p j / (p k + p j) * (1 - (1 - p k - p j) ^ t) +
          before (mtf M x) k j * (1 - p k - p j) ^ t := by
      intro x
      have hperm := mtf_perm (hall x) (M := M)
      exact ih (hperm.nodup_iff.2 hM) fun y => hperm.mem_iff.2 (hall y)
    simp_rw [hx, mul_add, sum_add_distrib, ← sum_mul, hp, ← mul_assoc, ← sum_mul]
    have hs := sum_before_mtf hp hM hall hkj
    simp_rw [mul_comm (p _) (before _ k j)] at hs ⊢
    rw [hs]
    field_simp
    ring

/-- **For probabilities $p_x > 0$ and an initial list $M$ holding every item once, the mean cost
after $t$ requests is the mean number of distinct tries plus terms
$p_x (1 - p_x - p_j)^t (b_{jx} - p_j/(p_x + p_j))$, with $b_{jx} = 1$ if $j$ is before $x$ in $M$
and $b_{jx} = 0$ otherwise.** Let $p_x > 0$ be the probabilities of the $n$ items, with
$\sum_x p_x = 1$, and let $M$ be a list holding every item once. Then for every $t$ the mean cost of
the request after $t$ independent requests of law $p$ is

$$
\sum_x p_x\, T_x + \sum_x \sum_{j \ne x} p_x (1 - p_x - p_j)^t \Bigl(b_{jx} -
\frac{p_j}{p_x + p_j}\Bigr),
$$

where $T_x$ is the mean number of distinct tries until $x$ comes when each try chooses among the
items not tried yet with probabilities proportional to $p$.

Source: in substance, for the stationary part, J. McCabe, *On serial files with relocatable
records*, Operations Research 13(4), 1965, and R. L. Rivest, *On self-organizing sequential search
heuristics*, Communications of the ACM 19(2), 1976. Derived here: the formula for every $t$. -/
theorem meanCost_eq {p : Fin n → ℝ} (hp : ∀ k, 0 < p k) (hp1 : ∑ k, p k = 1)
    {M : List (Fin n)} (hM : M.Nodup) (hall : ∀ x, x ∈ M) (t : ℕ) :
    meanCost p M t = ∑ x, p x * meanTries p x +
      ∑ x, ∑ j ∈ univ.erase x, p x * (1 - p x - p j) ^ t *
        ((if M.idxOf j < M.idxOf x then 1 else 0) - p j / (p x + p j)) := by
  -- the cost of `x` is one plus the number of items before it
  have hcost : ∀ σ : Fin t → Fin n, ∀ x, (accessCost (mtfFinal M (List.ofFn σ)) x : ℝ) =
      1 + ∑ j ∈ univ.erase x, before (mtfFinal M (List.ofFn σ)) x j := by
    intro σ x
    obtain ⟨hnd, hmem⟩ := mtfFinal_perm hM hall (List.ofFn σ)
    set L := mtfFinal M (List.ofFn σ)
    have hc := card_before hnd (hmem x)
    have htf : L.toFinset = univ := eq_univ_of_forall fun y => List.mem_toFinset.2 (hmem y)
    rw [htf] at hc
    rw [accessCost, Nat.cast_add, Nat.cast_one, add_comm, ← hc, card_filter]
    push_cast
    rw [← sum_erase_add _ _ (mem_univ x)]
    simp [before]
  have hmean := (triesLaw_before hp).2.2
  have hs : ∑ σ : Fin t → Fin n, (∏ s, p (σ s)) = 1 := by rw [sum_prod, hp1, one_pow]
  have hpair : ∀ x, ∀ j ∈ univ.erase x, ∑ σ : Fin t → Fin n, (∏ s, p (σ s)) *
      before (mtfFinal M (List.ofFn σ)) x j =
        p j / (p x + p j) * (1 - (1 - p x - p j) ^ t) + before M x j * (1 - p x - p j) ^ t :=
    fun x j hj => sum_before_mtfFinal hp1 hM hall (ne_of_mem_erase hj).symm
      (by linarith [hp x, hp j]) t
  have e1 : ∀ x, ∑ σ : Fin t → Fin n, (∏ s, p (σ s)) * (p x * (accessCost (mtfFinal M
      (List.ofFn σ)) x : ℝ)) = p x * (1 + ∑ j ∈ univ.erase x, p j / (p x + p j)) +
        ∑ j ∈ univ.erase x, p x * (1 - p x - p j) ^ t * (before M x j - p j / (p x + p j)) := by
    intro x
    calc ∑ σ : Fin t → Fin n, (∏ s, p (σ s)) * (p x * (accessCost (mtfFinal M
          (List.ofFn σ)) x : ℝ))
        = p x * ∑ σ : Fin t → Fin n, (∏ s, p (σ s)) + p x * ∑ j ∈ univ.erase x,
            ∑ σ : Fin t → Fin n, (∏ s, p (σ s)) * before (mtfFinal M (List.ofFn σ)) x j := by
          rw [← sum_comm, mul_sum, mul_sum, ← sum_add_distrib]
          refine sum_congr rfl fun σ _ => ?_
          rw [hcost σ x, ← mul_sum]
          ring
      _ = _ := by
          rw [hs, sum_congr rfl (hpair x), mul_one, mul_add, mul_one, add_assoc, mul_sum, mul_sum,
            ← sum_add_distrib]
          congr 1
          exact sum_congr rfl fun j _ => by ring
  simp only [meanCost, mul_sum]
  rw [sum_comm]
  simp_rw [e1, hmean, sum_add_distrib]
  rfl

/-- **For probabilities $p_x > 0$ and an initial list holding every item once, the mean cost of
move-to-front tends to $1 + \sum_{i \ne j} p_i p_j / (p_i + p_j)$.** Let $p_x > 0$ be the
probabilities of the $n$ items, with $\sum_x p_x = 1$, and let $M$ be a list holding every item
once. Then the mean cost of the request after $t$ independent requests of law $p$ tends, as $t$
tends to infinity, to

$$1 + \sum_i \sum_{j \ne i} \frac{p_i p_j}{p_i + p_j},$$

the mean number of distinct tries until the right item when the right item is $i$ with probability
$p_i$.

Source: in substance, J. McCabe, *On serial files with relocatable records*, Operations Research
13(4), 1965, and R. L. Rivest, *On self-organizing sequential search heuristics*, Communications of
the ACM 19(2), 1976, for the value of the limit. Derived here: the statement, from the formula for
every $t$. -/
theorem tendsto_meanCost {p : Fin n → ℝ} (hp : ∀ k, 0 < p k) (hp1 : ∑ k, p k = 1)
    {M : List (Fin n)} (hM : M.Nodup) (hall : ∀ x, x ∈ M) :
    Tendsto (meanCost p M) atTop
      (𝓝 (1 + ∑ i, ∑ j ∈ univ.erase i, p i * p j / (p i + p j))) := by
  have hlim : 1 + ∑ i, ∑ j ∈ univ.erase i, p i * p j / (p i + p j) =
      ∑ x, p x * meanTries p x + ∑ x, ∑ j ∈ univ.erase x, p x * 0 *
        ((if M.idxOf j < M.idxOf x then 1 else 0) - p j / (p x + p j)) := by
    rw [(calibrated_tries hp).1, hp1]
    simp
  rw [hlim, show meanCost p M = fun t => _ from funext (meanCost_eq hp hp1 hM hall)]
  refine tendsto_const_nhds.add (tendsto_finsetSum _ fun x _ => tendsto_finsetSum _ fun j hj =>
    ((tendsto_const_nhds.mul ?_).mul tendsto_const_nhds))
  have hjx : j ≠ x := ne_of_mem_erase hj
  have hle : p x + p j ≤ 1 := by
    rw [← hp1, ← sum_pair (Ne.symm hjx)]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun k _ _ => (hp k).le
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith [hp x, hp j])

end Cslib.Algorithms.Lean.Online.MoveToFrontRandomRequests
