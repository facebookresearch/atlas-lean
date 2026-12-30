/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Scheduling.SingleMachine.SmithRule
public import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Searching for a hidden object

An object is hidden in one of several boxes. In which order should they be searched? A search
of a box costs something and may miss the object even when it is there.

**Setting.** There are finitely many boxes $k$, with real numbers $p_k$, $q_k$ and $c_k$. The
numbers $p_k \ge 0$ are weights for the place of the object; when they sum to one they are the
probabilities that the object is in box $k$, and only then are the weights below probabilities.
A search of box $k$ costs $c_k$ and, if the object is in box $k$, finds it with probability
$q_k \in [0, 1]$, independently of the earlier searches. A plan is a finite list
$\sigma = (\sigma_0, \sigma_1, \dots)$ of boxes, in which a box may occur several times, and
$m_t(k)$ is the number of searches of box $k$ among $\sigma_0, \dots, \sigma_{t-1}$. The search
at position $t$ finds the object, and no earlier search does, with weight
$w_t = p_{\sigma_t} (1 - q_{\sigma_t})^{m_t(\sigma_t)} q_{\sigma_t}$, and its index is
$w_t / c_{\sigma_t}$. A plan pays each search until the object is found or the plan ends.

* `notFound`, `expectedCost`, `findProb`, `foundProb`: the weight of the object not found by the
  first $t$ searches of a plan, the expected cost of a plan, the weight of finding the object at
  a given search, and the weight of finding it within the plan.
* `IsIndexOrder`, `IsGreedy`: plans whose indices do not increase, and plans that search at every
  step a box of largest index, both with the comparisons of indices written without quotients.
* `expectedCost_le_of_isIndexOrder`: for every real $p$, $q$ and $c$, a plan whose indices do not
  increase has the least expected cost among the plans with the same number of searches of each
  box.
* `isIndexOrder_of_isGreedy`: for $p \ge 0$, $q \in [0, 1]$ and $c \ge 0$, the indices of a
  greedy plan do not increase.
* `exists_isGreedy`: for positive costs and at least one box, there is a greedy plan of every
  length.
* `foundProb_le_of_isGreedy`: for $p \ge 0$ and $q \in [0, 1]$, with unit costs, a greedy plan of
  $n$ searches finds the object with the largest probability (the largest weight when $p$ does
  not sum to one) among all plans of $n$ searches.

**Reading.** The search at position $t$ of a plan, the $(m_t(\sigma_t) + 1)$-th search of box
$\sigma_t$, is a job of processing time $c_{\sigma_t}$ and weight $w_t$. Once the number of
searches of each box is fixed, the expected cost of a plan is the total weighted completion
time of these jobs plus a number that does not depend on their order, and the rule of
nonincreasing indices is Smith's rule for these jobs. A greedy plan searches next a box where
the object is most likely to be found now per unit cost, which need not be the most likely
box: with two boxes of probabilities $2/3$ and $1/3$, detection probabilities $1/4$
and $1$ and unit costs, the greedy plan of two searches starts with the less likely box and has
expected cost $5/3$, against $11/6$ for the other order.

## References

* J. Matula, *A periodic optimal search*, American Mathematical Monthly 71 (1964).
* W. L. Black, *Discrete sequential search*, Information and Control 8 (1965).
* L. D. Stone, *Theory of Optimal Search*, Academic Press, 1975.
* W. E. Smith, *Various Optimizers for Single-Stage Production*, Naval Research Logistics
  Quarterly 3 (1956).
* N. Shakhlevich, *Scheduling: Models and Algorithms*, School of Computing, University of Leeds,
  2004/2005, Handout 2.
-/

@[expose] public section

open Finset Cslib.Scheduling.SingleMachine

namespace Cslib.Algorithms.Lean.HiddenObjectSearch

variable {K : Type*} [Fintype K] [DecidableEq K]

/-- **Weight of the object not found by the first searches of a plan.** Let there be finitely many
boxes $k$ with real numbers $p_k$ and $q_k$, let $\sigma = (\sigma_0, \sigma_1, \dots)$ be a list of
boxes and $t \in \mathbb{N}$, and let $m_t(k)$ be the number of searches of box $k$ among $\sigma_0,
\dots, \sigma_{t-1}$ (in all of $\sigma$ when $t$ exceeds its length). The number $U_t = \sum_k p_k
(1 - q_k)^{m_t(k)}$. When the $p_k \ge 0$ sum to one, the object is in box $k$ with probability
$p_k$, and each search of box $k$ finds it there with probability $q_k \in [0, 1]$, independently,
$U_t$ stands for the probability that the first $t$ searches do not find it.

Source: the probability that the object is not yet found, in the search problem of W. L. Black,
*Discrete sequential search*, Information and Control 8 (1965), and L. D. Stone, *Theory of Optimal
Search*, Academic Press, 1975; written here as a sum over the boxes. -/
noncomputable def notFound (p q : K → ℝ) (σ : List K) (t : ℕ) : ℝ :=
  ∑ k, p k * (1 - q k) ^ (σ.take t).count k

/-- **Expected cost of a plan.** Let there be finitely many boxes $k$ with real numbers $p_k$, $q_k$
and $c_k$, and let $\sigma = (\sigma_0, \dots, \sigma_{n-1})$ be a list of boxes. The number
$\sum_{t < n} c_{\sigma_t} U_t$, where $U_t = \sum_k p_k (1 - q_k)^{m_t(k)}$ and $m_t(k)$ is the
number of searches of box $k$ among $\sigma_0, \dots, \sigma_{t-1}$. When the $p_k \ge 0$ sum to
one, the object is in box $k$ with probability $p_k$, and each search of box $k$ costs $c_k$ and
finds the object there with probability $q_k \in [0, 1]$, independently, it stands for the mean cost
paid until the object is found or the plan ends.

Source: the expected cost of a search plan, in the search problem of W. L. Black, *Discrete
sequential search*, Information and Control 8 (1965), and L. D. Stone, *Theory of Optimal Search*,
Academic Press, 1975; written here for a finite plan, which stops at its end. -/
noncomputable def expectedCost (p q c : K → ℝ) (σ : List K) : ℝ :=
  ∑ t : Fin σ.length, c σ[t] * notFound p q σ t

/-- **Weight of finding the object at a search of a plan.** Let there be finitely many boxes $k$
with real numbers $p_k$ and $q_k$, let $\sigma$ be a list of boxes and $t$ a position of $\sigma$,
and let $m$ be the number of searches of box $\sigma_t$ among $\sigma_0, \dots, \sigma_{t-1}$. The
number $p_{\sigma_t} (1 - q_{\sigma_t})^{m} q_{\sigma_t}$. When the $p_k \ge 0$ sum to one, the
object is in box $k$ with probability $p_k$, and each search of box $k$ finds it there with
probability $q_k \in [0, 1]$, independently, it stands for the probability that the search at
position $t$ finds the object and no earlier search does.

Source: the probability of finding the object at a given search, in the search problem of W. L.
Black, *Discrete sequential search*, Information and Control 8 (1965), and L. D. Stone, *Theory of
Optimal Search*, Academic Press, 1975; written here as a product. -/
noncomputable def findProb (p q : K → ℝ) (σ : List K) (t : Fin σ.length) : ℝ :=
  p σ[t] * (1 - q σ[t]) ^ (σ.take t).count σ[t] * q σ[t]

/-- **Weight of finding the object within a plan.** Let there be finitely many boxes $k$ with real
numbers $p_k$ and $q_k$, let $\sigma$ be a list of boxes and $n_k$ the number of searches of box $k$
in $\sigma$. The number $\sum_k p_k (1 - (1 - q_k)^{n_k})$. When the $p_k \ge 0$ sum to one, the
object is in box $k$ with probability $p_k$, and each search of box $k$ finds it there with
probability $q_k \in [0, 1]$, independently, it stands for the probability that the plan finds the
object.

Source: the probability of detection of a search plan, in the search problem of W. L. Black,
*Discrete sequential search*, Information and Control 8 (1965), and L. D. Stone, *Theory of Optimal
Search*, Academic Press, 1975; written here as a sum over the boxes. -/
noncomputable def foundProb (p q : K → ℝ) (σ : List K) : ℝ :=
  ∑ k, p k * (1 - (1 - q k) ^ σ.count k)

/-- **Plan with nonincreasing indices.** Let there be finitely many boxes $k$ with real numbers
$p_k$, $q_k$ and $c_k$. For a list $\sigma$ of boxes and a position $t$ of $\sigma$, let
$w_t = p_{\sigma_t} (1 - q_{\sigma_t})^{m_t} q_{\sigma_t}$, where $m_t$ is the number of searches
of box $\sigma_t$ among $\sigma_0, \dots, \sigma_{t-1}$. The plan $\sigma$ has nonincreasing
indices when $w_t c_{\sigma_s} \le w_s c_{\sigma_t}$ for all positions $s < t$; for positive
costs this says that $w_t / c_{\sigma_t}$ does not increase with $t$.

Source: the order of the index rule of D. Blackwell, as reported by J. Matula, *A periodic optimal
search*, American Mathematical Monthly 71 (1964), and of W. L. Black, *Discrete sequential
search*, Information and Control 8 (1965); written here with products instead of quotients. -/
def IsIndexOrder (p q c : K → ℝ) (σ : List K) : Prop :=
  ∀ s t : Fin σ.length, s < t → findProb p q σ t * c σ[s] ≤ findProb p q σ s * c σ[t]

/-- **Greedy plan.** Let there be finitely many boxes $k$ with real numbers $p_k$, $q_k$ and
$c_k$. For a list $\sigma$ of boxes and $t \in \mathbb{N}$, let $m_t(k)$ be the number of searches
of box $k$ among $\sigma_0, \dots, \sigma_{t-1}$ and $v_t(k) = p_k (1 - q_k)^{m_t(k)} q_k$. The
plan $\sigma$ is greedy when $v_t(k)\, c_{\sigma_t} \le v_t(\sigma_t)\, c_k$ for every position
$t$ of $\sigma$ and every box $k$; for positive costs this says that $\sigma_t$ has the largest
index $v_t(k) / c_k$ given the searches before it.

Source: the rule of D. Blackwell, as reported by J. Matula, *A periodic optimal search*, American
Mathematical Monthly 71 (1964), and of W. L. Black, *Discrete sequential search*, Information and
Control 8 (1965); written here with products instead of quotients. -/
def IsGreedy (p q c : K → ℝ) (σ : List K) : Prop :=
  ∀ (t : Fin σ.length) (k : K),
    p k * (1 - q k) ^ (σ.take t).count k * q k * c σ[t] ≤ findProb p q σ t * c k

/-! ### Counts along a plan -/

omit [Fintype K] [DecidableEq K] in
-- The first `t + 1` searches are the first `t` followed by the search at `t`.
private theorem take_succ_eq (σ : List K) (t : Fin σ.length) :
    σ.take (t + 1) = σ.take t ++ [σ[t]] := by
  rw [List.take_add_one, List.getElem?_eq_getElem t.isLt]
  rfl

omit [Fintype K] in
-- The count of a box rises by one at its own searches only.
private theorem count_take_succ (σ : List K) (t : Fin σ.length) (k : K) :
    (σ.take (t + 1)).count k = (σ.take t).count k + if σ[t] = k then 1 else 0 := by
  rw [take_succ_eq, List.count_append, List.count_singleton]
  simp [beq_iff_eq]

omit [Fintype K] in
-- Counts in a longer prefix are at least as large.
private theorem count_take_mono (σ : List K) {i j : ℕ} (h : i ≤ j) (k : K) :
    (σ.take i).count k ≤ (σ.take j).count k :=
  (List.take_sublist_take_left h).count_le k

omit [Fintype K] in
-- Counts in a prefix are at most those of the whole plan.
private theorem count_take_le (σ : List K) (i : ℕ) (k : K) :
    (σ.take i).count k ≤ σ.count k :=
  (List.take_sublist i σ).count_le k

omit [Fintype K] in
-- Every earlier search of a box is at some position: the `m`-th search of `k` exists.
private theorem exists_position (σ : List K) {k : K} {m : ℕ} (hm : m < σ.count k) :
    ∃ t : Fin σ.length, σ[t] = k ∧ (σ.take t).count k = m := by
  obtain ⟨j, hjm, hmin⟩ : ∃ j, m < (σ.take j).count k ∧ ∀ i < j, ¬ m < (σ.take i).count k := by
    classical
    have hex : ∃ j, m < (σ.take j).count k := ⟨σ.length, by rwa [List.take_length]⟩
    exact ⟨Nat.find hex, Nat.find_spec hex, fun i hi => Nat.find_min hex hi⟩
  have hjle : j ≤ σ.length := by
    by_contra h
    exact hmin σ.length (by omega) (by rwa [List.take_length])
  have hj0 : j ≠ 0 := by
    rintro rfl
    simp at hjm
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have hi : i < σ.length := by omega
  have hmi : ¬ m < (σ.take i).count k := hmin i (by omega)
  have hstep : (σ.take (i + 1)).count k = (σ.take i).count k + if σ[i] = k then 1 else 0 :=
    count_take_succ σ ⟨i, hi⟩ k
  refine ⟨⟨i, hi⟩, ?_, ?_⟩
  · change σ[i] = k
    by_contra hne
    simp only [hne, ↓reduceIte, add_zero] at hstep
    omega
  · change (σ.take i).count k = m
    split_ifs at hstep <;> omega

/-! ### The weight of the object not found -/

-- The weight not found drops by the weight found at each search.
private theorem notFound_succ (p q : K → ℝ) (σ : List K) (t : Fin σ.length) :
    notFound p q σ (t + 1) = notFound p q σ t - findProb p q σ t := by
  simp only [notFound, findProb, count_take_succ]
  rw [eq_sub_iff_add_eq, ← Finset.sum_erase_add _ _ (Finset.mem_univ σ[t]),
    ← Finset.sum_erase_add _ _ (Finset.mem_univ σ[t])]
  have h : ∀ k ∈ (univ : Finset K).erase σ[t],
      p k * (1 - q k) ^ ((σ.take t).count k + if σ[t] = k then 1 else 0) =
        p k * (1 - q k) ^ (σ.take t).count k := by
    intro k hk
    rw [ite_eq_right_iff.2 fun h => absurd h (Ne.symm (Finset.ne_of_mem_erase hk)), add_zero]
  rw [Finset.sum_congr rfl h, ite_eq_left_iff.2 fun h => absurd rfl h, pow_succ]
  ring

-- Summation by parts on `range n`.
private theorem sum_by_parts (S U : ℕ → ℝ) (n : ℕ) :
    ∑ t ∈ range n, (S (t + 1) - S t) * U t =
      ∑ t ∈ range n, S (t + 1) * (U t - U (t + 1)) + S n * U n - S 0 * U 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ, ih]
    ring

-- Prefix sums of the costs along a plan.
private noncomputable def prefixCost (c : K → ℝ) (σ : List K) (t : ℕ) : ℝ :=
  ((σ.take t).map c).sum

omit [Fintype K] [DecidableEq K] in
-- The prefix cost rises by the cost of the search at `t`.
private theorem prefixCost_succ (c : K → ℝ) (σ : List K) (t : Fin σ.length) :
    prefixCost c σ (t + 1) - prefixCost c σ t = c σ[t] := by
  rw [prefixCost, prefixCost, take_succ_eq]
  simp

-- The expected cost as weights found times prefix costs, plus the cost of the whole plan
-- times the weight never found.
private theorem expectedCost_eq (p q c : K → ℝ) (σ : List K) :
    expectedCost p q c σ =
      ∑ t : Fin σ.length, findProb p q σ t * prefixCost c σ (t + 1) +
        prefixCost c σ σ.length * notFound p q σ σ.length := by
  have h1 : expectedCost p q c σ = ∑ t ∈ range σ.length,
      (prefixCost c σ (t + 1) - prefixCost c σ t) * notFound p q σ t := by
    rw [expectedCost, ← Fin.sum_univ_eq_sum_range
      (fun t => (prefixCost c σ (t + 1) - prefixCost c σ t) * notFound p q σ t)]
    exact Finset.sum_congr rfl fun t _ => by rw [prefixCost_succ]
  have h2 : ∑ t : Fin σ.length, findProb p q σ t * prefixCost c σ (t + 1) =
      ∑ t ∈ range σ.length,
        prefixCost c σ (t + 1) * (notFound p q σ t - notFound p q σ (t + 1)) := by
    rw [← Fin.sum_univ_eq_sum_range (fun t => prefixCost c σ (t + 1) *
      (notFound p q σ t - notFound p q σ (t + 1)))]
    exact Finset.sum_congr rfl fun t _ => by rw [notFound_succ]; ring
  rw [h1, h2, sum_by_parts]
  simp [prefixCost]

/-! ### Searches as jobs -/

-- The job of the search at position `t`: its box and the number of earlier searches of it.
private def jobOf (σ : List K) {n : ℕ} (hσ : σ.length = n) (t : Fin σ.length) : K × Fin n :=
  (σ[t], ⟨(σ.take t).count σ[t], by
    have := (List.take_sublist (t : ℕ) σ).count_le σ[t]
    have h2 : (σ.take t).count σ[t] ≤ (σ.take t).length := List.count_le_length
    rw [List.length_take] at h2
    omega⟩)

-- The jobs of a plan, in its order.
private def jobs (σ : List K) {n : ℕ} (hσ : σ.length = n) : List (K × Fin n) :=
  List.ofFn (jobOf σ hσ)

omit [Fintype K] in
-- A job is a job of a plan exactly when its label is below the count of its box.
private theorem mem_jobs (σ : List K) {n : ℕ} (hσ : σ.length = n) (j : K × Fin n) :
    j ∈ jobs σ hσ ↔ (j.2 : ℕ) < σ.count j.1 := by
  constructor
  · intro h
    obtain ⟨t, rfl⟩ := List.mem_ofFn.1 h
    have h1 := count_take_succ σ t σ[t]
    simp only [↓reduceIte] at h1
    have h2 := count_take_le σ (t + 1) σ[t]
    change (σ.take t).count σ[t] < σ.count σ[t]
    omega
  · intro h
    obtain ⟨t, ht, hm⟩ := exists_position σ h
    refine List.mem_ofFn.2 ⟨t, ?_⟩
    obtain ⟨k, m⟩ := j
    simp only at ht hm
    rw [← ht] at hm ⊢
    simp only [jobOf, Prod.mk.injEq, true_and]
    exact Fin.ext hm

omit [Fintype K] in
-- A later search of the same box has a larger count before it.
private theorem count_take_lt (σ : List K) (s t : Fin σ.length) (hst : s < t) :
    (σ.take s).count σ[s] < (σ.take t).count σ[s] := by
  have a := count_take_succ σ s σ[s]
  simp only [↓reduceIte] at a
  have b := count_take_mono σ (show (s : ℕ) + 1 ≤ t from hst) σ[s]
  omega

omit [Fintype K] in
-- The jobs of a plan are distinct.
private theorem nodup_jobs (σ : List K) {n : ℕ} (hσ : σ.length = n) : (jobs σ hσ).Nodup := by
  refine List.nodup_ofFn.2 fun s t hst => ?_
  have h1 : σ[s] = σ[t] := congrArg Prod.fst hst
  have h2 : (σ.take s).count σ[s] = (σ.take t).count σ[t] :=
    congrArg (fun x : K × Fin n => (x.2 : ℕ)) hst
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have := count_take_lt σ s t hlt
    rw [h2, h1] at this
    exact lt_irrefl _ this
  · have := count_take_lt σ t s hlt
    rw [← h2, ← h1] at this
    exact lt_irrefl _ this

omit [Fintype K] in
-- The boxes of the jobs of a plan are the plan.
private theorem map_fst_jobs (σ : List K) {n : ℕ} (hσ : σ.length = n) :
    (jobs σ hσ).map Prod.fst = σ := by
  simp [jobs, List.map_ofFn, Function.comp_def, jobOf]

/-! ### The jobs of a plan as a schedule -/

section Schedule

variable (p q c : K → ℝ) (σ : List K)

-- Processing time of a job: the cost of its box when its label is below the count of its
-- box in `σ`, else `0`.
private noncomputable def jobTime (j : K × Fin σ.length) : ℝ :=
  if (j.2 : ℕ) < σ.count j.1 then c j.1 else 0

-- Weight of a job: the weight of finding the object at that search, else `0`.
private noncomputable def jobWeight (j : K × Fin σ.length) : ℝ :=
  if (j.2 : ℕ) < σ.count j.1 then p j.1 * (1 - q j.1) ^ (j.2 : ℕ) * q j.1 else 0

-- The jobs that no search of `σ` gives.
private noncomputable def absentJobs : List (K × Fin σ.length) :=
  ({j | ¬ (j.2 : ℕ) < σ.count j.1} : Finset (K × Fin σ.length)).toList

variable {σ}

-- Membership in the absent jobs.
private theorem mem_absentJobs (j : K × Fin σ.length) :
    j ∈ absentJobs σ ↔ ¬ (j.2 : ℕ) < σ.count j.1 := by
  simp [absentJobs]

-- The jobs of a rearrangement of `σ`, then the absent jobs, form a schedule.
private theorem isSchedule_jobs {ρ : List K} (hρ : ρ.length = σ.length)
    (hcount : ∀ k, ρ.count k = σ.count k) : IsSchedule (jobs ρ hρ ++ absentJobs σ) := by
  refine ⟨List.nodup_append.2 ⟨nodup_jobs ρ hρ, Finset.nodup_toList _, ?_⟩, fun j => ?_⟩
  · intro a ha b hb hab
    subst hab
    rw [mem_jobs, hcount] at ha
    exact (mem_absentJobs a).1 hb ha
  · by_cases h : (j.2 : ℕ) < σ.count j.1
    · exact List.mem_append_left _ ((mem_jobs ρ hρ j).2 (by rwa [hcount]))
    · exact List.mem_append_right _ ((mem_absentJobs j).2 h)

-- The completion time of the job at `t` is the cost of the first `t + 1` searches.
private theorem completionTime_jobOf {ρ : List K} (hρ : ρ.length = σ.length)
    (hcount : ∀ k, ρ.count k = σ.count k) (t : Fin ρ.length) :
    completionTime (jobTime c σ) (jobs ρ hρ ++ absentJobs σ) (jobOf ρ hρ t) =
      prefixCost c ρ (t + 1) := by
  have hmem : jobOf ρ hρ t ∈ jobs ρ hρ := List.mem_ofFn.2 ⟨t, rfl⟩
  rw [completionTime_append_of_mem _ _ hmem, completionTime]
  have hlen : (t : ℕ) < (jobs ρ hρ).length := by simp [jobs]
  have hget : (jobs ρ hρ)[(t : ℕ)] = jobOf ρ hρ t := by simp [jobs]
  rw [← hget, (nodup_jobs ρ hρ).idxOf_getElem _ hlen]
  have hmap : ((jobs ρ hρ).take (t + 1)).map (jobTime c σ) =
      ((jobs ρ hρ).take (t + 1)).map (c ∘ Prod.fst) := by
    refine List.map_congr_left fun x hx => ?_
    have hx' := (mem_jobs ρ hρ x).1 (List.mem_of_mem_take hx)
    rw [hcount] at hx'
    simp [jobTime, hx']
  rw [hmap, ← List.map_map, List.map_take, map_fst_jobs]
  rfl

-- The total weighted completion time of the jobs of a rearrangement of `σ`.
private theorem totalWeightedCompletionTime_jobs {ρ : List K} (hρ : ρ.length = σ.length)
    (hcount : ∀ k, ρ.count k = σ.count k) :
    totalWeightedCompletionTime (jobTime c σ) (jobWeight p q σ) (jobs ρ hρ ++ absentJobs σ) =
      ∑ t : Fin ρ.length, findProb p q ρ t * prefixCost c ρ (t + 1) := by
  rw [totalWeightedCompletionTime_eq_sum_map _ _ (isSchedule_jobs hρ hcount), List.map_append,
    List.sum_append]
  have h0 : ((absentJobs σ).map fun j =>
      jobWeight p q σ j * completionTime (jobTime c σ) (jobs ρ hρ ++ absentJobs σ) j).sum = 0 := by
    refine List.sum_eq_zero fun x hx => ?_
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
    simp [jobWeight, (mem_absentJobs j).1 hj]
  rw [h0, add_zero, jobs, List.map_ofFn, List.sum_ofFn]
  refine Finset.sum_congr rfl fun t _ => ?_
  have hmem := (mem_jobs ρ hρ (jobOf ρ hρ t)).1 (List.mem_ofFn.2 ⟨t, rfl⟩)
  rw [hcount] at hmem
  simp only [Function.comp_apply]
  have hC := completionTime_jobOf c hρ hcount t
  simp only [jobs] at hC
  rw [hC]
  simp only [jobWeight, hmem, ↓reduceIte]
  rfl

-- Nonincreasing indices give Smith's order of the jobs.
private theorem pairwise_jobs (h : IsIndexOrder p q c σ) :
    (jobs σ rfl ++ absentJobs σ).Pairwise fun i j =>
      jobTime c σ i * jobWeight p q σ j ≤ jobTime c σ j * jobWeight p q σ i := by
  have hpres : ∀ t : Fin σ.length, ((jobOf σ rfl t).2 : ℕ) < σ.count (jobOf σ rfl t).1 :=
    fun t => (mem_jobs σ rfl _).1 (List.mem_ofFn.2 ⟨t, rfl⟩)
  refine List.pairwise_append.2 ⟨?_, ?_, ?_⟩
  · refine List.pairwise_ofFn.2 fun {s t} hst => ?_
    simp only [jobTime, jobWeight, hpres, ↓reduceIte]
    have := h s t hst
    simp only [findProb] at this
    simp only [jobOf]
    linarith [mul_comm (c σ[s]) (p σ[t] * (1 - q σ[t]) ^ (σ.take t).count σ[t] * q σ[t]),
      mul_comm (c σ[t]) (p σ[s] * (1 - q σ[s]) ^ (σ.take s).count σ[s] * q σ[s])]
  · refine List.pairwise_of_forall_mem_list fun a ha b hb => ?_
    simp [jobTime, jobWeight, (mem_absentJobs a).1 ha, (mem_absentJobs b).1 hb]
  · intro a ha b hb
    simp [jobWeight, jobTime, (mem_absentJobs b).1 hb]

end Schedule

/-- **For all real numbers $p_k$, $q_k$ and $c_k$, a plan with nonincreasing indices has the
least expected cost among the plans with the same number of searches of each box.** Let there
be finitely many boxes $k$ with real numbers $p_k$, $q_k$ and $c_k$. For a list
$\sigma = (\sigma_0, \dots, \sigma_{n-1})$ of boxes let $m_t(k)$ be the number of searches of box
$k$ among $\sigma_0, \dots, \sigma_{t-1}$, $w_t(\sigma) = p_{\sigma_t}
(1 - q_{\sigma_t})^{m_t(\sigma_t)} q_{\sigma_t}$ and
$$E(\sigma) = \sum_{t < n} c_{\sigma_t} \sum_k p_k (1 - q_k)^{m_t(k)}.$$
If $w_t(\sigma) c_{\sigma_s} \le w_s(\sigma) c_{\sigma_t}$ for all positions $s < t$, then
$E(\sigma) \le E(\tau)$ for every list $\tau$ that is a rearrangement of $\sigma$.

Source: in substance the index rule of D. Blackwell, as reported by J. Matula, *A periodic optimal
search*, American Mathematical Monthly 71 (1964), of W. L. Black, *Discrete sequential search*,
Information and Control 8 (1965), and of L. D. Stone, *Theory of Optimal Search*, Academic Press,
1975. The comparison is Smith's rule for the jobs of the searches: W. E. Smith, *Various
Optimizers for Single-Stage Production*, Naval Research Logistics Quarterly 3 (1956);
N. Shakhlevich, *Scheduling: Models and Algorithms*, School of Computing, University of Leeds,
2004/2005, Handout 2, Theorem 1. Derived here: this form for plans with a fixed number of
searches of each box, with its proof. -/
theorem expectedCost_le_of_isIndexOrder {p q c : K → ℝ} {σ τ : List K}
    (hσ : IsIndexOrder p q c σ) (hτ : σ.Perm τ) :
    expectedCost p q c σ ≤ expectedCost p q c τ := by
  have hlen : τ.length = σ.length := hτ.length_eq.symm
  have hcount : ∀ k, τ.count k = σ.count k := fun k => (hτ.count_eq k).symm
  rw [expectedCost_eq, expectedCost_eq,
    ← totalWeightedCompletionTime_jobs p q c (σ := σ) rfl fun _ => rfl,
    ← totalWeightedCompletionTime_jobs p q c hlen hcount]
  have hextra : prefixCost c τ τ.length * notFound p q τ τ.length =
      prefixCost c σ σ.length * notFound p q σ σ.length := by
    simp only [prefixCost, List.take_length, notFound, hcount]
    rw [(hτ.map c).sum_eq]
  rw [hextra]
  exact add_le_add_left (totalWeightedCompletionTime_le_of_pairwise
    (isSchedule_jobs rfl fun _ => rfl) (isSchedule_jobs hlen hcount) (pairwise_jobs p q c hσ)) _

omit [Fintype K] in
/-- **For $p_k \ge 0$, $q_k \in [0, 1]$ and $c_k \ge 0$, the indices of a greedy plan do not
increase.** Let there be finitely many boxes $k$ with real numbers $p_k \ge 0$,
$q_k \in [0, 1]$ and $c_k \ge 0$. For a list $\sigma$ of boxes let $m_t(k)$ be the number of
searches of box $k$ among $\sigma_0, \dots, \sigma_{t-1}$ and
$v_t(k) = p_k (1 - q_k)^{m_t(k)} q_k$. If $v_t(k)\, c_{\sigma_t} \le v_t(\sigma_t)\, c_k$ for
every position $t$ and every box $k$ (the comparison of the indices $v_t(k) / c_k$ without
quotients, which also covers zero costs), then
$v_t(\sigma_t)\, c_{\sigma_s} \le v_s(\sigma_s)\, c_{\sigma_t}$ for all positions $s < t$.

Source: in substance part of the index rule of D. Blackwell, as reported by J. Matula, *A
periodic optimal search*, American Mathematical Monthly 71 (1964), and of W. L. Black, *Discrete
sequential search*, Information and Control 8 (1965). -/
theorem isIndexOrder_of_isGreedy {p q c : K → ℝ} {σ : List K} (hp : ∀ k, 0 ≤ p k)
    (hq : ∀ k, 0 ≤ q k ∧ q k ≤ 1) (hc : ∀ k, 0 ≤ c k) (h : IsGreedy p q c σ) :
    IsIndexOrder p q c σ := by
  intro s t hst
  have hmono : findProb p q σ t ≤ p σ[t] * (1 - q σ[t]) ^ (σ.take s).count σ[t] * q σ[t] := by
    have hk := hq σ[t]
    have hle := count_take_mono σ (le_of_lt hst : (s : ℕ) ≤ t) σ[t]
    have h1 : (1 - q σ[t]) ^ (σ.take t).count σ[t] ≤ (1 - q σ[t]) ^ (σ.take s).count σ[t] :=
      pow_le_pow_of_le_one (by linarith) (by linarith) hle
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (hp σ[t])) hk.1
  calc findProb p q σ t * c σ[s]
      ≤ p σ[t] * (1 - q σ[t]) ^ (σ.take s).count σ[t] * q σ[t] * c σ[s] :=
        mul_le_mul_of_nonneg_right hmono (hc _)
    _ ≤ findProb p q σ s * c σ[t] := h s σ[t]

/-! ### Greedy plans exist -/

omit [Fintype K] in
-- A greedy plan followed by a box of largest index is greedy.
private theorem isGreedy_append {p q c : K → ℝ} {σ : List K} (h : IsGreedy p q c σ) (b : K)
    (hb : ∀ k, p k * (1 - q k) ^ σ.count k * q k * c b ≤
      p b * (1 - q b) ^ σ.count b * q b * c k) :
    IsGreedy p q c (σ ++ [b]) := by
  intro t k
  have ht := t.isLt
  simp only [List.length_append, List.length_singleton] at ht
  by_cases hlt : (t : ℕ) < σ.length
  · have e1 : (σ ++ [b])[(t : ℕ)] = σ[(t : ℕ)] := List.getElem_append_left hlt
    have e2 : (σ ++ [b]).take t = σ.take t := List.take_append_of_le_length hlt.le
    have := h ⟨t, hlt⟩ k
    simp only [findProb, Fin.getElem_fin] at this ⊢
    rw [e1, e2]
    exact this
  · have heq : (t : ℕ) = σ.length := by omega
    have e1 : (σ ++ [b])[(t : ℕ)] = b := by simp [heq]
    have e2 : (σ ++ [b]).take t = σ := by rw [heq, List.take_left]
    simp only [findProb, Fin.getElem_fin]
    rw [e1, e2]
    exact hb k

omit [Fintype K] in
/-- **For positive costs and at least one box, there is a greedy plan of every length.** Let
there be finitely many boxes $k$, at least one, with real numbers $p_k$, $q_k$ and $c_k > 0$,
and let $n \in \mathbb{N}$. There is a list $\sigma$ of $n$ boxes such that
$v_t(k)\, c_{\sigma_t} \le v_t(\sigma_t)\, c_k$ for every position $t$ of $\sigma$ and every box
$k$, where $v_t(k) = p_k (1 - q_k)^{m_t(k)} q_k$ and $m_t(k)$ is the number of searches of box $k$
among $\sigma_0, \dots, \sigma_{t-1}$.

Source: the greedy plans of D. Blackwell, as reported by J. Matula, *A periodic optimal search*,
American Mathematical Monthly 71 (1964), and of W. L. Black, *Discrete sequential search*,
Information and Control 8 (1965). Derived here: their existence for finite plans, with its
proof. -/
theorem exists_isGreedy [Finite K] [Nonempty K] (p q : K → ℝ) {c : K → ℝ} (hc : ∀ k, 0 < c k)
    (n : ℕ) :
    ∃ σ : List K, σ.length = n ∧ IsGreedy p q c σ := by
  have := Fintype.ofFinite K
  induction n with
  | zero => exact ⟨[], rfl, fun t => t.elim0⟩
  | succ n ih =>
    obtain ⟨σ, hlen, hσ⟩ := ih
    obtain ⟨b, -, hb⟩ := Finset.exists_max_image univ
      (fun k => p k * (1 - q k) ^ σ.count k * q k / c k) univ_nonempty
    refine ⟨σ ++ [b], by simp [hlen], isGreedy_append hσ b fun k => ?_⟩
    have := hb k (mem_univ k)
    rwa [div_le_div_iff₀ (hc k) (hc b)] at this

/-! ### Unit costs and a budget of searches -/

-- The weight found within a plan as a sum of the weights of its searches.
private theorem foundProb_eq_sum (p q : K → ℝ) (σ : List K) :
    foundProb p q σ = ∑ k, ∑ m ∈ range (σ.count k), p k * (1 - q k) ^ m * q k := by
  refine Finset.sum_congr rfl fun k _ => ?_
  have h := geom_sum_mul_neg (1 - q k) (σ.count k)
  rw [sub_sub_cancel] at h
  rw [← h, sum_mul, mul_sum]
  exact Finset.sum_congr rfl fun m _ => by ring

-- The counts of the boxes add up to the length of the plan.
private theorem sum_count_eq_length (σ : List K) : ∑ k, (σ.count k : ℝ) = σ.length := by
  rw [← Finset.sum_subset (Finset.subset_univ σ.toFinset) fun k _ hk => by
    rw [List.mem_toFinset] at hk
    simp [List.count_eq_zero_of_not_mem hk]]
  exact_mod_cast List.sum_toFinset_count_eq_length σ

-- A threshold comparison of partial sums.
private theorem sum_range_le_of_threshold (f : ℕ → ℝ) (G N : ℕ) (θ : ℝ)
    (hge : ∀ m < G, θ ≤ f m) (hle : ∀ m, G ≤ m → f m ≤ θ) :
    ∑ m ∈ range N, f m ≤ ∑ m ∈ range G, f m + θ * ((N : ℝ) - G) := by
  rcases le_total N G with hNG | hGN
  · rw [← Finset.sum_range_add_sum_Ico _ hNG]
    have : θ * ((G : ℝ) - N) ≤ ∑ m ∈ Ico N G, f m := by
      have := Finset.card_nsmul_le_sum (Ico N G) f θ fun m hm => hge m (Finset.mem_Ico.1 hm).2
      rw [Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hNG] at this
      linarith
    linarith
  · rw [← Finset.sum_range_add_sum_Ico _ hGN]
    have : ∑ m ∈ Ico G N, f m ≤ θ * ((N : ℝ) - G) := by
      have := Finset.sum_le_card_nsmul (Ico G N) f θ fun m hm => hle m (Finset.mem_Ico.1 hm).1
      rw [Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hGN] at this
      linarith
    linarith

/-- **With unit costs, $p_k \ge 0$ and $q_k \in [0, 1]$, a greedy plan of $n$ searches finds the
object with the largest probability (the largest weight when the $p_k$ do not sum to one) among
all plans of $n$ searches.** Let there be finitely many boxes $k$ with real numbers $p_k \ge 0$
and $q_k \in [0, 1]$. For a list $\sigma$ of boxes let
$m_t(k)$ be the number of searches of box $k$ among $\sigma_0, \dots, \sigma_{t-1}$, $n_k(\sigma)$
the number of searches of box $k$ in $\sigma$, $v_t(k) = p_k (1 - q_k)^{m_t(k)} q_k$ and
$$F(\sigma) = \sum_k p_k \bigl(1 - (1 - q_k)^{n_k(\sigma)}\bigr),$$
the probability of finding the object within $\sigma$ when the $p_k$ sum to one (a weight
otherwise). If $v_t(k) \le v_t(\sigma_t)$ for every position $t$ of $\sigma$ and every box $k$,
then $F(\tau) \le F(\sigma)$ for every list $\tau$ of boxes with as many entries as $\sigma$.

Source: in substance the greedy search of D. Blackwell, as reported by J. Matula, *A periodic
optimal search*, American Mathematical Monthly 71 (1964), of W. L. Black, *Discrete sequential
search*, Information and Control 8 (1965), and of L. D. Stone, *Theory of Optimal Search*,
Academic Press, 1975. Derived here: the proof. -/
theorem foundProb_le_of_isGreedy {p q : K → ℝ} {σ τ : List K} (hp : ∀ k, 0 ≤ p k)
    (hq : ∀ k, 0 ≤ q k ∧ q k ≤ 1) (hσ : IsGreedy p q (fun _ => 1) σ)
    (hτ : τ.length = σ.length) :
    foundProb p q τ ≤ foundProb p q σ := by
  rcases Nat.eq_zero_or_pos σ.length with h0 | hpos
  · rw [List.length_eq_zero_iff.1 h0, List.length_eq_zero_iff.1 (hτ.trans h0)]
  have horder := isIndexOrder_of_isGreedy hp hq (fun _ => zero_le_one) hσ
  set ℓ : Fin σ.length := ⟨σ.length - 1, by omega⟩ with hℓ
  set θ := findProb p q σ ℓ with hθ
  have hw : ∀ k m, p k * (1 - q k) ^ (m + 1) * q k = p k * (1 - q k) ^ m * q k * (1 - q k) :=
    fun k m => by ring
  have hθ0 : 0 ≤ θ := by
    have := hq σ[ℓ]
    exact mul_nonneg (mul_nonneg (hp _) (pow_nonneg (by linarith) _)) this.1
  have hge : ∀ k, ∀ m < σ.count k, θ ≤ p k * (1 - q k) ^ m * q k := by
    intro k m hm
    obtain ⟨s, hs, hsm⟩ := exists_position σ hm
    have hfs : findProb p q σ s = p k * (1 - q k) ^ m * q k := by
      simp only [findProb, hs, hsm]
    rw [← hfs]
    rcases eq_or_lt_of_le (show s ≤ ℓ from Fin.mk_le_mk.2 (by omega)) with hsl | hsl
    · rw [hsl]
    · have := horder s ℓ hsl
      simpa using this
  have hlast : (σ.take (ℓ + 1)) = σ := by
    rw [show (ℓ : ℕ) + 1 = σ.length by simp [hℓ]; omega, List.take_length]
  have hle : ∀ k m, σ.count k ≤ m → p k * (1 - q k) ^ m * q k ≤ θ := by
    intro k m hm
    have hk := hq k
    have h1 : p k * (1 - q k) ^ m * q k ≤ p k * (1 - q k) ^ σ.count k * q k :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one (by linarith) (by linarith) hm) (hp k)) hk.1
    refine h1.trans ?_
    have hc := count_take_succ σ ℓ k
    rw [hlast] at hc
    by_cases hb : σ[ℓ] = k
    · simp only [hb, ↓reduceIte] at hc
      rw [hc, hw]
      have : p k * (1 - q k) ^ (σ.take ℓ).count k * q k = θ := by
        simp only [hθ, findProb, hb]
      rw [this]
      nlinarith
    · simp only [hb, ↓reduceIte, add_zero] at hc
      rw [hc]
      simpa using hσ ℓ k
  rw [foundProb_eq_sum, foundProb_eq_sum]
  have key : ∀ k, ∑ m ∈ range (τ.count k), p k * (1 - q k) ^ m * q k ≤
      ∑ m ∈ range (σ.count k), p k * (1 - q k) ^ m * q k +
        θ * ((τ.count k : ℝ) - σ.count k) :=
    fun k => sum_range_le_of_threshold _ _ _ θ (hge k) (hle k)
  calc ∑ k, ∑ m ∈ range (τ.count k), p k * (1 - q k) ^ m * q k
      ≤ ∑ k, (∑ m ∈ range (σ.count k), p k * (1 - q k) ^ m * q k +
        θ * ((τ.count k : ℝ) - σ.count k)) := Finset.sum_le_sum fun k _ => key k
    _ = ∑ k, ∑ m ∈ range (σ.count k), p k * (1 - q k) ^ m * q k := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
        sum_count_eq_length, sum_count_eq_length, hτ, sub_self, mul_zero, add_zero]

end Cslib.Algorithms.Lean.HiddenObjectSearch
