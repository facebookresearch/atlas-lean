/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Option
public import Mathlib.Order.Bounds.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Thompson sampling never plays the arm that shows the best one

Thompson sampling plays each arm with its posterior probability of being the best one. Here one
arm is never the best: it pays nothing, but it shows which of the other arms is the good one.
What does Thompson sampling lose by never playing it, and what is the least possible loss?

**Setting.** There are $K$ candidates $0, \dots, K - 1$ and one more arm $\star$. The good
candidate $J$ is drawn uniformly from the candidates; the learner knows this law but not $J$.
Candidate $i$ pays $1$ if $i = J$ and $0$ otherwise, and the learner sees this reward; the arm
$\star$ pays $0$ and shows $J$. A policy gives, after each record of the arms played and of what
they showed, nonnegative weights of sum $1$ to the arms, and plays an arm with its weight. The
Bayes regret over $T$ rounds is the mean number of rounds with reward $0$ (the candidate $J$ pays
$1$ in every round). Write $S(K, T) = \sum_{s < \min(T, K)} (K - 1 - s)/K$.

* `Arm`, `Signal`, `signal`, `reward`, `Record`: the problem.
* `IsPolicy`, `expectSum`, `miss`, `bayesRegret`: policies and their Bayes regret.
* `consistent`, `reach`: the candidates that agree with a record, and the probability of a record.
* `thompson`: Thompson sampling, written as the rule that is uniform on the candidates that agree
  with the record.
* `askFirst`: the policy that plays $\star$ in round $0$ and then the candidate that it showed.
* `thompson_eq_posterior`: Thompson sampling, defined as uniform on the candidates that the record
  does not exclude, is a policy, and after every record of positive probability, for any weights
  that produced it, it plays every arm with the posterior probability that this arm is the best,
  the arm of mean reward $1$: candidate $j$ with the posterior probability that $J = j$, and the
  arm $\star$, never the best, with weight $0$.
* `thompson_regret`: for every $J$, the mean number of rounds in which Thompson sampling plays
  $\star$ is $0$; its Bayes regret is $S(K, T)$, and $(K - 1)/2$ when $1 \le K \le T + 1$.
* `askFirst_regret`: asking first is a policy with regret $\min(T, 1)$ for every $J$.
* `isLeast_bayesRegret`: every policy has Bayes regret at least $\min(1, S(K, T))$, the smaller
  Bayes regret of Thompson sampling and asking first is this value, so the least Bayes regret over
  all policies is $\min(1, S(K, T))$; for $K \ge 4$ and $T \ge K - 1$ it is $1$, against
  $(K - 1)/2$ for Thompson sampling.

**Reading.** The record of a learner contains the index shown by the arm $\star$ in the rounds in
which it plays $\star$. For $K \ge 1$ Thompson sampling never plays $\star$, so its record contains
only rewards of candidates, and it plays a candidate chosen uniformly among those that the record
does not exclude. With $K \ge 1$ candidates and $T \ge K - 1$ rounds its Bayes regret is $(K -
1)/2$, while asking first has, for $T \ge 1$, one round with reward $0$, the round on $\star$. For
$K \ge 4$ candidates and $T \ge K - 1$ rounds, the Bayes regret of Thompson sampling is $(K - 1)/2$
times the least Bayes regret $1$. For $K = 0$ every Bayes regret is $0$, by the convention $x/0 =
0$.

## References

* W. R. Thompson, *On the Likelihood that One Unknown Probability Exceeds Another in View of the
  Evidence of Two Samples*, Biometrika 25 (1933).
* D. Russo and B. Van Roy, *Learning to Optimize via Information-Directed Sampling*, Operations
  Research 66 (2018).
-/

@[expose] public section

open Finset

namespace Cslib.MachineLearning.Bandit.ThompsonNeverAsks

/-- **Arms.** For $K$ candidates, the arms are the candidates $0, \dots, K - 1$ and one more arm
$\star$.

Source: introduced here as notation. -/
abbrev Arm (K : ℕ) := Option (Fin K)

/-- **Signals.** What an arm shows in one round: an index $j \in \{0, \dots, K - 1\}$ or a bit.

Source: introduced here as notation. -/
abbrev Signal (K : ℕ) := Fin K ⊕ Bool

/-- **What each arm shows.** When the good candidate is $J \in \{0, \dots, K - 1\}$, the arm
$\star$ shows the index $J$, and candidate $i$ shows the bit $1$ if $i = J$ and $0$ otherwise.

Source: in substance, an arm that is known not to be the best and reveals the best one is in an
example of D. Russo and B. Van Roy, *Learning to Optimize via Information-Directed Sampling*,
Operations Research 66 (2018); here the arm $\star$ shows the index of the best arm. -/
def signal {K : ℕ} : Arm K → Fin K → Signal K
  | none, J => .inl J
  | some i, J => .inr (decide (i = J))

/-- **Rewards.** When the good candidate is $J \in \{0, \dots, K - 1\}$, candidate $i$ pays $1$ if
$i = J$ and $0$ otherwise, and the arm $\star$ pays $0$.

Source: in substance, an arm that is known not to be the best and reveals the best one is in an
example of D. Russo and B. Van Roy, *Learning to Optimize via Information-Directed Sampling*,
Operations Research 66 (2018); here the arm $\star$ pays $0$. -/
noncomputable def reward {K : ℕ} : Arm K → Fin K → ℝ
  | none, _ => 0
  | some i, J => if i = J then 1 else 0

/-- **Records.** A record of $t$ rounds lists, for each round $s < t$, the arm played and what it
showed.

Source: introduced here as notation. -/
abbrev Record (K t : ℕ) := Fin t → Arm K × Signal K

/-- **Policies.** Weights $\pi_t(h, a)$ of the arms $a$ after each record $h$ of $t$ rounds, for
every $t$, form a policy when they are nonnegative and $\sum_a \pi_t(h, a) = 1$ for every $t$ and
$h$; they stand for the policy that plays arm $a$ in round $t$ with probability $\pi_t(h, a)$.

Source: introduced here as notation. -/
def IsPolicy {K : ℕ} (π : (t : ℕ) → Record K t → Arm K → ℝ) : Prop :=
  (∀ t h a, 0 ≤ π t h a) ∧ ∀ t h, ∑ a, π t h a = 1

/-- **Mean total cost.** Let $\pi_t(h, a)$ be real weights of the arms $a$ after the records $h$
of $t$ rounds, $c(a, J)$ a real cost of arm $a$ when the good candidate is $J$, and
$\sigma(a, J)$ what arm $a$ shows then: the index $J$ for the arm $\star$, and for a candidate
$a$ the bit $1$ if $a = J$ and $0$ otherwise. For a record $h$ of $t$ rounds, $E(J, 0, h) = 0$ and
$$E(J, n + 1, h) = \sum_a \pi_t(h, a) \bigl(c(a, J) + E(J, n, h')\bigr),$$
where $h'$ is $h$ followed by the round $(a, \sigma(a, J))$. For a policy, $E(J, n, h)$ stands
for the mean total cost of the next $n$ rounds when the good candidate is $J$ and the record so
far is $h$.

Source: introduced here as notation. -/
noncomputable def expectSum {K : ℕ} (π : (t : ℕ) → Record K t → Arm K → ℝ)
    (c : Arm K → Fin K → ℝ) (J : Fin K) : (n t : ℕ) → Record K t → ℝ
  | 0, _, _ => 0
  | n + 1, t, h => ∑ a, π t h a *
      (c a J + expectSum π c J n (t + 1) (Fin.snoc (α := fun _ => Arm K × Signal K) h
        (a, signal a J)))

/-- **Miss.** The cost $1 - r(a, J)$ of arm $a$ when the good candidate is $J$, where $r(a, J)$
is $1$ if $a$ is the candidate $J$ and $0$ otherwise (also for the arm $\star$): it is $1$ in a
round with reward $0$ and $0$ in a round with reward $1$.

Source: introduced here as notation. -/
noncomputable def miss {K : ℕ} (a : Arm K) (J : Fin K) : ℝ := 1 - reward a J

/-- **Bayes regret.** For real weights $\pi$ of the arms after each record and $T$ rounds, the
Bayes regret is $\frac{1}{K} \sum_J E(J, T)$, the sum over the $K$ candidates $J$, where
$E(J, T)$ is computed with $\pi$ from no round, $E(J, 0) = 0$, and adds in each round the miss
$1 - r(a, J)$ of the arm $a$ played, $r(a, J)$ being $1$ if $a$ is the candidate $J$ and $0$
otherwise. For a policy, $E(J, T)$ stands for the mean number of rounds with reward $0$ among the
first $T$, and the Bayes regret for its mean for $J$ uniform on the candidates; it is $0$ for
$K = 0$, by the convention $x/0 = 0$.

Source: the Bayes regret is the measure of performance of D. Russo and B. Van Roy, *Learning to
Optimize via Information-Directed Sampling*, Operations Research 66 (2018); written here as the
mean number of rounds with reward $0$. -/
noncomputable def bayesRegret {K : ℕ} (π : (t : ℕ) → Record K t → Arm K → ℝ) (T : ℕ) : ℝ :=
  (∑ J, expectSum π miss J T 0 Fin.elim0) / K

/-- **Candidates that agree with a record.** For a record $h$ of $t$ rounds, $C(h)$ is the set of
candidates $j$ such that, in every round of $h$, the arm played shows, when the good candidate is
$j$, what $h$ records: the index $j$ for the arm $\star$, and for a candidate $a$ the bit $1$ if
$a = j$ and $0$ otherwise.

Source: introduced here as notation. -/
def consistent {K t : ℕ} (h : Record K t) : Finset (Fin K) :=
  {j | ∀ s, signal (h s).1 j = (h s).2}

/-- **Probability of a record.** For real weights $\pi_s(h, a)$ of the arms $a$ after the records
$h$ of $s$ rounds, a candidate $J$ and a record $h$ of $t$ rounds, $\rho(J, h)$ is the product
over the rounds $s < t$ of the weight $\pi_s$ of the arm played in round $s$ after the first $s$
rounds of $h$, times $1$ if this arm shows, when the good candidate is $J$, what $h$ records in
round $s$, and $0$ otherwise. For a policy, $\rho(J, h)$ stands for the probability of the record
$h$ when the good candidate is $J$.

Source: introduced here as notation. -/
noncomputable def reach {K : ℕ} (π : (t : ℕ) → Record K t → Arm K → ℝ) (J : Fin K) :
    (t : ℕ) → Record K t → ℝ
  | 0, _ => 1
  | t + 1, h => reach π J t (Fin.init h) * π t (Fin.init h) (h (Fin.last t)).1 *
      if signal (h (Fin.last t)).1 J = (h (Fin.last t)).2 then 1 else 0

/-- **Thompson sampling.** Let $C(h)$ be the set of candidates $j$ that agree with a record $h$:
in every round of $h$, the arm played shows, when the good candidate is $j$, what $h$ records.
After a record $h$ with $C(h)$ not empty, Thompson sampling gives the weight $1/|C(h)|$ to each
candidate of $C(h)$ and the weight $0$ to the other candidates and to the arm $\star$; after a
record with $C(h)$ empty, it plays the arm $\star$.

Source: Thompson sampling of W. R. Thompson, *On the Likelihood that One Unknown Probability
Exceeds Another in View of the Evidence of Two Samples*, Biometrika 25 (1933), for this problem
with the good candidate uniform; written here as this rule. -/
noncomputable def thompson {K : ℕ} (t : ℕ) (h : Record K t) (a : Arm K) : ℝ :=
  if (consistent h).Nonempty then
    (match a with
     | none => 0
     | some j => if j ∈ consistent h then 1 / (consistent h).card else 0)
  else if a = none then 1 else 0

/-- **Asking first.** The policy that plays the arm $\star$ in round $0$ and, in every later
round, the candidate that the arm $\star$ showed in round $0$; if round $0$ of the record shows a
bit instead, it plays the arm $\star$.

Source: in substance, playing first the arm that reveals the best one and then the best one is what
information-directed sampling does in the example of D. Russo and B. Van Roy, *Learning to Optimize
via Information-Directed Sampling*, Operations Research 66 (2018); written here as a policy. -/
noncomputable def askFirst {K : ℕ} : (t : ℕ) → Record K t → Arm K → ℝ
  | 0, _, a => if a = none then 1 else 0
  | _ + 1, h, a =>
    match (h 0).2 with
    | .inl j => if a = some j then 1 else 0
    | .inr _ => if a = none then 1 else 0

/-! ### Helpers -/

variable {K : ℕ}

-- The candidates consistent with a record extended by one round.
private theorem consistent_snoc {t : ℕ} (h : Record K t) (x : Arm K × Signal K) :
    consistent (Fin.snoc (α := fun _ => Arm K × Signal K) h x) =
      (consistent h).filter (fun j => signal x.1 j = x.2) := by
  ext j
  simp only [consistent, mem_filter, mem_univ, true_and, Fin.forall_fin_succ',
    Fin.snoc_castSucc, Fin.snoc_last]

-- Every candidate is consistent with the empty record.
private theorem consistent_elim0 : consistent (Fin.elim0 : Record K 0) = univ := by
  ext j
  simp [consistent]

-- The index is consistent with its own signal.
private theorem mem_consistent_snoc {t : ℕ} {h : Record K t} {J : Fin K}
    (hJ : J ∈ consistent h) (a : Arm K) :
    J ∈ consistent (Fin.snoc (α := fun _ => Arm K × Signal K) h (a, signal a J)) := by
  rw [consistent_snoc, mem_filter]
  exact ⟨hJ, rfl⟩

-- After candidate `j` pays `1`, only `j` is left.
private theorem consistent_snoc_true {t : ℕ} (h : Record K t) {j : Fin K}
    (hj : j ∈ consistent h) :
    consistent (Fin.snoc (α := fun _ => Arm K × Signal K) h (some j, .inr true)) = {j} := by
  rw [consistent_snoc]
  ext i
  simp only [mem_filter, mem_singleton, signal, Sum.inr.injEq, decide_eq_true_eq]
  constructor
  · rintro ⟨-, rfl⟩
    rfl
  · rintro rfl
    exact ⟨hj, rfl⟩

-- After candidate `j` pays `0`, the consistent candidates lose `j`.
private theorem consistent_snoc_false {t : ℕ} (h : Record K t) (j : Fin K) :
    consistent (Fin.snoc (α := fun _ => Arm K × Signal K) h (some j, .inr false)) =
      (consistent h).erase j := by
  rw [consistent_snoc]
  ext i
  simp only [mem_filter, mem_erase, signal, Sum.inr.injEq, decide_eq_false_iff_not]
  constructor
  · rintro ⟨hi, hne⟩
    exact ⟨fun e => hne e.symm, hi⟩
  · rintro ⟨hne, hi⟩
    exact ⟨hi, fun e => hne e.symm⟩

-- The cost of the search with `m` candidates and `n` rounds.
private noncomputable def searchCost (m n : ℕ) : ℝ :=
  ∑ s ∈ range (min n m), ((m : ℝ) - 1 - s)

-- No round: no cost.
private theorem searchCost_zero_right (m : ℕ) : searchCost m 0 = 0 := by
  simp [searchCost]

-- No candidate: no cost.
private theorem searchCost_zero_left (n : ℕ) : searchCost 0 n = 0 := by
  simp [searchCost]

-- One candidate: no cost.
private theorem searchCost_one (n : ℕ) : searchCost 1 n = 0 := by
  rcases n with _ | n
  · simp [searchCost]
  · simp [searchCost]

-- One round more and one candidate more cost `k` more.
private theorem searchCost_succ (k n : ℕ) :
    searchCost (k + 1) (n + 1) = k + searchCost k n := by
  simp only [searchCost, Nat.add_min_add_right, sum_range_succ', Nat.cast_add, Nat.cast_one,
    Nat.cast_zero]
  rw [add_comm]
  congr 1
  · ring
  · refine sum_congr rfl fun s _ => ?_
    ring

-- Sums of `c - s` over the first `n` integers.
private theorem sum_range_const_minus (n : ℕ) (c : ℝ) :
    ∑ s ∈ range n, (c - s) = n * c - n * (n - 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    push_cast
    ring

-- The search cost with enough rounds.
private theorem searchCost_of_le {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n + 1) :
    searchCost m n = m * (m - 1) / 2 := by
  unfold searchCost
  rcases Nat.lt_or_ge n m with hlt | hge
  · have hn : n = m - 1 := by omega
    rw [Nat.min_eq_left hlt.le, sum_range_const_minus, hn]
    rw [Nat.cast_sub hm]
    push_cast
    ring
  · rw [Nat.min_eq_right hge, sum_range_const_minus]
    ring

-- The sum over arms against Thompson's weights.
private theorem sum_thompson_mul {t : ℕ} (h : Record K t) (hne : (consistent h).Nonempty)
    (F : Arm K → ℝ) :
    ∑ a, thompson t h a * F a = ∑ j ∈ consistent h, F (some j) / (consistent h).card := by
  rw [Fintype.sum_option]
  simp only [thompson, hne, ↓reduceIte, zero_mul, zero_add]
  rw [← sum_filter_add_sum_filter_not univ (· ∈ consistent h)]
  rw [sum_eq_zero (s := filter (fun x => x ∉ consistent h) univ)
    (fun j hj => by simp [(mem_filter.1 hj).2])]
  rw [add_zero, filter_mem_eq_inter, univ_inter]
  refine sum_congr rfl fun j hj => ?_
  simp only [hj, ↓reduceIte]
  ring

-- One step of the mean total cost.
private theorem expectSum_succ (π : (t : ℕ) → Record K t → Arm K → ℝ) (c : Arm K → Fin K → ℝ)
    (J : Fin K) (n t : ℕ) (h : Record K t) :
    expectSum π c J (n + 1) t h = ∑ a, π t h a * (c a J + expectSum π c J n (t + 1)
      (Fin.snoc (α := fun _ => Arm K × Signal K) h (a, signal a J))) := rfl

-- The miss of a candidate.
private theorem miss_some (j J : Fin K) : miss (some j) J = if j = J then 0 else 1 := by
  simp only [miss, reward]
  split_ifs <;> ring

-- The miss of the arm that shows the index.
private theorem miss_none (J : Fin K) : miss none J = 1 := by
  simp [miss, reward]

-- Misses are nonnegative.
private theorem miss_nonneg (a : Arm K) (J : Fin K) : 0 ≤ miss a J := by
  rcases a with _ | j
  · rw [miss_none]; norm_num
  · rw [miss_some]; split_ifs <;> norm_num

-- Mean total costs of a policy are nonnegative for nonnegative costs.
private theorem expectSum_nonneg {π : (t : ℕ) → Record K t → Arm K → ℝ} (hπ : IsPolicy π)
    {c : Arm K → Fin K → ℝ} (hc : ∀ a J, 0 ≤ c a J) (J : Fin K) (n : ℕ) :
    ∀ t (h : Record K t), 0 ≤ expectSum π c J n t h := by
  induction n with
  | zero => intro t h; exact le_rfl
  | succ n ih =>
    intro t h
    rw [expectSum_succ]
    exact sum_nonneg fun a _ => mul_nonneg (hπ.1 t h a) (add_nonneg (hc a J) (ih _ _))

-- Sum over the consistent candidates of the misses of candidate `j`.
private theorem sum_miss_some {s : Finset (Fin K)} {j : Fin K} (hj : j ∈ s) :
    ∑ J ∈ s, miss (some j) J = (s.card : ℝ) - 1 := by
  simp only [miss_some]
  rw [← add_sum_erase s _ hj]
  simp only [↓reduceIte, zero_add]
  rw [sum_congr rfl (g := fun _ => (1 : ℝ)) (fun J hJ => by
    simp [Ne.symm (mem_erase.1 hJ).1])]
  rw [sum_const, card_erase_of_mem hj, nsmul_eq_mul, mul_one]
  have : 1 ≤ s.card := card_pos.2 ⟨j, hj⟩
  rw [Nat.cast_sub this]
  simp

-- Splitting the sum over the consistent candidates after candidate `j` is played.
private theorem sum_after_some (π : (t : ℕ) → Record K t → Arm K → ℝ) (c : Arm K → Fin K → ℝ)
    (n t : ℕ) (h : Record K t) {j : Fin K} (hj : j ∈ consistent h) :
    ∑ J ∈ consistent h, expectSum π c J n (t + 1)
        (Fin.snoc (α := fun _ => Arm K × Signal K) h (some j, signal (some j) J)) =
      expectSum π c j n (t + 1)
          (Fin.snoc (α := fun _ => Arm K × Signal K) h (some j, .inr true)) +
        ∑ J ∈ (consistent h).erase j, expectSum π c J n (t + 1)
          (Fin.snoc (α := fun _ => Arm K × Signal K) h (some j, .inr false)) := by
  rw [← add_sum_erase _ _ hj]
  congr 1
  · simp [signal]
  · refine sum_congr rfl fun J hJ => ?_
    have : j ≠ J := Ne.symm (mem_erase.1 hJ).1
    simp [signal, this]

/-! ### Thompson sampling -/

-- The regret of Thompson sampling, summed over the candidates that agree with the record.
private theorem sum_expectSum_thompson (n : ℕ) : ∀ t (h : Record K t),
    (consistent h).Nonempty →
    ∑ J ∈ consistent h, expectSum thompson miss J n t h = searchCost (consistent h).card n := by
  induction n with
  | zero =>
    intro t h _
    simp [expectSum, searchCost_zero_right]
  | succ n ih =>
    intro t h hne
    simp only [expectSum_succ]
    rw [sum_congr rfl fun J _ => sum_thompson_mul h hne _, sum_comm]
    obtain ⟨k, hk⟩ : ∃ k, (consistent h).card = k + 1 :=
      Nat.exists_eq_succ_of_ne_zero (card_pos.2 hne).ne'
    have hj : ∀ j ∈ consistent h, ∑ J ∈ consistent h,
        (miss (some j) J + expectSum thompson miss J n (t + 1)
          (Fin.snoc (α := fun _ => Arm K × Signal K) h (some j, signal (some j) J))) /
          ((consistent h).card : ℝ) = (k + searchCost k n) / (k + 1) := by
      intro j hj
      rw [← sum_div, sum_add_distrib, sum_miss_some hj, sum_after_some _ _ _ _ _ hj]
      have h1 := ih (t + 1) _ (by rw [consistent_snoc_true h hj]; exact singleton_nonempty j)
      rw [consistent_snoc_true h hj, sum_singleton, card_singleton, searchCost_one] at h1
      rw [h1, zero_add, hk]
      have hcard : ((consistent h).erase j).card = k := by
        rw [card_erase_of_mem hj, hk]; rfl
      rcases ((consistent h).erase j).eq_empty_or_nonempty with he | he'
      · have hk0 : k = 0 := by rw [← hcard, he, card_empty]
        rw [he, sum_empty, hk0, searchCost_zero_left]
        push_cast
        ring
      · have h2 := ih (t + 1) _ (by rw [consistent_snoc_false]; exact he')
        rw [consistent_snoc_false, hcard] at h2
        rw [h2]
        push_cast
        ring
    rw [sum_congr rfl hj, sum_const, hk, nsmul_eq_mul, searchCost_succ]
    have : (k : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    field_simp

-- Thompson sampling never plays the arm that shows the index.
private theorem expectSum_thompson_asks (n : ℕ) : ∀ t (h : Record K t) (J : Fin K),
    J ∈ consistent h →
    expectSum thompson (fun a _ => if a = none then 1 else 0) J n t h = 0 := by
  induction n with
  | zero => intro t h J _; rfl
  | succ n ih =>
    intro t h J hJ
    rw [expectSum_succ, sum_thompson_mul h ⟨J, hJ⟩]
    refine sum_eq_zero fun j _ => ?_
    rw [ih _ _ J (mem_consistent_snoc hJ _)]
    simp

/-! ### Asking first -/

-- Asking first after round `0` showed the index.
private theorem askFirst_succ_of {t : ℕ} (h : Record K (t + 1)) {J : Fin K}
    (h0 : (h 0).2 = .inl J) (a : Arm K) : askFirst (t + 1) h a = if a = some J then 1 else 0 := by
  simp only [askFirst, h0]

-- Asking first misses no round once the index is shown.
private theorem expectSum_askFirst_shown (J : Fin K) (n : ℕ) : ∀ t (h : Record K (t + 1)),
    (h 0).2 = .inl J → expectSum askFirst miss J n (t + 1) h = 0 := by
  induction n with
  | zero => intro t h _; rfl
  | succ n ih =>
    intro t h h0
    rw [expectSum_succ]
    simp only [askFirst_succ_of h h0, ite_mul, one_mul, zero_mul]
    rw [Fintype.sum_ite_eq']
    rw [ih (t + 1) _ (by simpa [Fin.snoc] using h0), miss_some]
    simp

/-! ### The lower bound -/

-- The numerical step of the lower bound.
private theorem min_step (k n : ℕ) :
    min ((k : ℝ) + 1) (searchCost (k + 1) (n + 1)) ≤ k + min (k : ℝ) (searchCost k n) := by
  rw [searchCost_succ]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [searchCost_zero_left]
  · rcases le_total (searchCost k n) (k : ℝ) with hle | hle
    · rw [min_eq_right hle]
      exact min_le_right _ _
    · rw [min_eq_left hle]
      have : (1 : ℝ) ≤ k := by exact_mod_cast hk
      exact (min_le_left _ _).trans (by linarith)

-- The lower bound, summed over the candidates that agree with the record.
private theorem lower_bound {π : (t : ℕ) → Record K t → Arm K → ℝ} (hπ : IsPolicy π) (n : ℕ) :
    ∀ t (h : Record K t), min ((consistent h).card : ℝ) (searchCost (consistent h).card n) ≤
      ∑ J ∈ consistent h, expectSum π miss J n t h := by
  induction n with
  | zero =>
    intro t h
    simp only [searchCost_zero_right]
    exact (min_le_right _ _).trans (by simp [expectSum])
  | succ n ih =>
    intro t h
    have hE : ∀ J t' (h' : Record K t'), 0 ≤ expectSum π miss J n t' h' :=
      fun J => expectSum_nonneg hπ miss_nonneg J n
    simp only [expectSum_succ]
    rw [sum_comm]
    simp only [← mul_sum]
    set L := min ((consistent h).card : ℝ) (searchCost (consistent h).card (n + 1))
    have hA : ∀ a : Arm K, L ≤ ∑ J ∈ consistent h, (miss a J + expectSum π miss J n (t + 1)
        (Fin.snoc (α := fun _ => Arm K × Signal K) h (a, signal a J))) := by
      intro a
      have hm : L ≤ ((consistent h).card : ℝ) := min_le_left _ _
      rcases a with _ | j
      · refine hm.trans ?_
        rw [sum_add_distrib]
        simp only [miss_none, sum_const, nsmul_eq_mul, mul_one]
        exact le_add_of_nonneg_right (sum_nonneg fun J _ => hE _ _ _)
      · by_cases hj : j ∈ consistent h
        · rw [sum_add_distrib, sum_miss_some hj, sum_after_some _ _ _ _ _ hj]
          obtain ⟨k, hk⟩ : ∃ k, (consistent h).card = k + 1 :=
            Nat.exists_eq_succ_of_ne_zero (card_pos.2 ⟨j, hj⟩).ne'
          have hcard : ((consistent h).erase j).card = k := by
            rw [card_erase_of_mem hj, hk]; rfl
          have h2 := ih (t + 1) (Fin.snoc (α := fun _ => Arm K × Signal K) h (some j, .inr false))
          rw [consistent_snoc_false, hcard] at h2
          have h1 := hE j (t + 1) (Fin.snoc (α := fun _ => Arm K × Signal K) h
            (some j, .inr true))
          have hs := min_step k n
          simp only [L, hk] at hs ⊢
          push_cast at hs ⊢
          linarith
        · refine hm.trans ?_
          rw [sum_add_distrib]
          have : ∑ J ∈ consistent h, miss (some j) J = (consistent h).card := by
            rw [sum_congr rfl (g := fun _ => (1 : ℝ)) (fun J hJ => by
              have hjJ : j ≠ J := fun e => hj (by rw [e]; exact hJ)
              simp [miss_some, hjJ])]
            simp
          rw [this]
          exact le_add_of_nonneg_right (sum_nonneg fun J _ => hE _ _ _)
    calc L = ∑ a, π t h a * L := by rw [← sum_mul, hπ.2 t h, one_mul]
      _ ≤ _ := sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hA a) (hπ.1 t h a)

/-! ### Theorems -/

-- The product of the weights along a record.
private noncomputable def weight (π : (t : ℕ) → Record K t → Arm K → ℝ) :
    (t : ℕ) → Record K t → ℝ
  | 0, _ => 1
  | t + 1, h => weight π t (Fin.init h) * π t (Fin.init h) (h (Fin.last t)).1

-- The probability of a record is the product of the weights times the agreement.
private theorem reach_eq (π : (t : ℕ) → Record K t → Arm K → ℝ) (J : Fin K) (t : ℕ) :
    ∀ h : Record K t, reach π J t h = weight π t h * if J ∈ consistent h then 1 else 0 := by
  induction t with
  | zero => intro h; simp [reach, weight, consistent]
  | succ t ih =>
    intro h
    have hc : consistent h = (consistent (Fin.init h)).filter
        (fun j => signal (h (Fin.last t)).1 j = (h (Fin.last t)).2) := by
      conv_lhs => rw [← Fin.snoc_init_self h]
      exact consistent_snoc _ _
    rw [reach, weight, ih, hc]
    by_cases h1 : J ∈ consistent (Fin.init h) <;>
      by_cases h2 : signal (h (Fin.last t)).1 J = (h (Fin.last t)).2 <;>
      simp [h1, h2]

/-- **Thompson sampling is a policy, and after every record of positive probability it plays
each arm with the posterior probability that this arm is the best.** Here the best arm is the arm
of mean reward $1$, the good candidate $J$; the arm $\star$, which pays $0$, is never the best.
Thompson sampling, defined as uniform on the candidates that the record does not exclude, gives
nonnegative weights of sum $1$ to the arms after every record. Let $\pi_s(h, a)$ be any real
weights of the arms (a policy or not), $h$ a record of $t$ rounds, $C(h)$ the set of candidates
$j$ such that every arm of $h$ shows, when the good candidate is $j$, what $h$ records, and
$\rho(j, h)$ the product over the rounds of $h$ of the weights of the arms played, times $1$ if
$j \in C(h)$ and $0$ otherwise. If $\sum_i \rho(i, h) \ne 0$, then for every candidate $j$:

1. $\rho(j, h) / \sum_i \rho(i, h)$ is $1/|C(h)|$ if $j \in C(h)$ and $0$ otherwise;
2. Thompson sampling gives the weight $0$ to the arm $\star$;
3. Thompson sampling gives candidate $j$ the weight $\rho(j, h) / \sum_i \rho(i, h)$.

For a policy $\pi$ and the good candidate uniform on the candidates, $\rho(j, h)$ stands for
the probability of the record $h$ when the good candidate is $j$, and
$\rho(j, h) / \sum_i \rho(i, h)$ for the posterior probability that the good candidate is $j$
given $h$.

Source: derived here. -/
theorem thompson_eq_posterior :
    IsPolicy (thompson (K := K)) ∧
    ∀ (π : (t : ℕ) → Record K t → Arm K → ℝ) (t : ℕ) (h : Record K t),
      ∑ i, reach π i t h ≠ 0 →
      (∀ j, reach π j t h / ∑ i, reach π i t h =
        if j ∈ consistent h then 1 / ((consistent h).card : ℝ) else 0) ∧
      thompson t h none = 0 ∧
      ∀ j, thompson t h (some j) = reach π j t h / ∑ i, reach π i t h := by
  refine ⟨⟨fun t h a => ?_, fun t h => ?_⟩, fun π t h hsum => ?_⟩
  · rcases a with _ | j <;> simp only [thompson] <;> split_ifs <;> positivity
  · by_cases hne : (consistent h).Nonempty
    · have := sum_thompson_mul h hne (fun _ => 1)
      simp only [mul_one] at this
      rw [this, sum_const, nsmul_eq_mul]
      have : ((consistent h).card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.2 hne).ne'
      field_simp
    · simp [thompson, hne]
  · have hs : ∑ i, reach π i t h = weight π t h * (consistent h).card := by
      simp only [reach_eq, ← mul_sum, sum_boole, filter_mem_eq_inter, univ_inter]
    rw [hs] at hsum ⊢
    have hw : weight π t h ≠ 0 := left_ne_zero_of_mul hsum
    have hc : ((consistent h).card : ℝ) ≠ 0 := right_ne_zero_of_mul hsum
    have hc' : (consistent h).card ≠ 0 := by exact_mod_cast hc
    have hne : (consistent h).Nonempty := card_pos.1 (Nat.pos_of_ne_zero hc')
    have key : ∀ j, reach π j t h / (weight π t h * (consistent h).card) =
        if j ∈ consistent h then 1 / ((consistent h).card : ℝ) else 0 := by
      intro j
      rw [reach_eq]
      split_ifs
      · field_simp
      · simp
    refine ⟨key, by simp [thompson, hne], fun j => ?_⟩
    rw [key]
    simp [thompson, hne]

/-- **With $K \ge 1$ candidates, Thompson sampling never plays the arm $\star$; for every $K$ its
Bayes regret is $\sum_{s < \min(T, K)} (K - 1 - s)/K$, which is $(K - 1)/2$ when $1 \le K \le T +
1$.** Thompson sampling plays a candidate chosen uniformly among those that the record does not
exclude. For $K$ candidates, where candidate $i$ pays $1$ if it is the good candidate $J$ and $0$
otherwise and the arm $\star$ pays $0$ and shows $J$, and for $T$ rounds:

1. for every good candidate $J$, the mean number of rounds among the first $T$ in which Thompson
   sampling plays the arm $\star$ is $0$;
2. its Bayes regret, the mean number of rounds with reward $0$ among the first $T$ for $J$
   uniform on the candidates ($0$ for $K = 0$), is $\sum_{s < \min(T, K)} (K - 1 - s)/K$;
3. if $1 \le K \le T + 1$, its Bayes regret is $(K - 1)/2$.

Source: in substance, that Thompson sampling never plays an arm that is known not to be the best but
reveals the best one, rules out the other arms one by one, and has a regret that grows linearly in
their number, is in D. Russo and B. Van Roy, *Learning to Optimize via Information-Directed
Sampling*, Operations Research 66 (2018). Derived here: the exact values, with their proofs. -/
theorem thompson_regret :
    (∀ (J : Fin K) T,
      expectSum thompson (fun a _ => if a = none then 1 else 0) J T 0 Fin.elim0 = 0) ∧
    (∀ T, bayesRegret (thompson (K := K)) T =
      ∑ s ∈ range (min T K), ((K : ℝ) - 1 - s) / K) ∧
    ∀ T, 1 ≤ K → K ≤ T + 1 → bayesRegret (thompson (K := K)) T = ((K : ℝ) - 1) / 2 := by
  have hb : ∀ T, bayesRegret (thompson (K := K)) T = searchCost K T / K := by
    intro T
    rcases Nat.eq_zero_or_pos K with rfl | hK
    · simp [bayesRegret]
    · unfold bayesRegret
      have h := sum_expectSum_thompson (K := K) T 0 Fin.elim0
        (by rw [consistent_elim0]; exact univ_nonempty_iff.2 ⟨⟨0, hK⟩⟩)
      rw [consistent_elim0, card_univ, Fintype.card_fin] at h
      rw [h]
  refine ⟨fun J T => expectSum_thompson_asks T 0 _ J (by simp [consistent_elim0]),
    fun T => by rw [hb, searchCost, sum_div], fun T hK hKT => ?_⟩
  rw [hb, searchCost_of_le hK hKT]
  have : (K : ℝ) ≠ 0 := by exact_mod_cast (show K ≠ 0 by omega)
  field_simp

/-- **Asking first is a policy whose regret is $\min(T, 1)$ for every good candidate.** The
policy that plays the arm $\star$ in round $0$ and then, in every later round, the candidate that
$\star$ showed gives nonnegative weights of sum $1$ to the arms after every record. For $K$
candidates, where candidate $i$ pays $1$ if it is the good candidate $J$ and $0$ otherwise and the
arm $\star$ pays $0$ and shows $J$, and for $T$ rounds:

1. for every good candidate $J$, its mean number of rounds with reward $0$ among the first $T$ is
   $\min(T, 1)$;
2. if $K \ge 1$, its Bayes regret, the mean of this number for $J$ uniform on the candidates, is
   $\min(T, 1)$.

Source: in substance, that playing first the arm that reveals the best one has a regret that does
not grow with the number of arms is in D. Russo and B. Van Roy, *Learning to Optimize via
Information-Directed Sampling*, Operations Research 66 (2018). Derived here: the exact values, with
their proofs. -/
theorem askFirst_regret :
    IsPolicy (askFirst (K := K)) ∧
    (∀ (J : Fin K) T, expectSum askFirst miss J T 0 Fin.elim0 = min (T : ℝ) 1) ∧
    ∀ T, 1 ≤ K → bayesRegret (askFirst (K := K)) T = min (T : ℝ) 1 := by
  have hv : ∀ (J : Fin K) T, expectSum askFirst miss J T 0 Fin.elim0 = min (T : ℝ) 1 := by
    intro J T
    rcases T with _ | n
    · simp [expectSum]
    · rw [expectSum_succ]
      simp only [askFirst, ite_mul, one_mul, zero_mul]
      rw [Fintype.sum_ite_eq']
      rw [expectSum_askFirst_shown J n 0 _ (by rw [Fin.snoc_zero]; rfl), miss_none]
      push_cast
      rw [min_eq_right (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)])]
      ring
  refine ⟨⟨fun t h a => ?_, fun t h => ?_⟩, hv, fun T hK => ?_⟩
  · rcases t with _ | t
    · simp only [askFirst]; split_ifs <;> norm_num
    · simp only [askFirst]
      split <;> split_ifs <;> norm_num
  · rcases t with _ | t
    · simp [askFirst]
    · simp only [askFirst]
      split <;> simp
  · unfold bayesRegret
    simp only [hv, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have : (K : ℝ) ≠ 0 := by exact_mod_cast (show K ≠ 0 by omega)
    field_simp

/-- **The least Bayes regret over all policies is $\min(1, S)$, with
$S = \sum_{s < \min(T, K)} (K - 1 - s)/K$, and the better of Thompson sampling and asking first
attains it.** Let $K$ candidates, where candidate $i$ pays $1$ if it is the good candidate $J$
and $0$ otherwise and one more arm $\star$ pays $0$ and shows $J$, and $T$ rounds. A policy gives
nonnegative weights of sum $1$ to the arms after each record of the arms played and of what they
showed; its Bayes regret is the mean number of rounds with reward $0$ among the first $T$ for $J$
uniform on the candidates ($0$ for $K = 0$). Thompson sampling plays a candidate chosen uniformly
among those that the record does not exclude; asking first plays $\star$ in round $0$ and then
the candidate shown. Then:

1. every policy has Bayes regret at least $\min(1, S)$;
2. the smaller of the Bayes regrets of Thompson sampling and of asking first is $\min(1, S)$;
3. $\min(1, S)$ is the least Bayes regret of a policy;
4. if $K \ge 4$ and $T \ge K - 1$, then $\min(1, S) = 1$ and Thompson sampling has Bayes regret
   $(K - 1)/2$.

Source: in substance, the example of an arm that is known not to be the best but reveals the best
one, and the failure of Thompson sampling on it, are in D. Russo and B. Van Roy, *Learning to
Optimize via Information-Directed Sampling*, Operations Research 66 (2018). Derived here: the exact
values and the lower bound for every policy, with their proofs. -/
theorem isLeast_bayesRegret (K T : ℕ) :
    (∀ π : (t : ℕ) → Record K t → Arm K → ℝ, IsPolicy π →
      min 1 (∑ s ∈ range (min T K), ((K : ℝ) - 1 - s) / K) ≤ bayesRegret π T) ∧
    min (bayesRegret (thompson (K := K)) T) (bayesRegret (askFirst (K := K)) T) =
      min 1 (∑ s ∈ range (min T K), ((K : ℝ) - 1 - s) / K) ∧
    IsLeast {r | ∃ π : (t : ℕ) → Record K t → Arm K → ℝ, IsPolicy π ∧ bayesRegret π T = r}
      (min 1 (∑ s ∈ range (min T K), ((K : ℝ) - 1 - s) / K)) ∧
    (4 ≤ K → K ≤ T + 1 → min 1 (∑ s ∈ range (min T K), ((K : ℝ) - 1 - s) / K) = 1 ∧
      bayesRegret (thompson (K := K)) T = ((K : ℝ) - 1) / 2) := by
  have hS : ∑ s ∈ range (min T K), ((K : ℝ) - 1 - s) / K = searchCost K T / K := by
    rw [searchCost, sum_div]
  have hlow : ∀ π : (t : ℕ) → Record K t → Arm K → ℝ, IsPolicy π →
      min 1 (∑ s ∈ range (min T K), ((K : ℝ) - 1 - s) / K) ≤ bayesRegret π T := by
    intro π hπ
    rw [hS]
    rcases Nat.eq_zero_or_pos K with rfl | hK
    · simp [bayesRegret, searchCost]
    · have h := lower_bound hπ T 0 Fin.elim0
      rw [consistent_elim0, card_univ, Fintype.card_fin] at h
      have hKr : (0 : ℝ) < K := by exact_mod_cast hK
      unfold bayesRegret
      rw [le_div_iff₀ hKr]
      refine le_trans ?_ h
      rcases le_total (1 : ℝ) (searchCost K T / K) with h1 | h1
      · rw [min_eq_left h1, one_mul]
        refine le_min le_rfl ?_
        rwa [le_div_iff₀ hKr, one_mul] at h1
      · rw [min_eq_right h1, div_mul_cancel₀ _ hKr.ne']
        refine le_min ?_ le_rfl
        rwa [div_le_iff₀ hKr, one_mul] at h1
  have hmin : min (bayesRegret (thompson (K := K)) T) (bayesRegret (askFirst (K := K)) T) =
      min 1 (∑ s ∈ range (min T K), ((K : ℝ) - 1 - s) / K) := by
    rcases Nat.eq_zero_or_pos K with rfl | hK
    · simp [bayesRegret]
    · rw [thompson_regret.2.1 T, askFirst_regret.2.2 T hK]
      rcases T with _ | n
      · simp
      · push_cast
        rw [min_eq_right (a := (n : ℝ) + 1) (b := 1) (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]),
          min_comm]
  have hT : 4 ≤ K → K ≤ T + 1 → bayesRegret (thompson (K := K)) T = ((K : ℝ) - 1) / 2 :=
    fun h4 hKT => thompson_regret.2.2 T (by omega) hKT
  refine ⟨hlow, hmin, ⟨?_, fun r ⟨π, hπ, hr⟩ => hr ▸ hlow π hπ⟩, fun h4 hKT => ⟨?_, hT h4 hKT⟩⟩
  swap
  · rw [← thompson_regret.2.1 T, hT h4 hKT]
    have : (4 : ℝ) ≤ K := by exact_mod_cast h4
    rw [min_eq_left (by linarith)]
  rw [← hmin]
  rcases min_choice (bayesRegret (thompson (K := K)) T) (bayesRegret (askFirst (K := K)) T)
    with h | h
  · exact ⟨thompson, thompson_eq_posterior.1, h.symm⟩
  · exact ⟨askFirst, askFirst_regret.1, h.symm⟩

end Cslib.MachineLearning.Bandit.ThompsonNeverAsks
