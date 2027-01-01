/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.Bandit.SequentialHalving.Policy
import Mathlib.Data.Nat.Digits.Lemmas

/-!
# Choosing a configuration from training curves: successive halving without randomness

Configurations $0, \dots, n - 1$ (the arms) are trained; after $t$ units of training the arm $i$
has the loss $\ell_i(t)$, within $g(t)$ of a number $\nu_i$, in applications its limit:
$|\ell_i(t) - \nu_i| \le g(t)$ for $t \ge 1$. There is no randomness and no assumption on $g$
beyond this bound. Successive halving runs $\lceil \log_2 n \rceil$ rounds. The round $r$ trains
each of its $m_r$ active arms for $k_r$ units, with $m_0 = n$ and
$m_{r+1} = \lceil m_r / 2 \rceil$, and keeps a halving of the active set by the losses
$\ell_i(k_r)$: a set of $\lceil m_r / 2 \rceil$ active arms, each with a loss at most that of every
dropped arm, with any choice at ties.

* `isHalving_keep`: the selection rule of sequential halving, applied to the negated losses, is a
  halving.
* `star_mem_of_isHalving` (one round): if the losses $x_i$ of the active set $A$ are within
  $\varepsilon$ of the limits, $\star \in A$, and fewer than $\lceil |A| / 2 \rceil$ arms
  $j \ne \star$ of $A$ have $\nu_j - \nu_\star \le 2 \varepsilon$, then every halving keeps $\star$.
* `halving_curves` (all rounds): let $H$ be a natural number such that, for all $m, t \ge 1$ with
  $m t \ge H$, fewer than $m$ arms $j \ne \star$ have $\nu_j - \nu_\star \le 2 g(t)$. If the curves
  are within $g$ of their limits, every round $r < \lceil \log_2 n \rceil$ trains $k_r \ge 1$
  units with $2H \le m_r k_r$, and each round keeps a halving, then the last active arm is $\star$.
* `halving_training`: the least natural $k_r$ with $2H \le m_r k_r$ is $\lceil 2H/m_r\rceil$. For
  $H=0$ this is zero and does not meet the separate positivity requirement. For this rounded
  schedule the total is at most $2H \lceil \log_2 n \rceil + 2(n-1) - s_2(n-1)$, where $s_2$ is the
  binary digit sum. At $n=0$ both the round count and $n-1$ are read as zero.

The hypothesis on $H$ is written with products, not quotients, so that it needs neither a
nonincreasing $g$ nor the assumption that $\star$ is a best arm. For $n\ge1$, with $n+1$ arms of
limits $j/n$, $\star=0$ and $g(t)=1/t$, the constant $H=2n+1$ qualifies (a test). With $k_r=\lceil
2H/m_r\rceil$ the total is at most $2(2n+1)\lceil\log_2(n+1)\rceil + 2n - s_2(n)$.

## Implementation notes

In one round, if $\star$ is dropped then every kept arm $j$ has
$\nu_j - \varepsilon \le x_j \le x_\star \le \nu_\star + \varepsilon$, which gives
$\lceil |A| / 2 \rceil$ arms with $\nu_j - \nu_\star \le 2 \varepsilon$. The rounds follow by
induction, with the hypothesis on $H$ for $m = \lceil m_r / 2 \rceil$, since
$2H \le m_r k_r \le 2 \lceil m_r / 2 \rceil k_r$. For the training,
$m \lceil 2H / m \rceil \le 2H + m - 1$, $m_r - 1 = \lfloor (n - 1) / 2^r \rfloor$, and
$\sum_{r \ge 0} \lfloor N / 2^r \rfloor = 2N - s_2(N)$ by Legendre's formula.

## References

* K. Jamieson and A. Talwalkar, *Non-stochastic Best Arm Identification and Hyperparameter
  Optimization*, AISTATS 2016 (PMLR 51), Theorem 1, p. 243, and its proof, arXiv:1502.07943v1,
  Appendix A, p. 11 (not read; unverified).
-/

@[expose] public section

namespace Cslib.MachineLearning.Bandit.SuccessiveHalvingCurves

open Finset Cslib.MachineLearning.Bandit.SequentialHalving

variable {n : ℕ}

/-- **Halving of a set of arms by their losses.** Let $n$ be a natural number, $x_0, \dots, x_{n-1}$
real losses, and $A$ and $B$ sets of arms among $0, \dots, n - 1$. The set $B$ is a halving of $A$
by the losses when $B \subseteq A$, $|B| = \lceil |A| / 2 \rceil$, and $x_i \le x_j$ for all $i \in
B$ and $j \in A \setminus B$; at ties any choice is allowed.

Source: the step of successive halving that keeps the better half of the arms, as in K. Jamieson and
A. Talwalkar, *Non-stochastic Best Arm Identification and Hyperparameter Optimization*, AISTATS 2016
(PMLR 51) (not read; unverified); adapted: any choice at ties. -/
def IsHalving (x : Fin n → ℝ) (A B : Finset (Fin n)) : Prop :=
  B ⊆ A ∧ B.card = (A.card + 1) / 2 ∧ ∀ a ∈ B, ∀ b ∈ A, b ∉ B → x a ≤ x b

/-- **The selection rule of sequential halving is a halving.** Let $A$ be a set of arms among
$0, \dots, n - 1$ and let $x_i$ be real losses. Say that $j$ ranks ahead of $i$ when
$x_j < x_i$, or $x_j = x_i$ and $j < i$, and let $B$ be the set of the arms $i \in A$ such that
fewer than $\lceil |A| / 2 \rceil$ arms of $A$ rank ahead of $i$. Then $B \subseteq A$,
$|B| = \lceil |A| / 2 \rceil$, and $x_i \le x_j$ for all $i \in B$ and $j \in A \setminus B$.

Source: derived here. -/
theorem isHalving_keep (x : Fin n → ℝ) (A : Finset (Fin n)) :
    IsHalving x A (SequentialHalving.keep (fun a => -x a) A) := by
  refine ⟨filter_subset _ _, card_keep _ _, fun i hi j hj hjk => ?_⟩
  by_contra hlt
  rw [not_le] at hlt
  simp only [SequentialHalving.keep, mem_filter] at hi hjk
  have hj' : (A.card + 1) / 2 ≤
      (A.filter fun l => -x j < -x l ∨ (-x j = -x l ∧ l < j)).card := by
    by_contra h
    exact hjk ⟨hj, not_le.1 h⟩
  -- Every arm ahead of `j` is ahead of `i`, and so is `j` itself.
  have hsub : insert j (A.filter fun l => -x j < -x l ∨ (-x j = -x l ∧ l < j)) ⊆
      A.filter fun l => -x i < -x l ∨ (-x i = -x l ∧ l < i) := by
    intro l hl
    rcases mem_insert.1 hl with rfl | hl
    · exact mem_filter.2 ⟨hj, Or.inl (by linarith)⟩
    · obtain ⟨hlA, hl⟩ := mem_filter.1 hl
      refine mem_filter.2 ⟨hlA, Or.inl ?_⟩
      rcases hl with hl | ⟨hl, -⟩ <;> linarith
  have hnot : j ∉ A.filter fun l => -x j < -x l ∨ (-x j = -x l ∧ l < j) := by
    simp
  have := card_le_card hsub
  rw [card_insert_of_notMem hnot] at this
  omega

/-- **If $\star \in A$, the losses on $A$ differ from their reference values $\nu_i$ by at most
$\varepsilon$, and fewer than $\lceil |A|/2\rceil$ rivals in $A$ have $\nu_j \le
\nu_\star+2\varepsilon$, every halving keeps $\star$.** Let $A$ be a set of arms among $0, \dots,
n - 1$, let $x_i$ be their losses and $\nu_i$ real numbers, in applications the limits of the
losses, with $|x_i - \nu_i| \le \varepsilon$ for every $i \in A$, and let $\star \in A$. Let $B$ be
a halving of $A$ by the losses, that is, a set $B \subseteq A$ of $\lceil |A| / 2 \rceil$ arms with
$x_i \le x_j$ for all $i \in B$ and $j \in A \setminus B$. If fewer than $\lceil |A| / 2 \rceil$
arms $j \ne \star$ of $A$ have $\nu_j - \nu_\star \le 2 \varepsilon$, then $\star \in B$.

Source: adapted from the proof of Theorem 1 of K. Jamieson and A. Talwalkar, *Non-stochastic Best
Arm Identification and Hyperparameter Optimization*, AISTATS 2016 (PMLR 51), p. 243 (not read;
unverified), whose first step (arXiv:1502.07943v1, Appendix A, p. 11) shows that if the arm of least
limit is dropped in a round, more than half of the arms of that round have a limit within twice the
error envelope of the least limit. Changes here: any choice at ties, the condition written as a
count on the active set, and any arm $\star$ of the active set in place of the arm of least
limit. -/
theorem star_mem_of_isHalving {x ν : Fin n → ℝ} {ε : ℝ} {A B : Finset (Fin n)} {star : Fin n}
    (hB : IsHalving x A B) (hstar : star ∈ A) (hx : ∀ a ∈ A, |x a - ν a| ≤ ε)
    (hfew : (A.filter fun j => j ≠ star ∧ ν j - ν star ≤ 2 * ε).card < (A.card + 1) / 2) :
    star ∈ B := by
  by_contra hout
  obtain ⟨hBA, hcard, hord⟩ := hB
  -- Every kept arm is within `2ε` of `⋆` in the limit.
  have hsub : B ⊆ A.filter fun j => j ≠ star ∧ ν j - ν star ≤ 2 * ε := by
    intro i hi
    have hiA := hBA hi
    have h1 := hord i hi star hstar hout
    have h2 := abs_le.1 (hx i hiA)
    have h3 := abs_le.1 (hx star hstar)
    refine mem_filter.2 ⟨hiA, fun h => hout (h ▸ hi), ?_⟩
    linarith
  have := card_le_card hsub
  omega

/-- **Successive halving from all arms ends with $\star$ if losses are within $g(t)$ of $\nu_i$ for
$t\ge1$, fewer than $m$ rivals have $\nu_j\le\nu_\star+2g(t)$ whenever $m,t\ge1$ and $mt\ge H$, and
each round trains its $m_r$ active arms for $k_r\ge1$ units each with $m_r k_r\ge2H$.** Let
$\ell_i(t)$ be the loss of the arm $i \in \{0, \dots, n - 1\}$ after $t$ units of training, $\nu_i$
a real number, in applications the limit of $\ell_i$, and $g$ a function with $|\ell_i(t) - \nu_i|
\le g(t)$ for all $i$ and $t \ge 1$. Let $\star$ be an arm and $H$ a natural number such that, for
all natural numbers $m, t \ge 1$ with $H \le m t$, fewer than $m$ arms $j \ne \star$ have $\nu_j -
\nu_\star \le 2 g(t)$. Let $R = \lceil \log_2 n \rceil$, $m_0 = n$ and $m_{r+1} = \lceil m_r / 2
\rceil$. Let $A_0$ be the set of all arms, and for each round $r < R$ let $k_r \ge 1$ with $2H \le
m_r k_r$ and let $A_{r+1}$ be a halving of $A_r$ by the losses $\ell_i(k_r)$, that is, a set
$A_{r+1} \subseteq A_r$ of $\lceil |A_r| / 2 \rceil$ arms with $\ell_i(k_r) \le \ell_j(k_r)$ for all
$i \in A_{r+1}$ and $j \in A_r \setminus A_{r+1}$. Then $A_R = \{\star\}$.

Source: adapted from Theorem 1 of K. Jamieson and A. Talwalkar, *Non-stochastic Best Arm
Identification and Hyperparameter Optimization*, AISTATS 2016 (PMLR 51), p. 243, and its proof (not
read; unverified): successive halving on losses within a nonincreasing error envelope of their
limits returns the arm of least limit once the budget is large enough. Changes here: any choice at
ties, the condition on the gaps written with the products $m t \ge H$ in place of the inverse of the
envelope, no monotonicity of the envelope, and $\star$ not assumed to have the least limit. -/
theorem halving_curves {ℓ : Fin n → ℕ → ℝ} {ν : Fin n → ℝ} {g : ℕ → ℝ} {star : Fin n} {H : ℕ}
    {k : ℕ → ℕ} {A : ℕ → Finset (Fin n)}
    (hℓ : ∀ a t, 1 ≤ t → |ℓ a t - ν a| ≤ g t)
    (hH : ∀ m t : ℕ, 0 < m → 1 ≤ t → H ≤ m * t →
      (univ.filter fun j => j ≠ star ∧ ν j - ν star ≤ 2 * g t).card < m)
    (hk : ∀ r < numPhases n, 1 ≤ k r ∧ 2 * H ≤ survivorCount n r * k r)
    (hA0 : A 0 = univ)
    (hA : ∀ r < numPhases n, IsHalving (fun a => ℓ a (k r)) (A r) (A (r + 1))) :
    A (numPhases n) = {star} := by
  have hn : 1 ≤ n := star.pos
  -- Before every round, the active set has the scheduled size and contains `⋆`.
  have key : ∀ r ≤ numPhases n, star ∈ A r ∧ (A r).card = survivorCount n r := by
    intro r
    induction r with
    | zero =>
      intro _
      rw [hA0]
      exact ⟨mem_univ _, by simp [survivorCount]⟩
    | succ r ih =>
      intro hr
      have hrR : r < numPhases n := by omega
      obtain ⟨hstar, hcard⟩ := ih hrR.le
      obtain ⟨hk1, hk2⟩ := hk r hrR
      have hB := hA r hrR
      refine ⟨?_, by rw [hB.2.1, hcard]; rfl⟩
      set c := ((A r).card + 1) / 2 with hc
      have hm : 1 ≤ survivorCount n r := survivorCount_pos hn r
      have hcpos : 0 < c := by omega
      have h2c : survivorCount n r ≤ 2 * c := by omega
      have hHc : H ≤ c * k r := by
        have h1 : survivorCount n r * k r ≤ 2 * c * k r := Nat.mul_le_mul_right _ h2c
        have h2 : 2 * H ≤ 2 * (c * k r) := by rw [← mul_assoc]; omega
        omega
      refine star_mem_of_isHalving hB hstar (fun i _ => hℓ i (k r) hk1) ?_
      refine lt_of_le_of_lt (card_le_card fun j hj => ?_) (hH c (k r) hcpos hk1 hHc)
      obtain ⟨-, hj⟩ := mem_filter.1 hj
      exact mem_filter.2 ⟨mem_univ _, hj⟩
  obtain ⟨hstar, hcard⟩ := key (numPhases n) le_rfl
  rw [survivorCount_numPhases hn] at hcard
  obtain ⟨a, ha⟩ := card_eq_one.1 hcard
  rw [ha] at hstar ⊢
  rw [mem_singleton.1 hstar]

/-! ### The total training -/

-- The survivor counts minus one halve exactly: `m_r - 1 = ⌊(n - 1) / 2^r⌋`.
private lemma survivorCount_sub_one (n r : ℕ) : survivorCount n r - 1 = (n - 1) / 2 ^ r := by
  induction r with
  | zero => simp [survivorCount]
  | succ r ih =>
    change (survivorCount n r + 1) / 2 - 1 = (n - 1) / 2 ^ (r + 1)
    rw [pow_succ, ← Nat.div_div_eq_div_mul, ← ih]
    omega

-- Terms beyond `b` with `N < 2^b` vanish: the sum of `⌊N / 2^r⌋` is the same for every such `b`.
private lemma sum_div_pow_eq {N b c : ℕ} (hb : N < 2 ^ b) (hbc : b ≤ c) :
    ∑ r ∈ range b, N / 2 ^ r = ∑ r ∈ range c, N / 2 ^ r := by
  rw [← sum_range_add_sum_Ico _ hbc, sum_eq_zero (s := Ico b c), add_zero]
  intro r hr
  have hr' := (mem_Ico.1 hr).1
  exact Nat.div_eq_of_lt (lt_of_lt_of_le hb (Nat.pow_le_pow_right two_pos hr'))

-- `∑_{r < b} ⌊N / 2^r⌋ = 2N - s₂(N)` whenever `N < 2^b` (Legendre's formula).
private lemma sum_div_pow (N b : ℕ) (hb : N < 2 ^ b) :
    ∑ r ∈ range b, N / 2 ^ r = 2 * N - (Nat.digits 2 N).sum := by
  have hL := Nat.lt_pow_succ_log_self one_lt_two N
  rw [sum_div_pow_eq hb (le_max_left b (Nat.log 2 N + 2)),
    ← sum_div_pow_eq (lt_of_lt_of_le hL (Nat.pow_le_pow_right two_pos (by omega)))
      (le_max_right b (Nat.log 2 N + 2)), sum_range_succ']
  have h := Nat.sub_one_mul_sum_log_div_pow_eq_sub_sum_digits (p := 2) N
  simp only [Nat.add_one_sub_one, one_mul, Nat.succ_eq_add_one] at h
  have hd := Nat.digit_sum_le 2 N
  simp only [pow_zero, Nat.div_one, pow_succ] at h ⊢
  omega

/-- **The training of successive halving, rounding included.** Let $n$ and $H$ be natural numbers,
$R=\lceil \log_2 n \rceil$ for $n>0$ and $R=0$ for $n=0$, $m_0=n$ and $m_{r+1}=\lceil m_r/2\rceil$.
Then:

1. for all natural numbers $m \ge 1$ and $k$, $2H \le m k$ if and only if
   $k \ge \lceil 2H / m \rceil$;
2. $\sum_{r < R} m_r \lceil 2H / m_r \rceil \le 2 H R + 2 (n - 1) - s_2(n - 1)$, where $s_2(N)$
   is the sum of the binary digits of $N$ (and $n - 1$ is read as $0$ when $n = 0$).

Source: derived here. The leading term $2H\lceil \log_2 n \rceil$ has the form of the budget in
Theorem 1 of K. Jamieson and A. Talwalkar, *Non-stochastic Best Arm Identification and
Hyperparameter Optimization*, AISTATS 2016 (PMLR 51), p. 243 (not read; unverified); the rounding is
derived here. -/
theorem halving_training (n H : ℕ) :
    (∀ m k : ℕ, 0 < m → (2 * H ≤ m * k ↔ (2 * H + m - 1) / m ≤ k)) ∧
    ∑ r ∈ range (numPhases n), survivorCount n r *
        ((2 * H + survivorCount n r - 1) / survivorCount n r) ≤
      2 * H * numPhases n + (2 * (n - 1) - (Nat.digits 2 (n - 1)).sum) := by
  refine ⟨fun m k hm => ?_, ?_⟩
  · rw [Nat.div_le_iff_le_mul_add_pred hm]
    omega
  · calc ∑ r ∈ range (numPhases n), survivorCount n r *
          ((2 * H + survivorCount n r - 1) / survivorCount n r)
        ≤ ∑ r ∈ range (numPhases n), (2 * H + (n - 1) / 2 ^ r) := by
          refine sum_le_sum fun r _ => ?_
          rw [← survivorCount_sub_one, mul_comm]
          have := Nat.div_mul_le_self (2 * H + survivorCount n r - 1) (survivorCount n r)
          omega
      _ = 2 * H * numPhases n + (2 * (n - 1) - (Nat.digits 2 (n - 1)).sum) := by
          rw [sum_add_distrib, sum_const, card_range, smul_eq_mul, mul_comm]
          congr 1
          refine sum_div_pow _ _ ?_
          rcases Nat.eq_zero_or_pos n with rfl | hn
          · simp
          · have := Nat.le_pow_clog one_lt_two n
            unfold numPhases
            omega

end Cslib.MachineLearning.Bandit.SuccessiveHalvingCurves
