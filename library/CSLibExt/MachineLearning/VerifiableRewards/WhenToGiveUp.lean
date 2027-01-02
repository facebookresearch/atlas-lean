/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.VerifiableRewards.PassAtK

/-! # When to give up

An agent tries a problem again and again. A solution is recognized when it comes. After how many
failures should it give up?

The problem at hand is drawn from a finite set with weights $\omega(x) \ge 0$ of total $1$, and the
agent does not know which one it is. Each attempt solves the problem $x$ with probability $p(x) \in
[0, 1]$, independently of the other attempts, and costs $c$; the first solution pays $R$ and ends
the search. Then $f(k) = \sum_x \omega(x)(1 - p(x))^k$ is the probability that $k$ attempts all
fail. A rule is here a limit $m$ on the number of attempts. Its value $$V(m) = R\,(1 - f(m)) - c
\sum_{k<m} f(k)$$ is $R$ times the probability of a solution within $m$ attempts minus $c$ times the
mean number of attempts.

* `allFail`, `giveUpValue`: the probability $f(k)$ and the value $V(m)$.
* `giveUpValue_eq_mean`: $1 - f(m)$ is the probability of a solution within $m$ attempts and
  $\sum_{k<m} f(k)$ is the mean number of attempts, for the law of the first success.
* `next_attempt_less_promising`: one more attempt changes the value by $R(f(m) - f(m+1)) - c f(m)$.
  If $f(m+1)>0$, the next success probability after $m+1$ failures is at most that after $m$
  failures.
* `stop_at_first_unprofitable_attempt`: for any nonincreasing log-convex sequence $f \ge 0$ and $R
  \ge 0$, the first index with nonpositive gain, if it exists, maximizes value over finite limits.
* `giveUpValue_of_known_difficulty`: for a known success probability $p_0$, zero attempts are
  optimal if $p_0R<c$; otherwise the value is nondecreasing in the finite limit.
* `possible_or_impossible`: a problem that is possible or impossible, and an example in which it is
  best to give up after $2$ or $3$ failures.
* `cost_of_uncertainty`: for $R,c\ge 0$, upper bounds from the individual success probabilities and
  from the value for equally hard problems with the same mean success probability.
* `give_up_with_density_prior`: an optimal finite limit for $b>0$, $R\ge 0$, $c>0$ and the failure
  sequence $f(k)=\prod_{j<k}\frac{j+1}{b+j+1}$.

**Reading.** For $R\ge 0$, it suffices to look one attempt ahead: the first nonpositive gain, if
any, gives an optimal finite limit. When $f(m)>0$, the gain is nonpositive if and only if
$R(1-f(m+1)/f(m))\le c$. If every gain is nonnegative, the values of finite limits are
nondecreasing. Nothing is claimed on attempts that learn from failures, on an unknown prior, or on a
deadline.

## References

* F. Proschan, *Theoretical Explanation of Observed Decreasing Failure Rate*, Technometrics 5, 1963
  (not read; unverified)
* Y. S. Chow, H. Robbins and D. Siegmund, *Great Expectations: The Theory of Optimal Stopping*,
  Houghton Mifflin, 1971 (not read; unverified)
-/

@[expose] public section

open Finset

namespace Cslib.MachineLearning.VerifiableRewards.WhenToGiveUp

variable {ι : Type*} [Fintype ι]

/-- **Weighted sum of failure powers for a finite set of problems.** For a finite set of problems,
real numbers $\omega(x)$ and $p(x)$ and a natural number $k$ of attempts, $$f(k) = \sum_x
\omega(x)\,(1 - p(x))^k.$$ When $\omega \ge 0$, $\sum_x \omega(x) = 1$ and $0 \le p \le 1$, it is
the probability of $k$ failures when a single problem $x$ is drawn with weights $\omega$ and,
conditional on $x$, attempts are independent with success probability $p(x)$.

Source: introduced here. No novelty is claimed. -/
noncomputable def allFail (ω p : ι → ℝ) (k : ℕ) : ℝ :=
  ∑ x, ω x * (1 - p x) ^ k

/-- **The value of giving up after $m$ failures.** For real numbers $R$ and $c$, a real sequence
$f(k)$ and a number $m \ge 0$,
$$V(m) = R\,(1 - f(m)) - c \sum_{k<m} f(k).$$
When $f(k)$ is the probability that $k$ attempts all fail, $V(m)$ is $R$ times the probability of a
solution within $m$ attempts minus $c$ times the mean number of attempts of the rule that gives up
after $m$ failures.

Source: introduced here. No novelty is claimed. -/
noncomputable def giveUpValue (R c : ℝ) (f : ℕ → ℝ) (m : ℕ) : ℝ :=
  R * (1 - f m) - c * ∑ k ∈ range m, f k

-- One more attempt changes the value by the gain of that attempt.
private theorem giveUpValue_succ (R c : ℝ) (f : ℕ → ℝ) (m : ℕ) :
    giveUpValue R c f (m + 1) = giveUpValue R c f m + (R * (f m - f (m + 1)) - c * f m) := by
  simp only [giveUpValue, sum_range_succ]
  ring

-- With one success probability for all problems, all attempts fail with the power.
private theorem allFail_const {ω : ι → ℝ} (hω1 : ∑ x, ω x = 1) (p₀ : ℝ) (k : ℕ) :
    allFail ω (fun _ ↦ p₀) k = (1 - p₀) ^ k := by
  simp only [allFail, ← sum_mul, hω1, one_mul]

-- The value of a known success probability in closed form.
private theorem giveUpValue_pow {p₀ : ℝ} (hp : p₀ ≠ 0) (R c : ℝ) (m : ℕ) :
    giveUpValue R c (fun k ↦ (1 - p₀) ^ k) m = (R - c / p₀) * passAtK m p₀ := by
  have hq : 1 - p₀ ≠ 1 := fun h ↦ hp (by linarith)
  simp only [giveUpValue, passAtK, geom_sum_eq hq]
  field_simp
  ring

-- A known success probability in (0, 1] is worth at most max(R - c/p, 0).
private theorem giveUpValue_pow_le {p₀ : ℝ} (hp0 : 0 < p₀) (hp1 : p₀ ≤ 1) (R c : ℝ) (m : ℕ) :
    giveUpValue R c (fun k ↦ (1 - p₀) ^ k) m ≤ max (R - c / p₀) 0 := by
  rw [giveUpValue_pow hp0.ne']
  have h0 : 0 ≤ (1 - p₀) ^ m := pow_nonneg (by linarith) m
  have h1 : (1 - p₀) ^ m ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have ha : 0 ≤ passAtK m p₀ := by simp only [passAtK]; linarith
  have hb : passAtK m p₀ ≤ 1 := by simp only [passAtK]; linarith
  rcases le_total 0 (R - c / p₀) with h | h
  · exact (mul_le_of_le_one_right h hb).trans (le_max_left _ _)
  · exact (mul_nonpos_of_nonpos_of_nonneg h ha).trans (le_max_right _ _)

/-- **For real weights of total $1$, two finite-sum identities for $1-f(m)$ and $\sum_{k<m} f(k)$.**
For a finite set of problems with real weights $\omega(x)$ of total $1$ and real numbers $p(x)$, let
$f(k) = \sum_x \omega(x)(1 - p(x))^k$. Then for every $m$:

1. $1 - f(m) = \sum_x \omega(x) \sum_{t<m} (1 - p(x))^t\, p(x)$;
2. $\sum_{k<m} f(k) = \sum_x \omega(x)\, N_x(m)$, where
   $$N_x(m) = \sum_{t<m} (t + 1)(1 - p(x))^t\, p(x) + m\,(1 - p(x))^m.$$

For $\omega \ge 0$ and $0 \le p \le 1$, on the problem $x$ the first success comes at the attempt
$t + 1$ with probability $(1 - p(x))^t\, p(x)$, and the first $m$ attempts all fail with probability
$(1 - p(x))^m$; the rule makes $t + 1$ attempts in the first case and $m$ in the second.

Source: derived here. No novelty is claimed. -/
theorem giveUpValue_eq_mean {ω p : ι → ℝ} (hω1 : ∑ x, ω x = 1) (m : ℕ) :
    1 - allFail ω p m = ∑ x, ω x * ∑ t ∈ range m, (1 - p x) ^ t * p x ∧
    ∑ k ∈ range m, allFail ω p k =
      ∑ x, ω x * (∑ t ∈ range m, ((t : ℝ) + 1) * ((1 - p x) ^ t * p x) + m * (1 - p x) ^ m) := by
  constructor
  · have h : ∀ x, ∑ t ∈ range m, (1 - p x) ^ t * p x = 1 - (1 - p x) ^ m := fun x ↦ by
      rw [← sum_mul]
      have := geom_sum_mul_neg (1 - p x) m
      rw [sub_sub_cancel] at this
      exact this
    simp only [h, allFail, mul_sub, mul_one, sum_sub_distrib, hω1]
  · have h : ∀ x, ∑ k ∈ range m, (1 - p x) ^ k =
        ∑ t ∈ range m, ((t : ℝ) + 1) * ((1 - p x) ^ t * p x) + m * (1 - p x) ^ m := by
      intro x
      induction m with
      | zero => simp
      | succ m ih =>
        rw [sum_range_succ, sum_range_succ, ih]
        push_cast
        ring
    simp only [allFail]
    rw [sum_comm]
    simp only [← mul_sum, h]

/-- **For a finite probability mixture of independent trials conditional on the problem, the next
success probability does not increase between failure histories of positive probability.** Let a
finite set of problems carry weights $\omega(x) \ge 0$ with $\sum_x \omega(x) = 1$ and success
probabilities $p(x) \in [0, 1]$, and let $f(k) = \sum_x \omega(x)(1 - p(x))^k$. Let $R$ and $c$ be
real numbers and $V(m) = R(1 - f(m)) - c \sum_{k<m} f(k)$. Then:

1. $V(m+1) - V(m) = R\,(f(m) - f(m+1)) - c f(m)$ for every $m$;
2. $f(k) \ge 0$ and $f(k+1) \le f(k)$ for every $k$;
3. $f(k+1)^2 \le f(k)\,f(k+2)$ for every $k$;
4. if $f(k+1) > 0$, then $1 - f(k+2)/f(k+1) \le 1 - f(k+1)/f(k)$.

For $f(k)>0$, the number $1 - f(k+1)/f(k)$ is the conditional success probability after $k$
failures. Items 2 to 4 hold for any weights $\omega \ge 0$, not only of total $1$.

Source: derived here, except that item 4, the failure rate of a mixture of geometric laws does not
increase, is the discrete form of the fact that mixtures of exponential laws have a decreasing
failure rate: F. Proschan, *Theoretical Explanation of Observed Decreasing Failure Rate*,
Technometrics 5, 1963 (not read; unverified). -/
theorem next_attempt_less_promising {ω p : ι → ℝ} (hω : ∀ x, 0 ≤ ω x) (hp0 : ∀ x, 0 ≤ p x)
    (hp1 : ∀ x, p x ≤ 1) (R c : ℝ) :
    let f := allFail ω p
    (∀ m, giveUpValue R c f (m + 1) - giveUpValue R c f m = R * (f m - f (m + 1)) - c * f m) ∧
    (∀ k, 0 ≤ f k) ∧ (∀ k, f (k + 1) ≤ f k) ∧ (∀ k, f (k + 1) ^ 2 ≤ f k * f (k + 2)) ∧
    ∀ k, 0 < f (k + 1) → 1 - f (k + 2) / f (k + 1) ≤ 1 - f (k + 1) / f k := by
  intro f
  have hq0 : ∀ x, 0 ≤ 1 - p x := fun x ↦ sub_nonneg.2 (hp1 x)
  have hq1 : ∀ x, 1 - p x ≤ 1 := fun x ↦ by linarith [hp0 x]
  have hnn : ∀ k, 0 ≤ f k := fun k ↦ sum_nonneg fun x _ ↦ mul_nonneg (hω x) (pow_nonneg (hq0 x) k)
  have hanti : ∀ k, f (k + 1) ≤ f k := fun k ↦ sum_le_sum fun x _ ↦
    mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (hq0 x) (hq1 x) (Nat.le_succ k)) (hω x)
  -- Log-convexity is the Cauchy–Schwarz inequality.
  have hlc : ∀ k, f (k + 1) ^ 2 ≤ f k * f (k + 2) := fun k ↦
    sum_sq_le_sum_mul_sum_of_sq_le_mul univ (r := fun x ↦ ω x * (1 - p x) ^ (k + 1))
      (fun x _ ↦ mul_nonneg (hω x) (pow_nonneg (hq0 x) k))
      (fun x _ ↦ mul_nonneg (hω x) (pow_nonneg (hq0 x) (k + 2))) fun x _ ↦ le_of_eq (by ring)
  refine ⟨fun m ↦ by rw [giveUpValue_succ]; ring, hnn, hanti, hlc, fun k hk ↦ ?_⟩
  have hk0 : 0 < f k := hk.trans_le (hanti k)
  rw [sub_le_sub_iff_left, div_le_div_iff₀ hk0 hk]
  nlinarith [hlc k]

/-- **For a nonincreasing log-convex sequence $f \ge 0$ and reward $R \ge 0$, a finite attempt limit
with nonnegative gains before it and nonpositive gain at it maximizes value among finite limits.**
Let $f(k)$ be a real sequence with $f(k) \ge 0$, $f(k+1) \le f(k)$ and $f(k+1)^2 \le f(k)\,f(k+2)$
for every $k$, let $R \ge 0$ and $c$ be real numbers, and let $$V(m) = R\,(1 - f(m)) - c \sum_{k<m}
f(k), \qquad g(m) = R\,(f(m) - f(m+1)) - c f(m),$$ so that $g(m) = V(m+1) - V(m)$ is the gain of the
attempt after $m$ failures. Then:

1. if $g(m) \le 0$, then $g(m+1) \le 0$: once an attempt does not pay, no later attempt pays;
2. if $g(k) \ge 0$ for every $k < m$ and $g(m) \le 0$, then $V(n) \le V(m)$ for every $n$;
3. if $g(m) \ge 0$ for every $m$, then $V$ is nondecreasing on the finite attempt limits.

So the first $m$ with $g(m) \le 0$, if there is one, has the largest value: looking one attempt
ahead is enough. The sequence $f(k) = \sum_x \omega(x)(1 - p(x))^k$ for a finite set with weights
$\omega \ge 0$ and $p(x) \in [0, 1]$ satisfies the sequence hypotheses.

Source: in a monotone stopping problem, in which once a step does not pay no later step pays, the
rule that looks one step ahead is optimal: Y. S. Chow, H. Robbins and D. Siegmund, *Great
Expectations: The Theory of Optimal Stopping*, Houghton Mifflin, 1971 (not read; unverified).
Derived here for this sequence of values, with its proof. -/
theorem stop_at_first_unprofitable_attempt {f : ℕ → ℝ} (hf0 : ∀ k, 0 ≤ f k)
    (hf1 : ∀ k, f (k + 1) ≤ f k) (hf2 : ∀ k, f (k + 1) ^ 2 ≤ f k * f (k + 2)) {R : ℝ}
    (hR : 0 ≤ R) (c : ℝ) :
    let g : ℕ → ℝ := fun m ↦ R * (f m - f (m + 1)) - c * f m
    (∀ m, g m ≤ 0 → g (m + 1) ≤ 0) ∧
    (∀ m, (∀ k < m, 0 ≤ g k) → g m ≤ 0 → ∀ n, giveUpValue R c f n ≤ giveUpValue R c f m) ∧
    ((∀ m, 0 ≤ g m) → Monotone (giveUpValue R c f)) := by
  intro g
  -- Once an attempt does not pay, the next one does not pay either.
  have hnext : ∀ m, g m ≤ 0 → g (m + 1) ≤ 0 := by
    intro m hm
    rcases (hf0 m).eq_or_lt with h0 | h0
    · have h1 : f (m + 1) = 0 := le_antisymm (h0 ▸ hf1 m) (hf0 _)
      have h2 : f (m + 2) = 0 := le_antisymm (h1 ▸ hf1 (m + 1)) (hf0 _)
      simp only [g, h1, h2]
      simp
    · have key : f m * g (m + 1) ≤ 0 := by
        simp only [g] at hm ⊢
        nlinarith [mul_nonneg hR (sub_nonneg.2 (hf2 m)), mul_nonpos_of_nonneg_of_nonpos
          (hf0 (m + 1)) hm]
      by_contra hc
      nlinarith [mul_pos h0 (not_le.1 hc)]
  refine ⟨hnext, fun m hlt hm n ↦ ?_, fun hg ↦ monotone_nat_of_le_succ fun n ↦ ?_⟩
  · -- Before `m` every attempt pays; from `m` on none pays.
    have hup : ∀ d j, j + d = m → giveUpValue R c f j ≤ giveUpValue R c f m := by
      intro d
      induction d with
      | zero => intro j hj; simp only [add_zero] at hj; rw [hj]
      | succ d ih =>
        intro j hj
        have := hlt j (by omega)
        refine le_trans ?_ (ih (j + 1) (by omega))
        rw [giveUpValue_succ]
        linarith
    have hneg : ∀ d, g (m + d) ≤ 0 := fun d ↦ by
      induction d with
      | zero => exact hm
      | succ d ih => exact hnext (m + d) ih
    have hdown : ∀ d, giveUpValue R c f (m + d) ≤ giveUpValue R c f m := fun d ↦ by
      induction d with
      | zero => rfl
      | succ d ih =>
        rw [← add_assoc, giveUpValue_succ]
        linarith [hneg d]
    rcases le_total n m with h | h
    · exact hup (m - n) n (by omega)
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
      exact hdown d
  · rw [giveUpValue_succ]
    linarith [hg n]

/-- **For a common success probability $p_0 \in [0,1]$, reward $R$ and cost $c$, the value is
nondecreasing if $p_0 R \ge c$ and at most zero if $p_0 R < c$. The closed form
$(R-c/p_0)(1-(1-p_0)^m)$ for the value of $m$ attempts assumes $p_0 \ne 0$.** Let the weights
$\omega(x)$ be real with total $1$, let all problems have the same success probability $p_0$, so
that $f(k) = (1 - p_0)^k$, and let $R$ and $c$ be real numbers and $V(m) = R(1 - f(m)) - c
\sum_{k<m} f(k)$. Then:

1. $V(0) = 0$;
2. if $p_0 \ne 0$, then $V(m) = (R - c/p_0)\,(1 - (1 - p_0)^m)$ for every $m$;
3. if $0 \le p_0 \le 1$ and $c \le p_0 R$, then $V$ is nondecreasing;
4. if $0 \le p_0 \le 1$ and $p_0 R < c$, then $V(m) \le 0$ for every $m$.

For $p_0\in[0,1]$ and $p_0R<c$, zero attempts are optimal. In the other case, monotonicity compares
finite limits only.

Source: derived here. No novelty is claimed. -/
theorem giveUpValue_of_known_difficulty {ω : ι → ℝ} (hω1 : ∑ x, ω x = 1) (R c p₀ : ℝ) :
    let V := giveUpValue R c (allFail ω fun _ ↦ p₀)
    V 0 = 0 ∧ (p₀ ≠ 0 → ∀ m, V m = (R - c / p₀) * passAtK m p₀) ∧
    (0 ≤ p₀ → p₀ ≤ 1 → c ≤ p₀ * R → Monotone V) ∧
    (0 ≤ p₀ → p₀ ≤ 1 → p₀ * R < c → ∀ m, V m ≤ 0) := by
  intro V
  have hf := allFail_const hω1 p₀
  -- The gain of the attempt after `m` failures.
  have hgain : ∀ m, V (m + 1) = V m + (1 - p₀) ^ m * (p₀ * R - c) := fun m ↦ by
    simp only [V]
    rw [giveUpValue_succ, hf, hf]
    ring
  have hV0 : V 0 = 0 := by simp [V, giveUpValue, hf]
  refine ⟨hV0, fun hp m ↦ ?_, fun hp0 hp1 hc ↦ monotone_nat_of_le_succ fun m ↦ ?_,
    fun hp0 hp1 hc m ↦ ?_⟩
  · simp only [V]
    rw [← giveUpValue_pow hp R c m]
    simp only [giveUpValue, hf]
  · rw [hgain]
    have := mul_nonneg (pow_nonneg (sub_nonneg.2 hp1) m) (sub_nonneg.2 hc)
    linarith
  · induction m with
    | zero => exact hV0.le
    | succ m ih =>
      rw [hgain]
      have := mul_nonpos_of_nonneg_of_nonpos (pow_nonneg (sub_nonneg.2 hp1) m)
        (sub_nonpos.2 hc.le)
      linarith

/-- **For a problem solvable with probability $p$ per attempt with weight $a$ and impossible with
weight $1-a$, the gain after $m$ failures is nonnegative when $a(1-p)^m(pR-c) \ge c(1-a)$, where $R$
is the reward and $c$ the cost per attempt. For $a=p=1/2$, $R=10$ and $c=1$, the value is largest
after $2$ or $3$ failures.** Let there be two problems, with weights $a$ and $1 - a$ and success
probabilities $p$ and $0$, so that $f(k) = a(1 - p)^k + 1 - a$, and let $V(m) = R(1 - f(m)) - c
\sum_{k<m} f(k)$. Then:

1. for all real numbers $a$, $p$, $R$, $c$ and every $m$, the gain of the attempt after $m$ failures
   is
   $$R\,(f(m) - f(m+1)) - c f(m) = a(1-p)^m (pR - c) - c(1 - a);$$
2. for $a = p = 1/2$, $R = 10$ and $c = 1$, $V(n) = 4 - 4/2^n - n/2$ for every $n$, so $V$ takes the
   values $0, 3/2, 2, 2, 7/4, \dots$;
3. in this case $V(n) \le 2$ for every $n$, with equality exactly for $n = 2$ and $n = 3$.

Source: derived here. No novelty is claimed. -/
theorem possible_or_impossible :
    (∀ (a p R c : ℝ) (m : ℕ),
      let f := allFail (fun b : Bool ↦ if b then a else 1 - a) (fun b ↦ if b then p else 0)
      R * (f m - f (m + 1)) - c * f m = a * (1 - p) ^ m * (p * R - c) - c * (1 - a)) ∧
    let V := giveUpValue 10 1
      (allFail (fun b : Bool ↦ if b then 1 / 2 else 1 / 2) (fun b ↦ if b then 1 / 2 else 0))
    (∀ n : ℕ, V n = 4 - 4 / 2 ^ n - n / 2) ∧ ∀ n, V n ≤ 2 ∧ (V n = 2 ↔ n = 2 ∨ n = 3) := by
  refine ⟨fun a p R c m ↦ ?_, ?_⟩
  · simp only [allFail, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, sub_zero, one_pow]
    ring
  intro V
  have hclosed : ∀ n : ℕ, V n = 4 - 4 / 2 ^ n - n / 2 := by
    intro n
    induction n with
    | zero => simp [V, giveUpValue, allFail]
    | succ n ih =>
      simp only [V] at ih ⊢
      rw [giveUpValue_succ, ih]
      simp only [allFail, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, sub_zero, one_pow]
      rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
      simp only [div_pow, one_pow]
      push_cast
      field_simp
      ring
  refine ⟨hclosed, fun n ↦ ?_⟩
  rw [hclosed]
  rcases Nat.lt_or_ge n 4 with h | h
  · interval_cases n <;> norm_num
  · have h2 : (0 : ℝ) < 4 / 2 ^ n := by positivity
    have h4 : (4 : ℝ) ≤ n := by exact_mod_cast h
    refine ⟨by linarith, ⟨fun he ↦ ?_, fun he ↦ ?_⟩⟩
    · linarith
    · omega

/-- **For a finite probability mixture with nonnegative reward and cost, upper bounds on the value
of a finite attempt limit from the individual success probabilities and from their mean.** Let a
finite set of problems carry weights $\omega(x) \ge 0$ with $\sum_x \omega(x) = 1$ and success
probabilities $p(x) \in [0, 1]$, and let $f(k) = \sum_x \omega(x)(1 - p(x))^k$. Let $R \ge 0$ and $c
\ge 0$, $V(m) = R(1 - f(m)) - c \sum_{k<m} f(k)$, and $\bar p = \sum_x \omega(x) p(x)$. For every
$m$:

1. $V(m) \le \sum_{x : p(x) > 0} \omega(x) \max(R - c/p(x), 0)$;
2. $V(m) \le \bar V(m)$, where $\bar V$ is the value for the success probability $\bar p$ on every
   problem;
3. if $\bar p > 0$, then $V(m) \le \max(R - c/\bar p, 0)$.

Item 2 comes from $f(k) \ge (1 - \bar p)^k$.

Source: derived here. No novelty is claimed. -/
theorem cost_of_uncertainty {ω p : ι → ℝ} (hω : ∀ x, 0 ≤ ω x) (hω1 : ∑ x, ω x = 1)
    (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∀ x, p x ≤ 1) {R c : ℝ} (hR : 0 ≤ R) (hc : 0 ≤ c) (m : ℕ) :
    let μ := ∑ x, ω x * p x
    giveUpValue R c (allFail ω p) m ≤ ∑ x, ω x * (if 0 < p x then max (R - c / p x) 0 else 0) ∧
    giveUpValue R c (allFail ω p) m ≤ giveUpValue R c (allFail ω fun _ ↦ μ) m ∧
    (0 < μ → giveUpValue R c (allFail ω p) m ≤ max (R - c / μ) 0) := by
  intro μ
  have hq0 : ∀ x, 0 ≤ 1 - p x := fun x ↦ sub_nonneg.2 (hp1 x)
  -- The value is the weighted mean of the values for the single problems.
  have hmean : giveUpValue R c (allFail ω p) m =
      ∑ x, ω x * giveUpValue R c (fun k ↦ (1 - p x) ^ k) m := by
    simp only [giveUpValue, allFail]
    rw [sum_comm (s := range m),
      show R * (1 - ∑ x, ω x * (1 - p x) ^ m) = ∑ x, ω x * R - ∑ x, R * (ω x * (1 - p x) ^ m) by
        rw [← sum_mul, hω1, ← mul_sum]; ring, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun x _ ↦ by rw [← mul_sum]; ring
  -- Jensen's inequality: all attempts fail at least as often as with the mean probability.
  have hjensen : ∀ k, (1 - μ) ^ k ≤ allFail ω p k := by
    intro k
    have h1 : 1 - μ = ∑ x, ω x * (1 - p x) := by
      simp only [μ, mul_sub, mul_one, sum_sub_distrib, hω1]
    have := (convexOn_pow k).map_sum_le (t := univ) (w := ω) (p := fun x ↦ 1 - p x)
      (fun x _ ↦ hω x) hω1 (fun x _ ↦ Set.mem_Ici.2 (hq0 x))
    simp only [smul_eq_mul] at this
    rw [h1]
    exact this
  have hμ1 : μ ≤ 1 := by
    calc μ ≤ ∑ x, ω x * 1 := sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (hp1 x) (hω x)
      _ = 1 := by simp [hω1]
  have hconst : giveUpValue R c (allFail ω p) m ≤ giveUpValue R c (allFail ω fun _ ↦ μ) m := by
    simp only [giveUpValue, allFail_const hω1]
    have h1 := hjensen m
    have h2 : ∑ k ∈ range m, (1 - μ) ^ k ≤ ∑ k ∈ range m, allFail ω p k :=
      sum_le_sum fun k _ ↦ hjensen k
    nlinarith [mul_le_mul_of_nonneg_left h1 hR, mul_le_mul_of_nonneg_left h2 hc]
  refine ⟨?_, hconst, fun hμ ↦ ?_⟩
  · rw [hmean]
    refine sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left ?_ (hω x)
    split_ifs with hpx
    · exact giveUpValue_pow_le hpx (hp1 x) R c m
    · have hp : p x = 0 := le_antisymm (not_lt.1 hpx) (hp0 x)
      simp only [giveUpValue, hp, sub_zero, one_pow, sub_self, mul_zero, sum_const, card_range,
        nsmul_eq_mul, mul_one, zero_sub, neg_nonpos]
      positivity
  · refine hconst.trans ?_
    have := giveUpValue_pow_le hμ hμ1 R c m
    simp only [giveUpValue, allFail_const hω1] at this ⊢
    exact this

/-- **For $b > 0$ and $f(k) = \prod_{j<k} (j+1)/(b+j+1)$, the success probability of the attempt
after $k$ failures is $b/(b+1+k)$, and for $R \ge 0$ and $c > 0$ it is best to give up after
$\max(\lceil bR/c - b - 1\rceil, 0)$ failures.** Let $b > 0$ and $f(k) = \prod_{j<k} (j+1)/(b+j+1)$,
so that $f(0) = 1$. Then:

1. $f(k+1) = f(k)\,(1 - b/(b+1+k))$ for every $k$;
2. $f(k) > 0$, $f(k+1) \le f(k)$ and $f(k+1)^2 \le f(k)\,f(k+2)$ for every $k$;
3. for $R \ge 0$, $c > 0$ and $V(m) = R(1 - f(m)) - c \sum_{k<m} f(k)$, $V(n) \le V(m)$ for every
   $n$, where $m$ is the smallest integer $m \ge 0$ with $m \ge bR/c - b - 1$.

In particular $m = 0$ when $R/c \le 1 + 1/b$: then it is best not to try at all. The number $f(k)$
stands for the probability that $k$ attempts fail when the success probability has the density
$b\theta^{b-1}$ on $[0, 1]$.

Source: derived here. No novelty is claimed. -/
theorem give_up_with_density_prior {b : ℝ} (hb : 0 < b) :
    let f : ℕ → ℝ := fun k ↦ ∏ j ∈ range k, ((j : ℝ) + 1) / (b + j + 1)
    (∀ k, f (k + 1) = f k * (1 - b / (b + 1 + k))) ∧ (∀ k, 0 < f k) ∧
    (∀ k, f (k + 1) ≤ f k) ∧ (∀ k, f (k + 1) ^ 2 ≤ f k * f (k + 2)) ∧
    ∀ {R c : ℝ}, 0 ≤ R → 0 < c →
      ∀ n, giveUpValue R c f n ≤ giveUpValue R c f ⌈b * R / c - b - 1⌉₊ := by
  intro f
  have hden : ∀ k : ℕ, 0 < b + 1 + k := fun k ↦ by positivity
  have hstep : ∀ k, f (k + 1) = f k * (1 - b / (b + 1 + k)) := fun k ↦ by
    simp only [f, prod_range_succ]
    congr 1
    field_simp [(hden k).ne']
    ring
  have hpos : ∀ k, 0 < f k := fun k ↦ prod_pos fun j _ ↦ by positivity
  have hr0 : ∀ k : ℕ, 0 ≤ 1 - b / (b + 1 + k) := fun k ↦ by
    rw [sub_nonneg, div_le_one (hden k)]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hr1 : ∀ k : ℕ, 1 - b / (b + 1 + k) ≤ 1 := fun k ↦ by
    have := div_pos hb (hden k); linarith
  have hanti : ∀ k, f (k + 1) ≤ f k := fun k ↦ by
    rw [hstep]; exact mul_le_of_le_one_right (hpos k).le (hr1 k)
  have hrmono : ∀ k : ℕ, 1 - b / (b + 1 + k) ≤ 1 - b / (b + 1 + (k + 1 : ℕ)) := fun k ↦ by
    have := hden k
    gcongr
    linarith
  have hlc : ∀ k, f (k + 1) ^ 2 ≤ f k * f (k + 2) := fun k ↦ by
    rw [hstep (k + 1), hstep k]
    have h0 := (hpos k).le
    have := mul_le_mul_of_nonneg_left (hrmono k) (mul_nonneg (mul_nonneg h0 h0) (hr0 k))
    nlinarith
  refine ⟨hstep, hpos, hanti, hlc, fun {R c} hR hc n ↦ ?_⟩
  obtain ⟨-, hopt, -⟩ := stop_at_first_unprofitable_attempt (fun k ↦ (hpos k).le) hanti hlc hR c
  -- The gain of the attempt after `k` failures is `f k (R b/(b + 1 + k) - c)`.
  have hgain : ∀ k, R * (f k - f (k + 1)) - c * f k = f k * (R * b / (b + 1 + k) - c) := by
    intro k; rw [hstep]; ring
  refine hopt _ (fun k hk ↦ ?_) ?_ n
  · beta_reduce
    rw [hgain]
    refine mul_nonneg (hpos k).le (sub_nonneg.2 ?_)
    have hk' : (k : ℝ) < b * R / c - b - 1 := Nat.lt_ceil.1 hk
    rw [le_div_iff₀ (hden k)]
    have : c * (b + 1 + k) < b * R := by
      have := (lt_div_iff₀ hc).1 (by linarith : (b + 1 + k : ℝ) < b * R / c)
      linarith
    linarith
  · beta_reduce
    rw [hgain]
    refine mul_nonpos_of_nonneg_of_nonpos (hpos _).le (sub_nonpos.2 ?_)
    have hm := Nat.le_ceil (b * R / c - b - 1)
    rw [div_le_iff₀ (hden _)]
    have : b * R / c ≤ b + 1 + ⌈b * R / c - b - 1⌉₊ := by linarith
    have := (div_le_iff₀ hc).1 this
    linarith

end Cslib.MachineLearning.VerifiableRewards.WhenToGiveUp
