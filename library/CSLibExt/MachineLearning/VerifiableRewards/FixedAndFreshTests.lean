/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.KLRegularizedOptimalPolicy
public import MathlibExt.Probability.FiniteProbability
import CSLibExt.MachineLearning.VerifiableRewards.BinaryRewardTilt

/-!
# Rewards from fixed tests and from fresh tests under a KL penalty

A program is rewarded when it passes tests, and a policy is tuned with this reward and a KL penalty
$\beta$ towards a reference $\mu$: the tuned policy is $\pi^\beta(y) \propto \mu(y) e^{r(y)/\beta}$.
A test is passed by every correct program, and a random test exposes the program $y$ (the program
fails it) with probability $e(y)$, which is $0$ for the correct programs. If the tests do not
change, the wrong programs that pass them are rewarded like the correct ones. What changes if new
random tests are drawn at each evaluation of the reward? Let $C$ be the set of correct programs.

* **Fixed tests: a ceiling.** With the reward $1$ on the set $S \supseteq C$ of the programs that
  pass fixed tests, tuning keeps the share of the correct programs in $S$: $\pi^\beta(C)\mu(S) =
  \pi^\beta(S)\mu(C)$ for every $\beta$. As $\beta$ decreases to $0$, the probability of a correct
  program tends to $\mu(C)/\mu(S)$, and it stays below this ceiling when $\mu(C) > 0$ and $\mu(S) <
  1$. When $\mu(C) > 0$, the ceiling is below $1$ exactly when some wrong program of positive
  reference probability passes.
* **Fresh tests: no ceiling.** With $n$ independent fresh tests at each evaluation, the mean reward
  of $y$ is $(1 - e(y))^n$. When $\mu(C) > 0$ and every wrong program of positive reference
  probability has $\varepsilon \le e(y) \le 1$, the wrong programs receive at most
  $\frac{1 - \mu(C)}{\mu(C)} e^{-(1 - (1 - \varepsilon)^n)/\beta}$ for $\beta > 0$; for $n \ge 1$
  and $e(y) > 0$ on these programs, the probability of a correct program tends to $1$ as $\beta$
  decreases to $0$.
* **Fixed tests drawn at random once.** If the set of passing programs is random, contains the
  correct ones almost surely, and each program $y$ passes with probability $q(y)$, the mean ceiling
  $\mathbb{E}[\mu(C)/\mu(S)]$ is the limit of the mean probability of a correct program, and it is
  at least $\mu(C)/(\mu(C) + \sum_{y \notin C} \mu(y) q(y))$.

Under optimization pressure the tuned policy finds the programs that pass the known tests, while new
tests at each evaluation keep the reward informative. The results concern the limit of a vanishing
penalty. Nothing is claimed about a fixed penalty, about rewards estimated from single samples or
about wrong tests.

## Main statements

* `mass_optimalPolicy_fixedTestsReward`: fixed tests, a ceiling.
* `mass_optimalPolicy_freshTestsReward`: fresh tests, no ceiling.
* `mass_optimalPolicy_randomFixedTests`: fixed tests drawn at random once.

## Proof

With fixed tests every program of $S$ is multiplied by the same factor $e^{1/\beta}$, so the ratios
inside $S$ do not change, and the mass of $S$ tends to $1$ when $\mu(S) > 0$. With fresh tests the
correct programs have the reward $1$ and every wrong program of positive reference probability a
reward at most $(1 - \varepsilon)^n$, so the normalizing sum is at least $\mu(C) e^{1/\beta}$ and
the wrong programs keep at most a factor $e^{-(1 - (1 - \varepsilon)^n)/\beta}$. For random fixed
tests, the mean of $\mu(S \setminus C)$ is $\sum_{y \notin C} \mu(y) q(y)$, and the tangent of the
convex function $s \mapsto \mu(C)/(\mu(C) + s)$ at this mean gives Jensen's inequality.

## References

* L. Gao, J. Schulman and J. Hilton, *Scaling Laws for Reward Model Overoptimization*, ICML 2023
  (not read; unverified).
-/

@[expose] public section

open Finset Filter Topology
open Cslib.MachineLearning.KLRegularizedReward

namespace Cslib.MachineLearning.VerifiableRewards

variable {X Y : Type*} [Fintype Y] [DecidableEq Y]

/-- **Probability of a set of programs.** For a probability law $p$ on a finite set of programs and
a set $A$ of programs, $p(A) = \sum_{y \in A} p(y)$, as a real number.

Source: introduced here as notation. -/
noncomputable def mass (p : PMF Y) (A : Finset Y) : ℝ := ∑ y ∈ A, (p y).toReal

/-- **Reward of fixed tests.** For a set $S$ of programs, those that pass fixed tests, the reward of
a program $y$ written for a prompt $x$ is $1$ if $y \in S$ and $0$ otherwise.

Source: introduced here as notation. -/
def fixedTestsReward (S : Finset Y) : X × Y → ℝ := fun q ↦ if q.2 ∈ S then 1 else 0

/-- **Mean reward of fresh tests.** For real numbers $e(y)$, the probability that a random test
exposes the program $y$, and $n \ge 0$, the reward of a program $y$ written for a prompt $x$ is
$(1 - e(y))^n$: the probability that $y$ passes $n$ independent tests when $0 \le e(y) \le 1$.

Source: introduced here as notation. -/
def freshTestsReward (e : Y → ℝ) (n : ℕ) : X × Y → ℝ := fun q ↦ (1 - e q.2) ^ n

/-! ### Masses -/

omit [Fintype Y] [DecidableEq Y] in
-- Masses are nonnegative.
private theorem mass_nonneg (p : PMF Y) (A : Finset Y) : 0 ≤ mass p A :=
  Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg

omit [DecidableEq Y] in
-- The mass of all the programs is `1`.
private theorem mass_univ (p : PMF Y) : mass p univ = 1 :=
  MathlibExt.Probability.FiniteProbability.sum_toReal_eq_one p

-- The masses of a set and of its complement add up to `1`.
private theorem mass_add_mass_compl (p : PMF Y) (A : Finset Y) : mass p A + mass p Aᶜ = 1 := by
  rw [← mass_univ p, mass, mass, mass, ← Finset.sum_union disjoint_compl_right, union_compl]

omit [Fintype Y] in
-- The mass of a set is the mass of a subset plus the mass of the difference.
private theorem mass_of_subset (p : PMF Y) {A B : Finset Y} (h : A ⊆ B) :
    mass p B = mass p A + mass p (B \ A) := by
  rw [mass, mass, mass, ← Finset.sum_sdiff h, add_comm]

omit [Fintype Y] [DecidableEq Y] in
-- A set of mass at most `1`.
private theorem mass_le_one [Finite Y] (p : PMF Y) (A : Finset Y) : mass p A ≤ 1 := by
  classical
  have := Fintype.ofFinite Y
  linarith [mass_add_mass_compl p A, mass_nonneg p Aᶜ]

/-! ### Fixed tests -/

-- The mass that the tuned policy gives to a set of programs that pass the fixed tests.
private theorem mass_optimalPolicy_fixed (πref : X → PMF Y) (x : X) (β : ℝ) {S A : Finset Y}
    (hAS : A ⊆ S) :
    mass (optimalPolicy (fixedTestsReward S) πref β x) A =
      mass (πref x) A / (mass (πref x) S + mass (πref x) Sᶜ * Real.exp (-1 / β)) := by
  have hZ : partitionFunction (fixedTestsReward S) πref β x =
      Real.exp (1 / β) * (mass (πref x) S + mass (πref x) Sᶜ * Real.exp (-1 / β)) := by
    have hsplit := (Finset.sum_add_sum_compl S fun y ↦
      (πref x y).toReal * Real.exp (fixedTestsReward S (x, y) / β))
    rw [partitionFunction, ← hsplit]
    have h1 : ∑ y ∈ S, (πref x y).toReal * Real.exp (fixedTestsReward S (x, y) / β) =
        Real.exp (1 / β) * mass (πref x) S := by
      rw [mass, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y hy ↦ ?_
      simp only [fixedTestsReward, hy, ↓reduceIte]
      ring
    have h2 : ∑ y ∈ Sᶜ, (πref x y).toReal * Real.exp (fixedTestsReward S (x, y) / β) =
        mass (πref x) Sᶜ := by
      rw [mass]
      refine Finset.sum_congr rfl fun y hy ↦ ?_
      have : y ∉ S := Finset.mem_compl.1 hy
      simp [fixedTestsReward, this]
    rw [h1, h2, mul_add, ← mul_assoc, mul_comm (Real.exp (1 / β)) (mass (πref x) Sᶜ), mul_assoc,
      ← Real.exp_add]
    rw [show 1 / β + -1 / β = 0 by ring, Real.exp_zero, mul_one]
  have hpos : 0 < Real.exp (1 / β) := Real.exp_pos _
  rw [mass, mass, Finset.sum_div]
  refine Finset.sum_congr rfl fun y hy ↦ ?_
  rw [optimalPolicy_toReal, hZ]
  simp only [fixedTestsReward, hAS hy, ↓reduceIte]
  field_simp

omit [Fintype Y] in
-- The reference conditioned on the programs that pass fixed tests, as real masses.
private theorem toReal_filter_fixedTests [Finite Y] (μ : PMF Y) (x : X) (S : Finset Y)
    (h : ∃ y ∈ {y | fixedTestsReward S (x, y) = 1}, y ∈ μ.support) (y : Y) :
    ((μ.filter {y | fixedTestsReward S (x, y) = 1} h) y).toReal =
      if y ∈ S then (μ y).toReal / mass μ S else 0 := by
  have := Fintype.ofFinite Y
  have hset : {y | fixedTestsReward (X := X) S (x, y) = 1} = (S : Set Y) := by
    ext z
    simp [fixedTestsReward]
  have hsum : (∑' a, ({y | fixedTestsReward S (x, y) = 1} : Set Y).indicator μ a).toReal =
      mass μ S := by
    rw [hset, tsum_fintype, Finset.sum_indicator_subset _ (subset_univ S),
      ENNReal.toReal_sum fun a _ ↦ PMF.apply_ne_top μ a, mass]
  rw [PMF.filter_apply, ENNReal.toReal_mul, ENNReal.toReal_inv, hsum]
  by_cases hy : y ∈ S
  · have : y ∈ ({y | fixedTestsReward S (x, y) = 1} : Set Y) := by simp [hset, hy]
    simp [Set.indicator_of_mem this, hy, div_eq_mul_inv]
  · have : y ∉ ({y | fixedTestsReward S (x, y) = 1} : Set Y) := by simp [hset, hy]
    simp [Set.indicator_of_notMem this, hy]

omit [Fintype Y] in
-- A set of positive reference mass contains a program of the support.
private theorem exists_mem_support_of_mass_pos (μ : PMF Y) (x : X) {S : Finset Y}
    (hS : 0 < mass μ S) : ∃ y ∈ {y | fixedTestsReward S (x, y) = 1}, y ∈ μ.support := by
  obtain ⟨y, hy, hy0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hS.ne'
  refine ⟨y, by simp [fixedTestsReward, hy], ?_⟩
  rw [PMF.mem_support_iff]
  exact fun h ↦ hy0 (by simp [h])

-- The denominator of the masses under fixed tests is positive.
private theorem denom_pos (μ : PMF Y) (S : Finset Y) (β : ℝ) :
    0 < mass μ S + mass μ Sᶜ * Real.exp (-1 / β) := by
  have h := mass_add_mass_compl μ S
  have h1 := mass_nonneg μ S
  have h2 := mass_nonneg μ Sᶜ
  have he := Real.exp_pos (-1 / β)
  rcases eq_or_lt_of_le h1 with h3 | h3
  · have : 0 < mass μ Sᶜ := by linarith
    rw [← h3, zero_add]
    positivity
  · positivity

-- As `β` decreases to `0`, `exp (-c / β)` tends to `0` for `c > 0`.
private theorem tendsto_exp_neg_div {c : ℝ} (hc : 0 < c) :
    Tendsto (fun β : ℝ ↦ Real.exp (-c / β)) (𝓝[>] 0) (𝓝 0) := by
  have h1 : Tendsto (fun β : ℝ ↦ c * β⁻¹) (𝓝[>] 0) atTop :=
    tendsto_inv_nhdsGT_zero.const_mul_atTop hc
  have h2 : Tendsto (fun β : ℝ ↦ -c / β) (𝓝[>] 0) atBot := by
    refine (tendsto_neg_atTop_atBot.comp h1).congr fun β ↦ ?_
    simp only [Function.comp, div_eq_mul_inv, neg_mul]
  exact Real.tendsto_exp_atBot.comp h2

-- The tangent inequality of `s ↦ a / (a + s)` at `m`, for `a > 0`, `s ≥ 0` and `m ≥ 0`.
private theorem div_add_tangent {a s m : ℝ} (ha : 0 < a) (hs : 0 ≤ s) (hm : 0 ≤ m) :
    a / (a + m) - a * (s - m) / (a + m) ^ 2 ≤ a / (a + s) := by
  have key : a / (a + s) - (a / (a + m) - a * (s - m) / (a + m) ^ 2) =
      a * (s - m) ^ 2 / ((a + s) * (a + m) ^ 2) := by
    field_simp
    ring
  have : 0 ≤ a * (s - m) ^ 2 / ((a + s) * (a + m) ^ 2) := by positivity
  linarith

/-! ### The theorems -/

/-- **With the reward $1$ on a fixed set $S$ of programs that contains the set $C$ of correct ones,
tuning keeps their share of $S$: the probability of a correct program times $\mu(S)$ is $\mu(C)$
times that of $S$ for every $\beta$, it tends to $\mu(C)/\mu(S)$ as $\beta$ decreases to $0$, and it
stays below this share when $\mu(C) > 0$ and $\mu(S) < 1$; when $\mu(C) > 0$, the share is below $1$
if and only if $\mu(S \setminus C) > 0$.** Let $Y$ be a finite set of programs written for a prompt
$x$, $\mu$ the reference probability on $Y$ at $x$, and $C \subseteq Y$ the set of correct programs;
write $\mu(A)$ for the probability of a set $A$ of programs. For a reward $r$ on the programs and a
real $\beta$, the policy tuned with the KL penalty $\beta$ is $\pi^\beta(y) = \mu(y) e^{r(y)/\beta}
/ \sum_{y'} \mu(y') e^{r(y')/\beta}$, with $t/0 = 0$, so that $\beta = 0$ gives the reference;
$\pi^\beta(A)$ is the probability of $A$, and $t/0 = 0$ also in $\mu(C)/\mu(S)$. Let $S \supseteq C$
be the set of the programs that pass fixed tests and let the reward be $1$ on $S$ and $0$ elsewhere.
Then:

1. $\pi^\beta(C)\, \mu(S) = \pi^\beta(S)\, \mu(C)$ for every real $\beta$;
2. $\pi^\beta(C)$ tends to $\mu(C)/\mu(S)$ as $\beta$ decreases to $0$;
3. if $\mu(C) > 0$ and $\mu(S) < 1$, then $\pi^\beta(C) < \mu(C)/\mu(S)$ for every real $\beta$;
4. if $\mu(C) > 0$, then $\mu(C)/\mu(S) < 1$ exactly when $\mu(S \setminus C) > 0$.

Source: derived here, items 1 and 2 by summing over the correct programs the theorems
`filter_optimalPolicy` and `tendsto_optimalPolicy_nhdsGT_zero`: on a set where the reward is
constant, the tuned law conditioned on the set is the reference conditioned on it; for a reward with
the values $0$ and $1$, the tuned law tends, as $\beta$ decreases to $0$, to the reference
conditioned on the reward $1$. The overoptimization of a reward that only approximates the intended
one is the subject of L. Gao, J. Schulman and J. Hilton, *Scaling Laws for Reward Model
Overoptimization*, ICML 2023 (not read; unverified). -/
theorem mass_optimalPolicy_fixedTestsReward (πref : X → PMF Y) (x : X) {C S : Finset Y}
    (hCS : C ⊆ S) :
    (∀ β, mass (optimalPolicy (fixedTestsReward S) πref β x) C * mass (πref x) S =
      mass (optimalPolicy (fixedTestsReward S) πref β x) S * mass (πref x) C) ∧
    Tendsto (fun β ↦ mass (optimalPolicy (fixedTestsReward S) πref β x) C) (𝓝[>] 0)
      (𝓝 (mass (πref x) C / mass (πref x) S)) ∧
    (0 < mass (πref x) C → mass (πref x) S < 1 → ∀ β,
      mass (optimalPolicy (fixedTestsReward S) πref β x) C < mass (πref x) C / mass (πref x) S) ∧
    (0 < mass (πref x) C →
      (mass (πref x) C / mass (πref x) S < 1 ↔ 0 < mass (πref x) (S \ C))) := by
  set μ := πref x with hμ
  have hsplit := mass_of_subset μ hCS
  have hC0 := mass_nonneg μ C
  have hSC0 := mass_nonneg μ (S \ C)
  refine ⟨fun β ↦ ?_, ?_, fun hC hS β ↦ ?_, fun hC ↦ ?_⟩
  · -- the tuned law conditioned on `S` is the reference conditioned on `S`
    rcases eq_or_lt_of_le (mass_nonneg μ S) with h0 | h0
    · have hC : mass μ C = 0 := by linarith
      rw [← h0, hC]
      ring
    have hsupp := exists_mem_support_of_mass_pos μ x h0
    have hfil := filter_optimalPolicy (fixedTestsReward S) πref β x (c := 1) (fun _ hy ↦ hy) hsupp
    have hy : ∀ y ∈ S, (optimalPolicy (fixedTestsReward S) πref β x y).toReal /
        mass (optimalPolicy (fixedTestsReward S) πref β x) S = (μ y).toReal / mass μ S := by
      intro y hyS
      have := congrArg (fun p : PMF Y ↦ (p y).toReal) hfil
      simp only [toReal_filter_fixedTests, hyS, ↓reduceIte] at this
      exact this
    have hπS : mass (optimalPolicy (fixedTestsReward S) πref β x) S ≠ 0 := by
      intro hzero
      have h1 : ∑ y ∈ S, (μ y).toReal / mass μ S = 1 := by
        rw [← Finset.sum_div]
        exact div_self h0.ne'
      rw [← Finset.sum_congr rfl hy] at h1
      simp [hzero] at h1
    have hCdiv : mass (optimalPolicy (fixedTestsReward S) πref β x) C /
        mass (optimalPolicy (fixedTestsReward S) πref β x) S = mass μ C / mass μ S := by
      simp only [mass]
      rw [Finset.sum_div, Finset.sum_div]
      exact Finset.sum_congr rfl fun y hyC ↦ hy y (hCS hyC)
    field_simp at hCdiv
    linarith
  · -- the limit of the tuned law, summed over the correct programs
    rcases eq_or_lt_of_le (mass_nonneg μ S) with h0 | h0
    · have hfun : (fun β ↦ mass (optimalPolicy (fixedTestsReward S) πref β x) C) =
          fun β ↦ mass μ C / (mass μ S + mass μ Sᶜ * Real.exp (-1 / β)) :=
        funext fun β ↦ mass_optimalPolicy_fixed πref x β hCS
      have hC : mass μ C = 0 := by linarith
      rw [hfun]
      simp [hC]
    have hsupp := exists_mem_support_of_mass_pos μ x h0
    have hr : ∀ z : X × Y, fixedTestsReward S z = 0 ∨ fixedTestsReward S z = 1 := fun z ↦ by
      by_cases h : z.2 ∈ S <;> simp [fixedTestsReward, h]
    have hlim := tendsto_finsetSum C fun y _ ↦ tendsto_optimalPolicy_nhdsGT_zero hr πref x hsupp y
    have hval : ∑ y ∈ C, ((μ.filter {y | fixedTestsReward S (x, y) = 1} hsupp) y).toReal =
        mass μ C / mass μ S := by
      rw [mass, Finset.sum_div]
      exact Finset.sum_congr rfl fun y hyC ↦ by
        simp only [toReal_filter_fixedTests, hCS hyC, ↓reduceIte]
    rw [hval] at hlim
    exact hlim
  · rw [mass_optimalPolicy_fixed πref x β hCS]
    have hSpos : 0 < mass μ S := by linarith
    have hcompl : 0 < mass μ Sᶜ := by linarith [mass_add_mass_compl μ S]
    have he := Real.exp_pos (-1 / β)
    exact div_lt_div_of_pos_left hC hSpos (by linarith [mul_pos hcompl he])
  · have hSpos : 0 < mass μ S := by linarith
    rw [div_lt_one hSpos]
    constructor <;> intro h <;> linarith

/-- **With the mean reward $(1 - e(y))^n$ of $n$ fresh tests, where $e(y)$ is $0$ for correct
programs, a tuned policy with $\beta > 0$ gives the wrong programs at most
$\frac{1 - \mu(C)}{\mu(C)} e^{-(1 - (1 - \varepsilon)^n)/\beta}$ when $\mu(C) > 0$ and every wrong
program of positive reference probability has $\varepsilon \le e(y) \le 1$, and for $n \ge 1$ and
$e(y) > 0$ for these the probability of a correct program tends to $1$ as $\beta$ decreases to
$0$.** Let $Y$ be a finite set of programs written for a prompt $x$, $\mu$ the reference
probability on $Y$ at $x$, and $C \subseteq Y$ the set of correct programs; write $\mu(A)$ for the
probability of a set $A$ of programs. For a reward $r$ on the programs and a real $\beta$, the
policy tuned with the KL penalty $\beta$ is
$\pi^\beta(y) = \mu(y) e^{r(y)/\beta} / \sum_{y'} \mu(y') e^{r(y')/\beta}$, with $t/0 = 0$, so that
$\beta = 0$ gives the reference; $\pi^\beta(A)$ is the probability of $A$. A random test exposes
the program $y$ with probability $e(y)$, with $e(y) = 0$ for $y \in C$; at each evaluation $n$
independent fresh tests are drawn, and the reward of $y$ is its mean, $(1 - e(y))^n$, the
probability that $y$ passes them. Let $\mu(C) > 0$. Then:

1. for every $\beta > 0$ and every $\varepsilon$ such that $\varepsilon \le e(y) \le 1$ for every
   wrong program $y$ with $\mu(y) > 0$, the probability of the wrong programs is at most
   $\frac{1 - \mu(C)}{\mu(C)} e^{-(1 - (1 - \varepsilon)^n)/\beta}$;
2. if $n \ge 1$ and $0 < e(y) \le 1$ for every wrong program $y$ with $\mu(y) > 0$, then
   $\pi^\beta(C)$ tends to $1$ as $\beta$ decreases to $0$.

Source: derived here. -/
theorem mass_optimalPolicy_freshTestsReward (πref : X → PMF Y) (x : X) {C : Finset Y}
    (e : Y → ℝ) (n : ℕ) (hμC : 0 < mass (πref x) C) (hC : ∀ y ∈ C, e y = 0) :
    (∀ β : ℝ, 0 < β → ∀ ε : ℝ, (∀ y ∉ C, πref x y ≠ 0 → ε ≤ e y ∧ e y ≤ 1) →
      mass (optimalPolicy (freshTestsReward e n) πref β x) Cᶜ ≤
        (1 - mass (πref x) C) / mass (πref x) C * Real.exp (-(1 - (1 - ε) ^ n) / β)) ∧
    (1 ≤ n → (∀ y ∉ C, πref x y ≠ 0 → 0 < e y ∧ e y ≤ 1) →
      Tendsto (fun β ↦ mass (optimalPolicy (freshTestsReward e n) πref β x) C) (𝓝[>] 0)
        (𝓝 1)) := by
  have hbound : ∀ β : ℝ, 0 < β → ∀ ε : ℝ, (∀ y ∉ C, πref x y ≠ 0 → ε ≤ e y ∧ e y ≤ 1) →
      mass (optimalPolicy (freshTestsReward e n) πref β x) Cᶜ ≤
        (1 - mass (πref x) C) / mass (πref x) C * Real.exp (-(1 - (1 - ε) ^ n) / β) := by
    intro β hβ ε hε
    set Z := partitionFunction (freshTestsReward e n) πref β x with hZdef
    have hZpos : 0 < Z := partitionFunction_pos _ _ _ _
    -- the correct programs alone give `Z ≥ μ(C) e^{1/β}`
    have hZ : mass (πref x) C * Real.exp (1 / β) ≤ Z := by
      have hsplit := (Finset.sum_add_sum_compl C fun y ↦
        (πref x y).toReal * Real.exp (freshTestsReward e n (x, y) / β))
      rw [hZdef, partitionFunction, ← hsplit]
      have h1 : ∑ y ∈ C, (πref x y).toReal * Real.exp (freshTestsReward e n (x, y) / β) =
          mass (πref x) C * Real.exp (1 / β) := by
        rw [mass, Finset.sum_mul]
        refine Finset.sum_congr rfl fun y hy ↦ ?_
        simp [freshTestsReward, hC y hy]
      have h2 : 0 ≤ ∑ y ∈ Cᶜ, (πref x y).toReal * Real.exp (freshTestsReward e n (x, y) / β) :=
        Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le
      linarith
    -- the wrong programs have reward at most `(1 - ε)^n`
    have hnum : mass (optimalPolicy (freshTestsReward e n) πref β x) Cᶜ ≤
        mass (πref x) Cᶜ * Real.exp ((1 - ε) ^ n / β) / Z := by
      rw [mass, mass, Finset.sum_mul, Finset.sum_div]
      refine Finset.sum_le_sum fun y hy ↦ ?_
      rw [optimalPolicy_toReal]
      by_cases h0 : πref x y = 0
      · simp [h0]
      · obtain ⟨h1, h2⟩ := hε y (Finset.mem_compl.1 hy) h0
        refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg)
          hZpos.le
        refine Real.exp_le_exp.2 (div_le_div_of_nonneg_right ?_ hβ.le)
        exact pow_le_pow_left₀ (by linarith) (by linarith) n
    have hcompl : mass (πref x) Cᶜ = 1 - mass (πref x) C := by
      linarith [mass_add_mass_compl (πref x) C]
    refine hnum.trans ?_
    rw [hcompl]
    have h1C : 0 ≤ 1 - mass (πref x) C := by linarith [mass_le_one (πref x) C]
    calc (1 - mass (πref x) C) * Real.exp ((1 - ε) ^ n / β) / Z
        ≤ (1 - mass (πref x) C) * Real.exp ((1 - ε) ^ n / β) /
            (mass (πref x) C * Real.exp (1 / β)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hZ
      _ = (1 - mass (πref x) C) / mass (πref x) C * Real.exp (-(1 - (1 - ε) ^ n) / β) := by
          rw [show -(1 - (1 - ε) ^ n) / β = (1 - ε) ^ n / β - 1 / β by ring, Real.exp_sub]
          field_simp
  refine ⟨hbound, fun hn he ↦ ?_⟩
  -- a uniform lower bound `ε` for the exposure of the charged wrong programs
  obtain ⟨ε, hε0, hε1, hε⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧
      ∀ y ∉ C, πref x y ≠ 0 → ε ≤ e y ∧ e y ≤ 1 := by
    set W := univ.filter fun y ↦ y ∉ C ∧ πref x y ≠ 0 with hW
    by_cases hWne : W.Nonempty
    · obtain ⟨y₀, hy₀, hmin⟩ := W.exists_min_image e hWne
      have hy₀' := (Finset.mem_filter.1 hy₀).2
      refine ⟨e y₀, (he y₀ hy₀'.1 hy₀'.2).1, (he y₀ hy₀'.1 hy₀'.2).2, fun y hy h0 ↦
        ⟨hmin y (Finset.mem_filter.2 ⟨mem_univ y, hy, h0⟩), (he y hy h0).2⟩⟩
    · refine ⟨1, one_pos, le_rfl, fun y hy h0 ↦ absurd ⟨y, ?_⟩ hWne⟩
      exact Finset.mem_filter.2 ⟨mem_univ y, hy, h0⟩
  have hc : 0 < 1 - (1 - ε) ^ n := by
    have : (1 - ε) ^ n < 1 := pow_lt_one₀ (by linarith) (by linarith) (by omega)
    linarith
  -- the wrong programs lose all their mass
  have hwrong : Tendsto (fun β ↦ mass (optimalPolicy (freshTestsReward e n) πref β x) Cᶜ)
      (𝓝[>] 0) (𝓝 0) := by
    have hup := (tendsto_exp_neg_div hc).const_mul ((1 - mass (πref x) C) / mass (πref x) C)
    rw [mul_zero] at hup
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
      (Eventually.of_forall fun β ↦ mass_nonneg _ _) ?_
    filter_upwards [self_mem_nhdsWithin] with β hβ
    exact hbound β hβ ε hε
  have hfun : (fun β ↦ mass (optimalPolicy (freshTestsReward e n) πref β x) C) =
      fun β ↦ 1 - mass (optimalPolicy (freshTestsReward e n) πref β x) Cᶜ :=
    funext fun β ↦ by
      linarith [mass_add_mass_compl (optimalPolicy (freshTestsReward e n) πref β x) C]
  rw [hfun]
  simpa using hwrong.const_sub 1

/-- **For a random set of passing programs that contains the correct ones almost surely, drawn once,
the mean reference probability of the wrong programs that pass is $\sum_{y \notin C} \mu(y) q(y)$,
with $q(y)$ the probability that $y$ passes, the mean probability of a correct program tends to the
mean ceiling $\mathbb E[\mu(C)/\mu(S)]$ as $\beta$ decreases to $0$, and when $\mu(C) > 0$ this mean
ceiling is at least $\mu(C)/(\mu(C) + \sum_{y \notin C} \mu(y) q(y))$, and at least $1 - \eta$ when
every $q(y) \le \eta\mu(C)$ with $\eta \ge 0$.** Let $Y$ be a finite set of programs written for a
prompt $x$, $\mu$ the reference probability on $Y$ at $x$, and $C \subseteq Y$ the set of correct
programs; write $\mu(A)$ for the probability of a set $A$ of programs. For a reward $r$ on the
programs and a real $\beta$, the policy tuned with the KL penalty $\beta$ is $\pi^\beta(y) = \mu(y)
e^{r(y)/\beta} / \sum_{y'} \mu(y') e^{r(y')/\beta}$, with $t/0 = 0$, so that $\beta = 0$ gives the
reference; $\pi^\beta(A)$ is the probability of $A$, and $t/0 = 0$ also in $\mu(C)/\mu(S)$. Let the
set $S$ of the programs that pass fixed tests, drawn once, be random with any law, such that $C
\subseteq S$ for every set of positive probability, and let $q(y)$ be the probability that $y \in
S$. With the reward $1$ on $S$ and $0$ elsewhere, write $\pi^\beta_S$ for the tuned policy. Then:

1. $\mathbb{E}[\mu(S \setminus C)] = \sum_{y \notin C} \mu(y) q(y)$;
2. $\mathbb{E}[\pi^\beta_S(C)]$ tends to $\mathbb{E}[\mu(C)/\mu(S)]$ as $\beta$ decreases to $0$;
3. if $\mu(C) > 0$, then
   $\mathbb{E}[\mu(C)/\mu(S)] \ge \mu(C)/(\mu(C) + \sum_{y \notin C} \mu(y) q(y))$;
4. if $\mu(C) > 0$, $\eta \ge 0$ and $q(y) \le \eta \mu(C)$ for every wrong program $y$, then
   $\mathbb{E}[\mu(C)/\mu(S)] \ge 1 - \eta$.

Source: derived here. -/
theorem mass_optimalPolicy_randomFixedTests (πref : X → PMF Y) (x : X) {C : Finset Y}
    (ν : PMF (Finset Y)) (hsupp : ∀ S, ν S ≠ 0 → C ⊆ S) (q : Y → ℝ)
    (hq : ∀ y, ∑ S, (ν S).toReal * (if y ∈ S then 1 else 0) = q y) :
    (∑ S, (ν S).toReal * mass (πref x) (S \ C) = ∑ y ∈ Cᶜ, (πref x y).toReal * q y) ∧
    Tendsto (fun β ↦ ∑ S, (ν S).toReal * mass (optimalPolicy (fixedTestsReward S) πref β x) C)
      (𝓝[>] 0) (𝓝 (∑ S, (ν S).toReal * (mass (πref x) C / mass (πref x) S))) ∧
    (0 < mass (πref x) C →
      mass (πref x) C / (mass (πref x) C + ∑ y ∈ Cᶜ, (πref x y).toReal * q y) ≤
        ∑ S, (ν S).toReal * (mass (πref x) C / mass (πref x) S)) ∧
    (0 < mass (πref x) C → ∀ η : ℝ, 0 ≤ η → (∀ y ∉ C, q y ≤ η * mass (πref x) C) →
      1 - η ≤ ∑ S, (ν S).toReal * (mass (πref x) C / mass (πref x) S)) := by
  set a := mass (πref x) C with ha
  set m := ∑ y ∈ Cᶜ, (πref x y).toReal * q y with hm
  have hν1 : ∑ S, (ν S).toReal = 1 := MathlibExt.Probability.FiniteProbability.sum_toReal_eq_one ν
  have hq0 : ∀ y, 0 ≤ q y := fun y ↦ by
    rw [← hq y]
    exact Finset.sum_nonneg fun S _ ↦ mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> norm_num)
  have hm0 : 0 ≤ m := Finset.sum_nonneg fun y _ ↦ mul_nonneg ENNReal.toReal_nonneg (hq0 y)
  -- the mean mass of the wrong programs that pass
  have hmean : ∑ S, (ν S).toReal * mass (πref x) (S \ C) = m := by
    have hdiff : ∀ S : Finset Y, mass (πref x) (S \ C) =
        ∑ y ∈ Cᶜ, (πref x y).toReal * (if y ∈ S then 1 else 0) := by
      intro S
      have hS : S \ C = Cᶜ.filter (· ∈ S) := by
        ext y
        simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_compl]
        tauto
      rw [mass, hS, Finset.sum_filter]
      exact Finset.sum_congr rfl fun y _ ↦ by split_ifs <;> simp
    simp only [hdiff, Finset.mul_sum]
    rw [Finset.sum_comm, hm]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [← hq y, Finset.mul_sum]
    exact Finset.sum_congr rfl fun S _ ↦ by ring
  -- Jensen's inequality, through the tangent at the mean
  have hjensen : 0 < a → a / (a + m) ≤ ∑ S, (ν S).toReal * (a / mass (πref x) S) := by
    intro haC
    calc a / (a + m)
        = ∑ S, (ν S).toReal * (a / (a + m) - a * (mass (πref x) (S \ C) - m) / (a + m) ^ 2) := by
          have hterm : ∀ S : Finset Y,
              (ν S).toReal * (a / (a + m) - a * (mass (πref x) (S \ C) - m) / (a + m) ^ 2) =
                a / (a + m) * (ν S).toReal -
                  a / (a + m) ^ 2 * ((ν S).toReal * mass (πref x) (S \ C)) +
                    a / (a + m) ^ 2 * m * (ν S).toReal := fun S ↦ by ring
          simp only [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
          rw [hmean, hν1]
          ring
      _ ≤ ∑ S, (ν S).toReal * (a / mass (πref x) S) := by
          refine Finset.sum_le_sum fun S _ ↦ ?_
          by_cases hS : ν S = 0
          · simp [hS]
          · refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
            rw [mass_of_subset (πref x) (hsupp S hS)]
            exact div_add_tangent haC (mass_nonneg _ _) hm0
  refine ⟨hmean, ?_, hjensen, fun haC η hη hqt ↦ ?_⟩
  · refine tendsto_finsetSum _ fun S _ ↦ ?_
    by_cases hS : ν S = 0
    · simp [hS]
    · exact ((mass_optimalPolicy_fixedTestsReward πref x (hsupp S hS)).2.1).const_mul _
  · refine le_trans ?_ (hjensen haC)
    -- the mean mass of the wrong programs that pass is at most `η a`
    have hmt : m ≤ η * a := by
      have h1 : m ≤ η * a * mass (πref x) Cᶜ := by
        rw [hm, mass, Finset.mul_sum]
        refine Finset.sum_le_sum fun y hy ↦ ?_
        rw [mul_comm (η * a)]
        exact mul_le_mul_of_nonneg_left (hqt y (Finset.mem_compl.1 hy)) ENNReal.toReal_nonneg
      have h2 : mass (πref x) Cᶜ ≤ 1 := mass_le_one _ _
      have h3 : 0 ≤ η * a := mul_nonneg hη haC.le
      nlinarith
    have hkey : a / (a + m) - (1 - m / a) = m ^ 2 / (a * (a + m)) := by
      field_simp
      ring
    have h3 : 0 ≤ m ^ 2 / (a * (a + m)) := by positivity
    have h4 : m / a ≤ η := by rwa [div_le_iff₀ haC]
    linarith

end Cslib.MachineLearning.VerifiableRewards
