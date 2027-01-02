/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.ChernoffInformation
public import MathlibExt.Probability.FiniteProbability
import Mathlib.Analysis.SpecialFunctions.Exp
import MathlibExt.GameTheory.MechanismDesign.AnonymousPricingOptimalBoundGeneral
import MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation.AlaeiUpper
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Estimating a rare probability in stages

Suppose a probability $P = p_1 \cdots p_m$ can be estimated using independent trials within and
across stages. How does the product of the success shares compare with direct sampling?

There are $m$ stages; stage $k$ makes $n_k$ independent trials, each a success with probability
$p_k$, and the stages are independent. Let $\hat q_k$ be the share of successes of stage $k$, and
$\hat P = \hat q_1 \cdots \hat q_m$.

* `stagesWeight`: the weight of an outcome of all the trials of all stages.
* `share`: the share of successes of a list of trials.
* `estimate`: the product $\hat P$ of the shares of successes of the stages.
* `splitting_moments`: for $n_k \ge 1$ and real $p_k$, the weights sum to $1$,
  $E \hat P = p_1 \cdots p_m$ and $E \hat P^2 = \prod_k (p_k^2 + p_k (1 - p_k)/n_k)$; if every
  $p_k \ne 0$, the relative variance $\operatorname{Var} \hat P / P^2$ is
  $\prod_k (1 + (1 - p_k)/(n_k p_k)) - 1$.
* `relative_variance_bounds`: for $n_k \ge 1$ and $0 < p_k \le 1$, the relative variance lies
  between $a$ and $e^a - 1$, where $a = \sum_k (1 - p_k)/(n_k p_k)$.
* `equal_stages`: for $m \ge 1$ stages of $n \ge 1$ trials and $0 < p \le 1$, the relative variance
  is $(1 + (1 - p)/(np))^m - 1 \le e^{m(1-p)/(np)} - 1$, while $mn$ direct trials of success
  probability $p^m$ give the relative variance $(p^{-m} - 1)/(mn)$.
* `chance_of_zero`: for $n_k \ge 1$ and real $p_k$, the outcomes with $\hat P = 0$ have total weight
  $1 - \prod_k (1 - (1 - p_k)^{n_k})$; for $0 \le p_k \le 1$ this is the probability that
  $\hat P = 0$, and it is at most $\sum_k (1 - p_k)^{n_k}$.

**Reading.** When the stages can be simulated separately, a small probability can be estimated as a
product of moderate ones. With $6$ stages of $1000$ trials and $p = 1/10$, the relative variance is
$(1009/1000)^6 - 1 \approx 0.055$; with the same $6000$ trials used directly it is $999999/6000
\approx 167$. The estimate is $0$ with probability below $10^{-44}$ with the stages, and at least
$0.994$ with the direct trials (a test). The model assumes independent trial outcomes; it does not
model how starting states are obtained.

Nothing is claimed for stages that reuse the same states, for the best number of stages or for
importance sampling.

## References

* H. Kahn and T. E. Harris, *Estimation of particle transmission by random sampling*, National
  Bureau of Standards Applied Mathematics Series 12 (1951), 27–30 (not read; unverified).
-/

@[expose] public section

namespace MathlibExt.Probability.RareEventSplitting

open Finset MathlibExt.InformationTheory MathlibExt.Probability.FiniteProbability

/-- **Weight of the trials of all stages.** There are $m$ stages, and stage $k$ makes $n_k$ trials.
An outcome $\omega$ says, for each stage $k$ and each trial $j$ of it, whether that trial succeeded.
For real $p_1,\dots,p_m$, the weight of $\omega$ is the product over all trials of $p_k$ for a
success and $1-p_k$ for a failure at stage $k$. Empty products equal one. For $0 \le p_k \le 1$ this
is the law of independent trials, those of stage $k$ succeeding with probability $p_k$.

Source: introduced here. -/
noncomputable def stagesWeight {m : ℕ} {n : Fin m → ℕ} (p : Fin m → ℝ)
    (ω : (k : Fin m) → Fin (n k) → Bool) : ℝ :=
  ∏ k, ∏ j, bernoulliMass (p k) (ω k j)

/-- **Share of successes.** For $r$ trials, the number of successes divided by $r$, and $0$ when
$r = 0$.

Source: introduced here. -/
noncomputable def share {r : ℕ} (v : Fin r → Bool) : ℝ :=
  sampleMean fun j => if v j then (1 : ℝ) else 0

/-- **Estimate of a probability in stages.** For an outcome of $m$ stages, take the product $\hat
P=\hat q_1\cdots\hat q_m$ of their success shares. A stage without trials has share zero; with no
stages the product is one.

Source: introduced here. -/
noncomputable def estimate {m : ℕ} {n : Fin m → ℕ} (ω : (k : Fin m) → Fin (n k) → Bool) : ℝ :=
  ∏ k, share (ω k)

-- The Bernoulli weights sum to one.
private theorem sum_bernoulliMass (q : ℝ) : ∑ b, bernoulliMass q b = 1 := by
  simp [bernoulliMass]

-- The weight of all the trials of a stage sums to one.
private theorem sum_stage_weight (q : ℝ) (r : ℕ) :
    ∑ v : Fin r → Bool, ∏ j, bernoulliMass q (v j) = 1 :=
  sum_pi_prod_eq_one (sum_bernoulliMass q)

-- The expectation of a product of functions of the stages is the product of the expectations.
private theorem expectation_stages_prod {m : ℕ} {n : Fin m → ℕ} (p : Fin m → ℝ)
    (F : (k : Fin m) → (Fin (n k) → Bool) → ℝ) :
    expectation (stagesWeight p) (fun ω => ∏ k, F k (ω k)) =
      ∏ k, expectation (fun v : Fin (n k) → Bool => ∏ j, bernoulliMass (p k) (v j)) (F k) := by
  simp only [expectation, stagesWeight, ← prod_mul_distrib]
  exact (Fintype.prod_sum fun k v => (∏ j, bernoulliMass (p k) (v j)) * F k v).symm

-- The success indicator has mean `q` under the Bernoulli weight.
private theorem expectation_bernoulliMass_ind (q : ℝ) :
    expectation (bernoulliMass q) (fun b => if b then (1 : ℝ) else 0) = q := by
  simp [expectation, bernoulliMass]

-- The share of successes of `r ≥ 1` trials has mean `q`.
private theorem expectation_share {r : ℕ} (hr : 1 ≤ r) (q : ℝ) :
    expectation (fun v : Fin r → Bool => ∏ j, bernoulliMass q (v j)) share = q := by
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  have h := expectation_sampleMean (ι := Fin r) (sum_bernoulliMass q)
    (fun b => if b then (1 : ℝ) else 0)
  rw [expectation_bernoulliMass_ind] at h
  exact h

-- The share of successes of `r ≥ 1` trials has second moment `q² + q (1 - q) / r`.
private theorem expectation_share_sq {r : ℕ} (hr : 1 ≤ r) (q : ℝ) :
    expectation (fun v : Fin r → Bool => ∏ j, bernoulliMass q (v j)) (fun v => share v ^ 2) =
      q ^ 2 + q * (1 - q) / r := by
  set I : Bool → ℝ := fun b => if b then (1 : ℝ) else 0 with hI
  have hsq : ∀ v : Fin r → Bool, share v ^ 2 =
      (1 / (r : ℝ) ^ 2) * ∑ j, ∑ l, I (v j) * I (v l) := by
    intro v
    simp only [share, sampleMean_eq_sum_div, Fintype.card_fin, hI]
    rw [div_pow, sq, Finset.sum_mul_sum]
    ring
  simp only [hsq]
  rw [expectation_const_mul, expectation_sum]
  simp only [expectation_sum]
  have hpair : ∀ j l : Fin r,
      expectation (fun v : Fin r → Bool => ∏ j, bernoulliMass q (v j))
          (fun v => I (v j) * I (v l)) = if j = l then q else q ^ 2 := by
    intro j l
    split_ifs with h
    · subst h
      have : (fun v : Fin r → Bool => I (v j) * I (v j)) = fun v => I (v j) := by
        funext v; simp only [hI]; split_ifs <;> norm_num
      rw [this, expectation_pi_eval (sum_bernoulliMass q), hI, expectation_bernoulliMass_ind]
    · rw [expectation_pi_eval_mul_eval (sum_bernoulliMass q) h, hI,
        expectation_bernoulliMass_ind, sq]
  simp only [hpair]
  have hr' : (r : ℝ) ≠ 0 := by positivity
  have hcount : ∀ j : Fin r, ∑ l : Fin r, (if j = l then q else q ^ 2) = q + (r - 1) * q ^ 2 := by
    intro j
    rw [← Finset.add_sum_erase _ _ (mem_univ j)]
    rw [Finset.sum_congr rfl fun l hl => (ite_eq_right_iff.2 fun h =>
      absurd h.symm (ne_of_mem_erase hl)), sum_const,
      card_erase_of_mem (mem_univ j), card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast [Nat.cast_sub hr]
    simp only [ite_true]
  simp only [hcount, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

/-- **Under product weights over all trials with real parameters $p_k$ and $n_k \ge 1$ trials per
stage, the product of success shares has mean $\prod_k p_k$ and second moment
$\prod_k(p_k^2+p_k(1-p_k)/n_k)$. For all $p_k\ne0$ its relative variance is
$\prod_k(1+(1-p_k)/(n_kp_k))-1$.** There are $m$ stages; stage $k$ makes $n_k$ trials. An outcome
says which trials succeeded. Its weight is the product, over all trials, of $p_k$ for a success and
$1 - p_k$ for a failure of stage $k$; for $0 \le p_k \le 1$ this is the law of independent trials,
those of stage $k$ succeeding with probability $p_k$. The mean $E$ is the weighted sum over all
outcomes, and $\operatorname{Var} X = E[(X - E X)^2]$. Let $\hat q_k$ be the share of successes of
stage $k$ and $\hat P = \hat q_1 \cdots \hat q_m$. Let $n_k \ge 1$ for every $k$ and let $p_1,
\dots, p_m$ be real numbers. Then:

1. the weights of all outcomes sum to $1$;
2. $E \hat P = p_1 \cdots p_m$;
3. $E \hat P^2 = \prod_{k=1}^m (p_k^2 + p_k (1 - p_k)/n_k)$;
4. if $p_k \ne 0$ for every $k$, then
   $\operatorname{Var} \hat P / (p_1 \cdots p_m)^2 = \prod_{k=1}^m (1 + (1 - p_k)/(n_k p_k)) - 1$.

Source: derived here. Estimating a rare probability in stages, by restarting from the states that
pass each stage, is the splitting method of H. Kahn and T. E. Harris, *Estimation of particle
transmission by random sampling*, National Bureau of Standards Applied Mathematics Series 12 (1951),
27–30 (not read; unverified). -/
theorem splitting_moments {m : ℕ} {n : Fin m → ℕ} (hn : ∀ k, 1 ≤ n k) (p : Fin m → ℝ) :
    ∑ ω, stagesWeight (n := n) p ω = 1 ∧
      expectation (stagesWeight (n := n) p) estimate = ∏ k, p k ∧
      expectation (stagesWeight (n := n) p) (fun ω => estimate ω ^ 2) =
        ∏ k, (p k ^ 2 + p k * (1 - p k) / n k) ∧
      ((∀ k, p k ≠ 0) → variance (stagesWeight (n := n) p) estimate / (∏ k, p k) ^ 2 =
        ∏ k, (1 + (1 - p k) / (n k * p k)) - 1) := by
  have hsum : ∑ ω, stagesWeight (n := n) p ω = 1 := by
    have h := expectation_stages_prod (n := n) p fun _ _ => (1 : ℝ)
    simp only [expectation, mul_one, prod_const_one] at h
    rw [h]
    exact prod_eq_one fun k _ => sum_stage_weight (p k) (n k)
  have h1 : expectation (stagesWeight (n := n) p) estimate = ∏ k, p k := by
    rw [show (estimate : ((k : Fin m) → Fin (n k) → Bool) → ℝ) = fun ω => ∏ k, share (ω k)
      from rfl, expectation_stages_prod]
    exact prod_congr rfl fun k _ => expectation_share (hn k) (p k)
  have h2 : expectation (stagesWeight (n := n) p) (fun ω => estimate ω ^ 2) =
      ∏ k, (p k ^ 2 + p k * (1 - p k) / n k) := by
    simp only [estimate, ← prod_pow]
    rw [expectation_stages_prod (n := n) p fun k v => share v ^ 2]
    exact prod_congr rfl fun k _ => expectation_share_sq (hn k) (p k)
  refine ⟨hsum, h1, h2, fun hp => ?_⟩
  rw [variance_eq_sub hsum, h1, h2, ← prod_pow, sub_div, ← prod_div_distrib, div_self]
  · congr 1
    refine prod_congr rfl fun k _ => ?_
    have := hp k
    have : (n k : ℝ) ≠ 0 := by have := hn k; positivity
    field_simp
  · exact prod_ne_zero_iff.2 fun k _ => pow_ne_zero _ (hp k)

/-- **For $m$ stages of $n_k \ge 1$ independent trials, each a success with probability
$0 < p_k \le 1$, the relative variance of the product of the shares of successes lies between $a$
and $e^a - 1$, where $a = \sum_k (1 - p_k)/(n_k p_k)$.** There are $m$ stages; stage $k$ makes $n_k$
trials. An outcome says which trials succeeded. Its weight is the product, over all trials, of $p_k$
for a success and $1 - p_k$ for a failure of stage $k$; for $0 \le p_k \le 1$ this is the law of
independent trials, those of stage $k$ succeeding with probability $p_k$. The mean $E$ is the
weighted sum over all outcomes, and $\operatorname{Var} X = E[(X - E X)^2]$. Let $\hat q_k$ be the
share of successes of stage $k$ and $\hat P = \hat q_1 \cdots \hat q_m$. Let $n_k \ge 1$ and
$0 < p_k \le 1$ for every $k$, put $P = p_1 \cdots p_m$ and $a = \sum_{k=1}^m (1 - p_k)/(n_k p_k)$.
Then

$$a \le \operatorname{Var} \hat P / P^2 \le e^a - 1.$$

Source: derived here. Estimating a rare probability in stages, by restarting from the states that
pass each stage, is the splitting method of H. Kahn and T. E. Harris, *Estimation of particle
transmission by random sampling*, National Bureau of Standards Applied Mathematics Series 12 (1951),
27–30 (not read; unverified). -/
theorem relative_variance_bounds {m : ℕ} {n : Fin m → ℕ} (hn : ∀ k, 1 ≤ n k) {p : Fin m → ℝ}
    (hp : ∀ k, 0 < p k ∧ p k ≤ 1) :
    ∑ k, (1 - p k) / (n k * p k) ≤
        variance (stagesWeight (n := n) p) estimate / (∏ k, p k) ^ 2 ∧
      variance (stagesWeight (n := n) p) estimate / (∏ k, p k) ^ 2 ≤
        Real.exp (∑ k, (1 - p k) / (n k * p k)) - 1 := by
  rw [(splitting_moments hn p).2.2.2 fun k => (hp k).1.ne']
  have ha : ∀ k, 0 ≤ (1 - p k) / (n k * p k) := fun k => by
    have : (0 : ℝ) < n k := by have := hn k; positivity
    exact div_nonneg (by linarith [hp k]) (mul_pos this (hp k).1).le
  set a : Fin m → ℝ := fun k => (1 - p k) / (n k * p k) with hadef
  set z : ℕ → ℝ := fun t => if h : t < m then a ⟨t, h⟩ else 0 with hzdef
  have hz : ∀ k : Fin m, a k = z k := fun k => by simp [hzdef, k.isLt]
  have hz0 : ∀ t, 0 ≤ z t := fun t => by
    by_cases ht : t < m
    · simp only [hzdef, ht, dite_true]; exact ha _
    · simp [hzdef, ht]
  have hsumz : ∑ k, a k = ∑ t ∈ range m, z t := by
    rw [← Fin.sum_univ_eq_sum_range]; exact sum_congr rfl fun k _ => hz k
  have hprodz : ∏ k, (1 + a k) = ∏ t ∈ range m, (1 + z t) := by
    rw [← Fin.prod_univ_eq_prod_range (fun t => 1 + z t)]
    exact prod_congr rfl fun k _ => by rw [hz k]
  have hlow := MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation.one_add_sum_le_prod
    (z := z) (k := m) fun t _ => hz0 t
  have hup := Real.prod_one_add_le_exp_sum (range m) (f := z) hz0
  rw [hsumz, hprodz]
  exact ⟨by linarith, by linarith⟩

/-- **With $m \ge 1$ stages of $n \ge 1$ independent trials, each a success with probability
$0 < p \le 1$, the product of the shares of successes has relative variance
$(1 + (1 - p)/(np))^m - 1$, which is at most $e^{m(1-p)/(np)} - 1$, while the share of successes of
$mn$ independent trials of success probability $p^m$ has relative variance $(p^{-m} - 1)/(mn)$.**
There are $m$ stages; each makes $n$ trials. An outcome says which trials succeeded; its weight is
the product, over all trials, of $p$ for a success and $1 - p$ for a failure, the law of independent
trials succeeding with probability $p$. The mean $E$ is the weighted sum over all outcomes, and
$\operatorname{Var} X = E[(X - E X)^2]$. Let $\hat P$ be the product of the shares of successes of
the $m$ stages, and $\hat D$ the share of successes of one stage of $mn$ trials, each a success with
probability $p^m$, with the corresponding weights. Let $m \ge 1$, $n \ge 1$ and $0 < p \le 1$. Then:

1. $\operatorname{Var} \hat P / p^{2m} = (1 + (1 - p)/(np))^m - 1$;
2. $(1 + (1 - p)/(np))^m - 1 \le e^{m(1-p)/(np)} - 1$;
3. $\operatorname{Var} \hat D / p^{2m} = (p^{-m} - 1)/(mn)$.

Source: derived here. Estimating a rare probability in stages, by restarting from the states that
pass each stage, is the splitting method of H. Kahn and T. E. Harris, *Estimation of particle
transmission by random sampling*, National Bureau of Standards Applied Mathematics Series 12 (1951),
27–30 (not read; unverified). -/
theorem equal_stages {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    variance (stagesWeight (n := fun _ : Fin m => n) fun _ => p) estimate / (p ^ m) ^ 2 =
        (1 + (1 - p) / (n * p)) ^ m - 1 ∧
      (1 + (1 - p) / (n * p)) ^ m - 1 ≤ Real.exp (m * (1 - p) / (n * p)) - 1 ∧
      variance (stagesWeight (n := fun _ : Fin 1 => m * n) fun _ => p ^ m) estimate /
          (p ^ m) ^ 2 = ((p ^ m)⁻¹ - 1) / (m * n) := by
  have h1 := (splitting_moments (n := fun _ : Fin m => n) (fun _ => hn) fun _ => p).2.2.2
  simp only [prod_const, card_univ, Fintype.card_fin] at h1
  have hmn : 1 ≤ m * n := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  have h2 := (splitting_moments (n := fun _ : Fin 1 => m * n) (fun _ => hmn)
    fun _ => p ^ m).2.2.2
  simp only [prod_const, card_univ, Fintype.card_fin, pow_one] at h2
  have ha : 0 ≤ (1 - p) / (n * p) := div_nonneg (by linarith) (by positivity)
  refine ⟨h1 fun _ => hp0.ne', ?_, ?_⟩
  · have := Real.prod_one_add_le_exp_sum (univ : Finset (Fin m)) (f := fun _ => (1 - p) / (n * p))
      fun _ => ha
    simp only [prod_const, card_univ, Fintype.card_fin, sum_const, nsmul_eq_mul] at this
    rw [mul_div_assoc]
    linarith
  · rw [h2 fun _ => (pow_pos hp0 m).ne']
    have : (0 : ℝ) < p ^ m := pow_pos hp0 m
    have : (0 : ℝ) < m := by positivity
    have : (0 : ℝ) < n := by positivity
    push_cast
    field_simp
    ring

-- The share of successes of `r ≥ 1` trials is zero exactly when no trial succeeds.
private theorem share_eq_zero_iff {r : ℕ} (hr : 1 ≤ r) (v : Fin r → Bool) :
    share v = 0 ↔ v = fun _ => false := by
  have hr' : (r : ℝ) ≠ 0 := by positivity
  simp only [share, sampleMean_eq_sum_div, Fintype.card_fin, div_eq_zero_iff, hr', or_false]
  rw [sum_eq_zero_iff_of_nonneg fun j _ => by split_ifs <;> norm_num]
  constructor
  · intro h
    funext j
    have := h j (mem_univ j)
    cases hv : v j <;> simp_all
  · rintro rfl j _
    simp

-- The probability that no trial of a stage succeeds.
private theorem expectation_no_success {r : ℕ} (hr : 1 ≤ r) (q : ℝ) :
    expectation (fun v : Fin r → Bool => ∏ j, bernoulliMass q (v j))
      (fun v => if share v = 0 then 1 else 0) = (1 - q) ^ r := by
  simp only [expectation, share_eq_zero_iff hr, mul_ite, mul_one, mul_zero]
  rw [sum_ite_eq' univ (fun _ => false)]
  simp [bernoulliMass]

/-- **Under product weights with real parameters $p_k$ and $n_k \ge 1$ trials per stage, the product
of success shares vanishes with total weight $1 - \prod_k (1 - (1 - p_k)^{n_k})$; for $0 \le p_k \le
1$ this probability is at most $\sum_k (1 - p_k)^{n_k}$.** There are $m$ stages; stage $k$ makes
$n_k$ trials. An outcome says which trials succeeded. Its weight is the product, over all trials, of
$p_k$ for a success and $1 - p_k$ for a failure of stage $k$; for $0 \le p_k \le 1$ this is the law
of independent trials, those of stage $k$ succeeding with probability $p_k$. Let $\hat q_k$ be the
share of successes of stage $k$ and $\hat P = \hat q_1 \cdots \hat q_m$. Let $n_k \ge 1$ for every
$k$ and let $p_1, \dots, p_m$ be real numbers. Then:

1. the outcomes with $\hat P = 0$ have total weight $1 - \prod_{k=1}^m (1 - (1 - p_k)^{n_k})$;
2. if $0 \le p_k \le 1$ for every $k$, then
   $1 - \prod_{k=1}^m (1 - (1 - p_k)^{n_k}) \le \sum_{k=1}^m (1 - p_k)^{n_k}$.

Source: derived here. Estimating a rare probability in stages, by restarting from the states that
pass each stage, is the splitting method of H. Kahn and T. E. Harris, *Estimation of particle
transmission by random sampling*, National Bureau of Standards Applied Mathematics Series 12 (1951),
27–30 (not read; unverified). -/
theorem chance_of_zero {m : ℕ} {n : Fin m → ℕ} (hn : ∀ k, 1 ≤ n k) (p : Fin m → ℝ) :
    prob (stagesWeight (n := n) p) (univ.filter fun ω => estimate ω = 0) =
        1 - ∏ k, (1 - (1 - p k) ^ n k) ∧
      ((∀ k, 0 ≤ p k ∧ p k ≤ 1) → 1 - ∏ k, (1 - (1 - p k) ^ n k) ≤ ∑ k, (1 - p k) ^ n k) := by
  classical
  refine ⟨?_, fun hp => ?_⟩
  swap
  · exact MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.one_sub_prod_one_sub_le_sum univ
      (fun k _ => pow_nonneg (by linarith [hp k]) _)
      fun k _ => pow_le_one₀ (by linarith [hp k]) (by linarith [hp k])
  have hsum := (splitting_moments hn p).1
  have hind : ∀ ω : (k : Fin m) → Fin (n k) → Bool, (if estimate ω = 0 then (1 : ℝ) else 0) =
      1 - ∏ k, (1 - if share (ω k) = 0 then 1 else 0) := by
    intro ω
    by_cases h : ∃ k, share (ω k) = 0
    · obtain ⟨k, hk⟩ := h
      have he : estimate ω = 0 := prod_eq_zero (mem_univ k) hk
      simp only [he, ↓reduceIte]
      rw [prod_eq_zero (mem_univ k) (by simp [hk])]
      ring
    · push Not at h
      have he : estimate ω ≠ 0 := prod_ne_zero_iff.2 fun k _ => h k
      simp only [he, ↓reduceIte]
      rw [prod_eq_one fun k _ => by simp [h k]]
      ring
  rw [← expectation_indicator, show (fun ω => if estimate ω = 0 then (1 : ℝ) else 0) =
    fun ω => 1 - ∏ k, (1 - if share (ω k) = 0 then 1 else 0) from funext hind,
    expectation_sub, expectation_const hsum,
    expectation_stages_prod p fun k v => 1 - if share v = 0 then 1 else 0]
  congr 1
  refine prod_congr rfl fun k _ => ?_
  rw [expectation_sub, expectation_const (sum_stage_weight (p k) (n k)),
    expectation_no_success (hn k)]

end MathlibExt.Probability.RareEventSplitting
