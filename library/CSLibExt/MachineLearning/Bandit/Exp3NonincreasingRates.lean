/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Bandit.Exp3Regret
public import CSLibExt.MachineLearning.HedgeStochasticRegime
import CSLibExt.MachineLearning.Bandit.Exp3
import CSLibExt.MachineLearning.Bandit.ObliviousAdversarialLossForm
import CSLibExt.MachineLearning.OnlineGradientDescentRegretBounds
import MathlibExt.Analysis.ODE.TimeStepping.ThetaRule

/-!
# Exp3 with a non-increasing sequence of positive learning rates

**Question.** Exp3 with a fixed learning rate $\eta$ needs the horizon $n$ to choose $\eta$. Can the
rate decrease from round to round, so that no horizon is needed, without losing the bound?

**Setting.** A $k$-armed oblivious adversarial bandit with rewards in $[0, 1]$, fixed in advance.
Exp3 with the learning rates $(\eta_t)$ chooses, in round $t$, arm $j$ with probability
proportional to $\exp\bigl(-\eta_t \sum_{s < t} \hat Y_s(j)\bigr)$, where $\hat Y_s(j)$ is the
importance-weighted estimate of the loss $1 - r_s$ of round $s$.

* `exp3RatesEst`, `exp3Rates`: the cumulative estimated losses and the policy.
* `exp3Rates_const`: constant rates give Exp3 with that rate.
* `regret_exp3Rates_le`: for a non-increasing sequence of positive rates,
  $R_n \le \frac{k}{2} \sum_{t=1}^{n} \eta_t + \frac{\ln k}{\eta_n}$.
* `regret_exp3Rates_sqrt_le`: for $k \ge 2$ the rates $\eta_t = \sqrt{\ln k / (t k)}$, which do not
  depend on the horizon, give $R_n \le 2 \sqrt{n k \ln k}$ for every $n$.

**Reading.** Without knowing the horizon, Exp3 keeps the bound $2 \sqrt{n k \ln k}$ of a rate tuned
to $n$. For a constant rate, the bound of Exp3 with a fixed rate is `regret_exp3Hedge_le_of_pos`,
which this module does not restate.

Rounds are counted from $0$ in Lean: the rate of round $t$ of Lean is $\eta(t)$, which is
$\eta_{t+1}$ in the formulas above.

## References

* S. Bubeck and N. Cesa-Bianchi, *Regret analysis of stochastic and nonstochastic multi-armed
  bandit problems*, Foundations and Trends in Machine Learning 5 (2012).
-/

@[expose] public section

open Finset

namespace Cslib.MachineLearning.Bandit.Adversarial

open Cslib.MachineLearning.HedgeStochasticRegime

variable {k : ℕ}

/-- **Cumulative estimated losses of Exp3 with time-varying learning rates.** For rates
$\eta(0), \eta(1), \dots$ and a history $h = (a_0, r_0, \dots, a_{t-1}, r_{t-1})$ of $t$ rounds,
the estimated loss of arm $j$ is $\sum_{s < t} \hat Y_s(j)$, with
$\hat Y_s(j) = \mathbb{1}[a_s = j]\,(1 - r_s) / P_s(j)$, where $P_s$ is the distribution of round
$s$: $P_s(j)$ is proportional to $\exp\bigl(-\eta(s) \sum_{u < s} \hat Y_u(j)\bigr)$.

Source: introduced here as notation; in substance, S. Bubeck and N. Cesa-Bianchi, *Regret analysis
of stochastic and nonstochastic multi-armed bandit problems*, Foundations and Trends in Machine
Learning 5 (2012). -/
noncomputable def exp3RatesEst (η : ℕ → ℝ) : (t : ℕ) → (Fin t → Fin k × ℝ) → Fin k → ℝ
  | 0, _ => 0
  | t + 1, h => fun j ↦ exp3RatesEst η t (Fin.init h) j +
      if j = (h (Fin.last t)).1 then
        (1 - (h (Fin.last t)).2) / exp3HedgeProb (η t) (exp3RatesEst η t (Fin.init h)) j
      else 0

/-- **Exp3 with time-varying learning rates.** For rates $\eta(0), \eta(1), \dots$, the policy that,
in round $t$ and at the history $h$ of the earlier rounds, chooses arm $j$ with probability

$$
P_t(j \mid h) = \frac{\exp\bigl(-\eta(t) \sum_{s < t} \hat Y_s(j)\bigr)}
  {\sum_{l} \exp\bigl(-\eta(t) \sum_{s < t} \hat Y_s(l)\bigr)}.
$$

Every probability is positive, so the estimates are well defined.

Source: introduced here as notation; in substance, S. Bubeck and N. Cesa-Bianchi, *Regret analysis
of stochastic and nonstochastic multi-armed bandit problems*, Foundations and Trends in Machine
Learning 5 (2012). -/
noncomputable def exp3Rates [NeZero k] (η : ℕ → ℝ) : Policy k := fun t h ↦
  PMF.ofFintype (fun j ↦ ENNReal.ofReal (exp3HedgeProb (η t) (exp3RatesEst η t h) j)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ (exp3HedgeProb_pos _ _ j).le,
      sum_exp3HedgeProb, ENNReal.ofReal_one])

-- The expectation of a function of the arm drawn in round `t`.
private theorem expect_exp3Rates [NeZero k] (η : ℕ → ℝ) (t : ℕ) (h : Fin t → Fin k × ℝ)
    (f : Fin k → ℝ) :
    (exp3Rates η t h).expect f = ∑ j, exp3HedgeProb (η t) (exp3RatesEst η t h) j * f j := by
  rw [PMF.expect_eq_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [exp3Rates, PMF.ofFintype_apply, ENNReal.toReal_ofReal (exp3HedgeProb_pos _ _ j).le]

/-- **Exp3 with constant learning rates is Exp3 with that rate.** For every $k \ge 1$ and every real
$\eta$, the rates $\eta(t) = \eta$ give the policy of Exp3 with the learning rate $\eta$.

Source: derived here. -/
theorem exp3Rates_const [NeZero k] (η : ℝ) : exp3Rates (fun _ ↦ η) = exp3Hedge (k := k) η := by
  have hest : ∀ t (h : Fin t → Fin k × ℝ), exp3RatesEst (fun _ ↦ η) t h = exp3HedgeEst η t h := by
    intro t
    induction t with
    | zero => intro h; rfl
    | succ t ih =>
      intro h
      funext j
      simp only [exp3RatesEst, exp3HedgeEst, ih]
  funext t h
  simp only [exp3Rates, exp3Hedge, hest]

-- The estimates after one more round, along the arms `a`.
private theorem exp3RatesEst_history (η : ℕ → ℝ) {n : ℕ} (x : Fin (n + 1) → Fin k → ℝ)
    (a : Fin n → Fin k) (c : Fin k) :
    exp3RatesEst η (n + 1) (history x (Fin.snoc a c : Fin (n + 1) → Fin k)) =
      fun j ↦ exp3RatesEst η n (history (Fin.init x) a) j +
        if j = c then (1 - x (Fin.last n) c) /
          exp3HedgeProb (η n) (exp3RatesEst η n (history (Fin.init x) a)) j else 0 := by
  rw [history_snoc]
  funext j
  simp only [exp3RatesEst, Fin.init_snoc, Fin.snoc_last]

-- One round: the loss of the round is at most the rise of the soft minimum plus the
-- second-order term.
private theorem round_le [NeZero k] {η : ℝ} (hη : 0 < η) (L y : Fin k → ℝ)
    (hy : ∀ j, 0 ≤ y j) :
    ∑ j, exp3HedgeProb η L j * y j ≤
      softmin k η L - softmin k η (L + y) + η / 2 * ∑ j, exp3HedgeProb η L j * y j ^ 2 := by
  have hZ : 0 < ∑ l, Real.exp (-η * L l) := sum_pos (fun l _ ↦ Real.exp_pos _) univ_nonempty
  set p := exp3HedgeProb η L with hp
  have hp1 : ∑ j, p j = 1 := sum_exp3HedgeProb η L
  have hppos : ∀ j, 0 < p j := exp3HedgeProb_pos η L
  set A := ∑ j, p j * Real.exp (-(η * y j)) with hA
  have hApos : 0 < A := sum_pos (fun j _ ↦ mul_pos (hppos j) (Real.exp_pos _)) univ_nonempty
  have hsum : ∑ j, Real.exp (-(η * (L + y) j)) = (∑ l, Real.exp (-η * L l)) * A := by
    rw [hA, mul_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    simp only [hp, exp3HedgeProb, Pi.add_apply]
    rw [mul_add, neg_add, Real.exp_add, neg_mul]
    field_simp
  have hL : ∑ j, Real.exp (-(η * L j)) = ∑ l, Real.exp (-η * L l) := by simp only [neg_mul]
  have hk : (0 : ℝ) < k := Nat.cast_pos.2 (NeZero.pos k)
  have hdiff : softmin k η L - softmin k η (L + y) = -Real.log A / η := by
    simp only [softmin]
    rw [hsum, hL, show (∑ l, Real.exp (-η * L l)) * A / k = (∑ l, Real.exp (-η * L l)) / k * A by
      ring, Real.log_mul (by positivity) hApos.ne']
    ring
  have hAle : A ≤ 1 - η * ∑ j, p j * y j + η ^ 2 / 2 * ∑ j, p j * y j ^ 2 := by
    calc A ≤ ∑ j, p j * (1 - η * y j + (η * y j) ^ 2 / 2) :=
          sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
            (MathlibExt.Analysis.ODE.TimeStepping.ThetaRule.exp_neg_le_quadratic
              (mul_nonneg hη.le (hy j))) (hppos j).le
      _ = ∑ j, p j - η * ∑ j, p j * y j + η ^ 2 / 2 * ∑ j, p j * y j ^ 2 := by
          rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
          exact sum_congr rfl fun j _ ↦ by ring
      _ = _ := by rw [hp1]
  have hlog := Real.log_le_sub_one_of_pos hApos
  rw [hdiff]
  have key : η * ∑ j, p j * y j ≤ -Real.log A + η ^ 2 / 2 * ∑ j, p j * y j ^ 2 := by linarith
  calc ∑ j, p j * y j = (η * ∑ j, p j * y j) / η := by field_simp
    _ ≤ (-Real.log A + η ^ 2 / 2 * ∑ j, p j * y j ^ 2) / η := div_le_div_of_nonneg_right key hη.le
    _ = _ := by field_simp

-- The second-order terms along the arms `a`.
private noncomputable def sqTerm (η : ℕ → ℝ) :
    {n : ℕ} → (Fin n → Fin k → ℝ) → (Fin n → Fin k) → ℝ
  | 0, _, _ => 0
  | n + 1, x, a => sqTerm η (Fin.init x) (Fin.init a) +
      η n / 2 * ((1 - x (Fin.last n) (a (Fin.last n))) ^ 2 /
        exp3HedgeProb (η n) (exp3RatesEst η n (history (Fin.init x) (Fin.init a)))
          (a (Fin.last n)))

-- Along every arm sequence, the loss of the arms is at most the soft minimum of the final
-- estimates at the last rate, plus the second-order terms.
private theorem path_le [NeZero k] {η : ℕ → ℝ} (hη : ∀ t, 0 < η t) (hanti : Antitone η) :
    ∀ {n : ℕ} (x : Fin n → Fin k → ℝ) (a : Fin n → Fin k), (∀ t c, x t c ≤ 1) →
      ∑ t, (1 - x t (a t)) ≤
        -softmin k (η (n - 1)) (exp3RatesEst η n (history x a)) + sqTerm η x a
  | 0, x, a, _ => by
      have hk : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne k)
      have h0 : softmin k (η 0) (exp3RatesEst η 0 (history x a)) = 0 := by
        simp [softmin, exp3RatesEst, hk]
      simp [sqTerm, h0]
  | n + 1, x, a, hx => by
      have ih := path_le hη hanti (Fin.init x) (Fin.init a) fun t c ↦ hx _ c
      have ha : a = Fin.snoc (Fin.init a) (a (Fin.last n)) := (Fin.snoc_init_self a).symm
      set L := exp3RatesEst η n (history (Fin.init x) (Fin.init a)) with hL
      set p := exp3HedgeProb (η n) L with hp
      have hppos : ∀ j, 0 < p j := exp3HedgeProb_pos _ L
      set c := a (Fin.last n) with hc
      set v := 1 - x (Fin.last n) c with hv
      set y : Fin k → ℝ := fun j ↦ if j = c then v / p j else 0 with hy
      have hest : exp3RatesEst η (n + 1) (history x a) = L + y := by
        conv_lhs => rw [ha]
        rw [exp3RatesEst_history]
        rfl
      have hv0 : 0 ≤ v := sub_nonneg.2 (hx _ _)
      have hy0 : ∀ j, 0 ≤ y j := fun j ↦ by
        simp only [hy]
        split_ifs
        · exact div_nonneg hv0 (hppos j).le
        · exact le_rfl
      have hr := round_le (hη n) L y hy0
      have hS1 : ∑ j, p j * y j = v := by
        simp only [hy, mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true]
        exact mul_div_cancel₀ _ (hppos c).ne'
      have hS2 : ∑ j, p j * y j ^ 2 = v ^ 2 / p c := by
        simp only [hy, ite_pow, zero_pow two_ne_zero, mul_ite, mul_zero, sum_ite_eq', mem_univ,
          ite_true]
        have := (hppos c).ne'
        field_simp
      have hmono : softmin k (η n) L ≤ softmin k (η (n - 1)) L :=
        softmin_mono (NeZero.pos k) (hη n) (hanti (Nat.sub_le n 1)) L
      rw [Fin.sum_univ_castSucc, hest, Nat.add_sub_cancel]
      simp only [sqTerm]
      rw [hS1] at hr
      rw [hS2] at hr
      change ∑ t : Fin n, (1 - Fin.init x t (Fin.init a t)) + v ≤ _
      linarith

-- Under the action law, the final estimate of an arm has expectation its total loss.
private theorem expect_est [NeZero k] (η : ℕ → ℝ) :
    ∀ {n : ℕ} (x : Fin n → Fin k → ℝ) (i₀ : Fin k),
      (actionLaw (exp3Rates η) x).expect (fun a ↦ exp3RatesEst η n (history x a) i₀) =
        ∑ t, (1 - x t i₀)
  | 0, x, i₀ => by simp [exp3RatesEst, PMF.expect_const]
  | n + 1, x, i₀ => by
      rw [expect_actionLaw_succ]
      have inner : ∀ a : Fin n → Fin k,
          (exp3Rates η n (history (Fin.init x) a)).expect
              (fun c ↦ exp3RatesEst η (n + 1) (history x (Fin.snoc a c)) i₀) =
            exp3RatesEst η n (history (Fin.init x) a) i₀ + (1 - x (Fin.last n) i₀) := by
        intro a
        have hp := exp3HedgeProb_pos (η n) (exp3RatesEst η n (history (Fin.init x) a)) i₀
        rw [expect_exp3Rates]
        simp_rw [exp3RatesEst_history]
        simp only [mul_add, sum_add_distrib, ← sum_mul, sum_exp3HedgeProb, one_mul, mul_ite,
          mul_zero]
        rw [sum_ite_eq]
        simp only [mem_univ, ite_true]
        rw [mul_div_cancel₀ _ hp.ne']
      simp_rw [inner]
      rw [show (fun a ↦ exp3RatesEst η n (history (Fin.init x) a) i₀ + (1 - x (Fin.last n) i₀)) =
        (fun a ↦ exp3RatesEst η n (history (Fin.init x) a) i₀) + fun _ ↦ (1 - x (Fin.last n) i₀)
        from rfl, PMF.expect_add, PMF.expect_const, expect_est η (Fin.init x) i₀,
        Fin.sum_univ_castSucc]
      rfl

-- Under the action law, the second-order terms have expectation
-- `∑_t η_t / 2 ∑_j (1 - x_{t,j})²`.
private theorem expect_sqTerm [NeZero k] (η : ℕ → ℝ) :
    ∀ {n : ℕ} (x : Fin n → Fin k → ℝ),
      (actionLaw (exp3Rates η) x).expect (fun a ↦ sqTerm η x a) =
        ∑ t : Fin n, η t / 2 * ∑ j, (1 - x t j) ^ 2
  | 0, x => by simp [sqTerm, PMF.expect_const]
  | n + 1, x => by
      rw [expect_actionLaw_succ]
      have inner : ∀ a : Fin n → Fin k,
          (exp3Rates η n (history (Fin.init x) a)).expect
              (fun c ↦ sqTerm η x (Fin.snoc a c)) =
            sqTerm η (Fin.init x) a + η n / 2 * ∑ j, (1 - x (Fin.last n) j) ^ 2 := by
        intro a
        have hp := exp3HedgeProb_pos (η n) (exp3RatesEst η n (history (Fin.init x) a))
        rw [expect_exp3Rates]
        simp only [sqTerm, Fin.init_snoc, Fin.snoc_last]
        simp only [mul_add, sum_add_distrib, ← sum_mul, sum_exp3HedgeProb, one_mul]
        congr 1
        rw [mul_sum]
        exact sum_congr rfl fun j _ ↦ by
          have := (hp j).ne'
          field_simp
      simp_rw [inner]
      rw [show (fun a ↦ sqTerm η (Fin.init x) a + η n / 2 * ∑ j, (1 - x (Fin.last n) j) ^ 2) =
        (fun a ↦ sqTerm η (Fin.init x) a) + fun _ ↦ η n / 2 * ∑ j, (1 - x (Fin.last n) j) ^ 2
        from rfl, PMF.expect_add, PMF.expect_const, expect_sqTerm η (Fin.init x),
        Fin.sum_univ_castSucc]
      rfl

/-- **For an oblivious adversarial bandit with $k \ge 1$ arms and rewards in $[0, 1]$ and a
non-increasing sequence of positive learning rates, Exp3 has regret at most
$\frac{k}{2} \sum_t \eta_t + \frac{\ln k}{\eta_n}$.** For every horizon $n$, every reward table
$x \in [0, 1]^{n \times k}$ and every non-increasing sequence of positive rates
$\eta(0), \eta(1), \dots$, Exp3 with these rates has regret

$$
R_n \le \frac{k}{2} \sum_{t < n} \eta(t) + \frac{\ln k}{\eta(n - 1)}
$$

on $x$, which is $\frac{k}{2} \sum_{t=1}^n \eta_t + \frac{\ln k}{\eta_n}$ with the rounds counted
from $1$. For $n = 0$ the right side is nonnegative.

Source: in substance, S. Bubeck and N. Cesa-Bianchi, *Regret analysis of stochastic and
nonstochastic multi-armed bandit problems*, Foundations and Trends in Machine Learning 5 (2012). -/
theorem regret_exp3Rates_le [NeZero k] {η : ℕ → ℝ} (hη : ∀ t, 0 < η t) (hanti : Antitone η)
    {n : ℕ} (x : Fin n → Fin k → ℝ) (hx : ∀ t a, x t a ∈ Set.Icc (0 : ℝ) 1) :
    regret (exp3Rates η) x ≤ k / 2 * ∑ t ∈ range n, η t + Real.log k / η (n - 1) := by
  obtain ⟨i₀, -, hi₀⟩ := exists_mem_eq_inf' univ_nonempty (fun c ↦ ∑ t, (1 - x t c))
  have hpath : ∀ a : Fin n → Fin k, ∑ t, (1 - x t (a t)) ≤
      exp3RatesEst η n (history x a) i₀ + Real.log k / η (n - 1) + sqTerm η x a := fun a ↦ by
    have h1 := path_le hη hanti x a fun t c ↦ (hx t c).2
    have h2 := neg_softmin_le (NeZero.pos k) (hη (n - 1)) (exp3RatesEst η n (history x a)) i₀
    linarith
  have hE := PMF.expect_le_expect (p := actionLaw (exp3Rates η) x) hpath
  rw [show (fun a ↦ exp3RatesEst η n (history x a) i₀ + Real.log k / η (n - 1) + sqTerm η x a) =
      ((fun a ↦ exp3RatesEst η n (history x a) i₀) + fun _ ↦ Real.log k / η (n - 1)) +
        fun a ↦ sqTerm η x a from rfl, PMF.expect_add, PMF.expect_add, PMF.expect_const,
    expect_est, expect_sqTerm] at hE
  have hsq : ∑ t : Fin n, η t / 2 * ∑ j, (1 - x t j) ^ 2 ≤ k / 2 * ∑ t ∈ range n, η t := by
    rw [← Fin.sum_univ_eq_sum_range (fun t ↦ η t) n, mul_sum]
    refine sum_le_sum fun t _ ↦ ?_
    have hj : ∑ j, (1 - x t j) ^ 2 ≤ (k : ℝ) := by
      calc ∑ j, (1 - x t j) ^ 2 ≤ ∑ _j : Fin k, (1 : ℝ) := sum_le_sum fun j _ ↦ by
            have := hx t j
            nlinarith [this.1, this.2]
        _ = k := by simp
    have := (hη t).le
    nlinarith
  rw [regret_eq_expect_sub_inf', hi₀]
  linarith

/-- **For an oblivious adversarial bandit with $k \ge 2$ arms and rewards in $[0, 1]$, Exp3 with the
learning rates $\sqrt{\ln k / (t k)}$ has regret at most $2 \sqrt{n k \ln k}$ at every horizon
$n$.**
The rates $\eta_t = \sqrt{\ln k / (t k)}$, $t \ge 1$, do not depend on the horizon; for every $n$
and every reward table $x \in [0, 1]^{n \times k}$, Exp3 with these rates has regret
$R_n \le 2 \sqrt{n k \ln k}$ on $x$. It follows from the bound for non-increasing rates and
$\sum_{t=1}^n 1/\sqrt t \le 2 \sqrt n$.

Source: in substance, S. Bubeck and N. Cesa-Bianchi, *Regret analysis of stochastic and
nonstochastic multi-armed bandit problems*, Foundations and Trends in Machine Learning 5 (2012). -/
theorem regret_exp3Rates_sqrt_le [NeZero k] (hk : 2 ≤ k) {n : ℕ} (x : Fin n → Fin k → ℝ)
    (hx : ∀ t a, x t a ∈ Set.Icc (0 : ℝ) 1) :
    regret (exp3Rates fun t ↦ √(Real.log k / ((t + 1) * k))) x ≤ 2 * √(n * k * Real.log k) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [regret_eq_expect_sub_inf']
    simp [PMF.expect_const]
  have hk1 : (1 : ℝ) < k := by exact_mod_cast hk
  have hkpos : (0 : ℝ) < k := by linarith
  have hlog : 0 < Real.log k := Real.log_pos hk1
  set c := √(Real.log k / k) with hc
  have hcpos : 0 < c := Real.sqrt_pos.2 (div_pos hlog hkpos)
  have hc2 : c ^ 2 = Real.log k / k := Real.sq_sqrt (div_pos hlog hkpos).le
  -- each rate is `c / √(t + 1)`
  have hrate : ∀ t : ℕ, √(Real.log k / ((t + 1) * k)) = c * (1 / √((t : ℝ) + 1)) := fun t ↦ by
    rw [show Real.log k / ((t + 1) * k) = Real.log k / k * (1 / ((t : ℝ) + 1)) by
      field_simp, Real.sqrt_mul (div_pos hlog hkpos).le, one_div, Real.sqrt_inv, one_div]
  have hpos : ∀ t : ℕ, 0 < √(Real.log k / ((t + 1) * k)) := fun t ↦
    Real.sqrt_pos.2 (by positivity)
  have hanti : Antitone fun t : ℕ ↦ √(Real.log k / ((t + 1) * k)) := fun a b hab ↦
    Real.sqrt_le_sqrt (div_le_div_of_nonneg_left hlog.le (by positivity)
      (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.add_le_add_right hab 1) hkpos.le))
  refine (regret_exp3Rates_le hpos hanti x hx).trans ?_
  have hsum : ∑ t ∈ range n, √(Real.log k / ((t + 1) * k)) ≤ c * (2 * √(n : ℝ)) := by
    simp_rw [hrate, ← mul_sum]
    have := OnlineGradientDescentRegretBounds.sum_one_div_sqrt_le hn
    exact mul_le_mul_of_nonneg_left (by linarith) hcpos.le
  have hsqn : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hlast : Real.log k / √(Real.log k / ((((n - 1 : ℕ) : ℝ) + 1) * k)) = k * c * √(n : ℝ) := by
    rw [hrate, Nat.cast_sub hn, Nat.cast_one, sub_add_cancel]
    have hlogk : Real.log k = k * c ^ 2 := by rw [hc2]; field_simp
    rw [hlogk]
    field_simp
  have htarget : √(n * k * Real.log k) = k * c * √(n : ℝ) := by
    have hlogk : Real.log k = k * c ^ 2 := by rw [hc2]; field_simp
    rw [hlogk, show (n : ℝ) * k * (k * c ^ 2) = (k * c * √(n : ℝ)) ^ 2 by
      rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]; ring]
    exact Real.sqrt_sq (by positivity)
  rw [hlast, htarget]
  have := mul_le_mul_of_nonneg_left hsum (show (0 : ℝ) ≤ k / 2 by positivity)
  nlinarith

end Cslib.MachineLearning.Bandit.Adversarial
