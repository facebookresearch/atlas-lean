/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.HistoryPolicyStationary
public import MathlibExt.Probability.FiniteProbability

/-!
# Best behavior policy for importance sampling

To estimate the value of a target policy $\pi$ from one episode played by a behavior policy $b$,
one weights the return $G$ of the episode by $\rho = \prod_t \pi(a_t \mid h_t) / b(a_t \mid h_t)$,
where $h_t$ is the history before the action $a_t$. Which behavior policy gives this estimate the
least variance, and can it beat sampling from $\pi$ itself? The process is a finite Markov decision
process with transition probabilities $P$, played for $H$ steps from a state $s_0$ by policies that
may depend on the whole history; $G$ is any real function of the history of $H$ transitions.

* `isWeight`, `momentToGo`, `bestBehavior`: the weight $\rho$; the least second moment to go, with
  $m_H(h) = G(h)^2$ and
  $m_t(h) = \big(\sum_a \pi(a \mid h) \sqrt{\sum_{s} P(s \mid s_t, a) \, m_{t+1}(h, a, s)}\big)^2$;
  and the behavior policy $b^*$ with $b^*(a \mid h)$ proportional to
  $\pi(a \mid h) \sqrt{\sum_{s} P(s \mid s_t, a) \, m_{t+1}(h, a, s)}$, and equal to $\pi(a \mid h)$
  where these numbers are all $0$.
* `isMinOn_secondMoment_bestBehavior`: among the behavior policies that play every action that
  $b^*$ plays, a class that contains every policy playing all actions of $\pi$, the estimate
  $\rho G$ has mean $E_\pi[G]$, and $b^*$ gives it the least second moment $m_0(s_0)$ and the least
  variance $m_0(s_0) - E_\pi[G]^2$.
* `momentToGo_of_deterministic`: with deterministic transitions, $m_0(s_0) = E_\pi[|G|]^2$, so the
  least variance is $E_\pi[|G|]^2 - E_\pi[G]^2$, which is $0$ when $G$ has one sign.
* `exists_least_variance_pos`: with random transitions the least variance can be positive for a
  nonnegative return: with one action and a return $0$ or $2$ with probability $1/2$ each, it is
  $1$.

**Reading.** With deterministic transitions and a return of one sign, one episode played by $b^*$
gives the value of $\pi$ without error. With random transitions this can fail: a behavior policy
chooses only the actions, and with a single action it is the target policy itself. Nothing is
stated about other estimates, such as the per-decision estimate.

## References

* H. Kahn and A. W. Marshall, *Methods of reducing sample size in Monte Carlo computations*,
  Journal of the Operations Research Society of America 1 (1953).
* D. Precup, R. S. Sutton and S. Singh, *Eligibility traces for off-policy policy evaluation*,
  Proceedings of the 17th International Conference on Machine Learning (2000).
* J. P. Hanna, P. S. Thomas, P. Stone and S. Niekum, *Data-efficient policy evaluation through
  behavior policy search*, Proceedings of the 34th International Conference on Machine Learning
  (2017).
* S. Mukherjee, J. P. Hanna and R. Nowak, *ReVar: strengthening policy evaluation via reduced
  variance sampling*, Proceedings of the 38th Conference on Uncertainty in Artificial Intelligence
  (2022).
* S. Liu and S. Zhang, *Efficient policy evaluation with offline data informed behavior policy
  design*, Proceedings of the 41st International Conference on Machine Learning (2024).
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision.BestBehavior

open Finset MathlibExt.Probability.FiniteProbability HistoryPolicy

universe u

variable {S A : Type u} {available : S → Set A}

/-- **Importance weight of a history.** Let $\pi$ (the target) and $b$ (the behavior) be
history-dependent policies of a decision process with states $S$ and actions $A$, and let
$h = (s_0, a_0, s_1, \dots, a_{t-1}, s_t)$ be a history of $t$ transitions, with $h_j$ its history
of the first $j$ transitions. Its weight is
$\rho_t(h) = \prod_{j < t} \pi(a_j \mid h_j) / b(a_j \mid h_j)$, a factor with $b(a_j \mid h_j) = 0$
being $0$ (the convention $x / 0 = 0$); for $t = 0$ it is $1$.

Source: the trajectory-wise importance weight of D. Precup, R. S. Sutton and S. Singh, *Eligibility
traces for off-policy policy evaluation*, Proceedings of the 17th International Conference on
Machine Learning (2000), in substance; written here for history-dependent policies. -/
noncomputable def isWeight (π b : HistoryPolicy available) : (t : ℕ) → History S A t → ℝ
  | 0, _ => 1
  | t + 1, h => isWeight π b t h.1 *
      ((π.actionLaw t h.1 h.2.1).toReal / (b.actionLaw t h.1 h.2.1).toReal)

/-- **Least second moment to go.** Let a Markov decision process have finitely many states $S$ and
actions $A$ and transition probabilities $P(s' \mid s, a)$, let $\pi$ be a history-dependent policy,
$H$ a horizon and $G$ a real function of the histories of $H$ transitions. For a history $h$ of
$t \le H$ transitions with last state $s_t$, define backward $m_H(h) = G(h)^2$ and, for $t < H$,

$$m_t(h) = \Big(\sum_a \pi(a \mid h) \sqrt{\sum_{s} P(s \mid s_t, a) \, m_{t+1}(h, a, s)}\Big)^2,$$

where $(h, a, s)$ is $h$ followed by the action $a$ and the state $s$. In Lean the value with $k$
steps left, for a history of $t$ transitions, is $m_t(h)$ when $t + k = H$ and $0$ when
$t + k \ne H$.

Source: in substance, a backward recursion of this shape for the per-decision estimate is in S. Liu
and S. Zhang, *Efficient policy evaluation with offline data informed behavior policy design*,
Proceedings of the 41st International Conference on Machine Learning (2024); written here for the
whole-trajectory estimate on histories. -/
noncomputable def momentToGo [Fintype S] [Fintype A] (M : MDP S A ℝ) (π : HistoryPolicy available)
    {H : ℕ} (G : History S A H → ℝ) : (k t : ℕ) → History S A t → ℝ
  | 0, t, h => if ht : t = H then G (ht ▸ h) ^ 2 else 0
  | k + 1, t, h => (∑ a, (π.actionLaw t h a).toReal *
      √(∑ s, M.prob (History.last t h) a s * momentToGo M π G k (t + 1) (h, a, s))) ^ 2

/-- **Best behavior policy.** Let a Markov decision process have finitely many states $S$ and
actions $A$ and transition probabilities $P(s' \mid s, a)$, let $\pi$ be a history-dependent policy,
$H$ a horizon, $G$ a real function of the histories of $H$ transitions and $m$ the least second
moment to go. After a history $h$ of $t < H$ transitions with last state $s_t$, let
$w(a) = \pi(a \mid h) \sqrt{\sum_{s} P(s \mid s_t, a) \, m_{t+1}(h, a, s)}$; the policy $b^*$ plays
$a$ with probability $w(a) / \sum_{a'} w(a')$. Where $\sum_{a'} w(a') = 0$ it plays
$\pi(\cdot \mid h)$, by convention; there $m_t(h) = 0$ by the formula of $m$. After a history of
$t \ge H$ transitions the same formula is used with $m_{t+1} = 0$, so that $b^*$ is $\pi$ there.
Actions that are not available have probability $0$, as under $\pi$.

Source: in substance, the best behavior policy of S. Liu and S. Zhang, *Efficient policy evaluation
with offline data informed behavior policy design*, Proceedings of the 41st International Conference
on Machine Learning (2024), for the per-decision estimate, and of S. Mukherjee, J. P. Hanna and R.
Nowak, *ReVar: strengthening policy evaluation via reduced variance sampling*, Proceedings of the
38th Conference on Uncertainty in Artificial Intelligence (2022), for decision trees; written here
for the whole-trajectory estimate on histories. -/
noncomputable def bestBehavior [Fintype S] [Fintype A] (M : MDP S A ℝ)
    (π : HistoryPolicy available) {H : ℕ} (G : History S A H → ℝ) : HistoryPolicy available where
  actionLaw t h :=
    let w : A → ℝ := fun a => (π.actionLaw t h a).toReal *
      √(∑ s, M.prob (History.last t h) a s * momentToGo M π G (H - (t + 1)) (t + 1) (h, a, s))
    if hZ : ∑ a, w a = 0 then π.actionLaw t h
    else PMF.ofFintype (fun a => ENNReal.ofReal (w a / ∑ a, w a)) (by
      have hw : ∀ a, 0 ≤ w a := fun a => mul_nonneg ENNReal.toReal_nonneg (Real.sqrt_nonneg _)
      have hpos : 0 < ∑ a, w a := lt_of_le_of_ne (sum_nonneg fun a _ => hw a) (Ne.symm hZ)
      rw [← ENNReal.ofReal_sum_of_nonneg fun a _ => div_nonneg (hw a) hpos.le, ← sum_div,
        div_self hpos.ne', ENNReal.ofReal_one])
  available_mass t h a ha := by
    dsimp only
    split_ifs with hZ
    · exact π.available_mass t h a ha
    · rw [PMF.ofFintype_apply, π.available_mass t h a ha]
      simp

section Proofs

variable [Fintype S] [Fintype A]

-- the continuation second moment of an action
private noncomputable def cont (M : MDP S A ℝ) (π : HistoryPolicy available) {H : ℕ}
    (G : History S A H → ℝ) (t : ℕ) (h : History S A t) (a : A) : ℝ :=
  ∑ s, M.prob (History.last t h) a s * momentToGo M π G (H - (t + 1)) (t + 1) (h, a, s)

-- the unnormalized weight of the best behavior
private noncomputable def bw (M : MDP S A ℝ) (π : HistoryPolicy available) {H : ℕ}
    (G : History S A H → ℝ) (t : ℕ) (h : History S A t) (a : A) : ℝ :=
  (π.actionLaw t h a).toReal * √(cont M π G t h a)

variable (M : MDP S A ℝ) (π : HistoryPolicy available) {H : ℕ} (G : History S A H → ℝ)

private lemma bw_nonneg (t : ℕ) (h : History S A t) (a : A) : 0 ≤ bw M π G t h a :=
  mul_nonneg ENNReal.toReal_nonneg (Real.sqrt_nonneg _)

private lemma bestBehavior_apply (t : ℕ) (h : History S A t) (a : A) :
    (bestBehavior M π G).actionLaw t h a =
      if ∑ a, bw M π G t h a = 0 then π.actionLaw t h a
      else ENNReal.ofReal (bw M π G t h a / ∑ a, bw M π G t h a) := by
  by_cases hZ : ∑ a, bw M π G t h a = 0
  · have e : (bestBehavior M π G).actionLaw t h = π.actionLaw t h := dite_eq_left hZ
    rw [e, ite_eq_left hZ]
  · have e : (bestBehavior M π G).actionLaw t h = PMF.ofFintype
        (fun a => ENNReal.ofReal (bw M π G t h a / ∑ a, bw M π G t h a)) _ := dite_eq_right hZ
    rw [e, ite_eq_right hZ]
    rfl

private lemma bestBehavior_toReal (t : ℕ) (h : History S A t) (a : A) :
    ((bestBehavior M π G).actionLaw t h a).toReal =
      if ∑ a, bw M π G t h a = 0 then (π.actionLaw t h a).toReal
      else bw M π G t h a / ∑ a, bw M π G t h a := by
  rw [bestBehavior_apply]
  split_ifs
  exacts [rfl, ENNReal.toReal_ofReal (div_nonneg (bw_nonneg M π G t h a)
    (sum_nonneg fun a _ => bw_nonneg M π G t h a))]

-- the best behavior gives probability `0` only to actions of weight `0`
private lemma bw_eq_zero (t : ℕ) (h : History S A t) (a : A)
    (ha : (bestBehavior M π G).actionLaw t h a = 0) : bw M π G t h a = 0 := by
  have h0 := congrArg ENNReal.toReal ha
  rw [bestBehavior_toReal, ENNReal.toReal_zero] at h0
  by_cases hZ : ∑ a, bw M π G t h a = 0
  · exact (sum_eq_zero_iff_of_nonneg fun a _ => bw_nonneg M π G t h a).1 hZ a (mem_univ a)
  · simp only [hZ, ↓reduceIte] at h0
    exact (div_eq_zero_iff.1 h0).resolve_right hZ

-- the best behavior plays only actions of the target policy
private lemma bestBehavior_eq_zero (t : ℕ) (h : History S A t) (a : A)
    (ha : π.actionLaw t h a = 0) : (bestBehavior M π G).actionLaw t h a = 0 := by
  have h1 : bw M π G t h a = 0 := by simp [bw, ha]
  rw [bestBehavior_apply]
  split_ifs
  exacts [ha, by rw [h1, zero_div, ENNReal.ofReal_zero]]

private lemma momentToGo_nonneg : ∀ k t (h : History S A t), 0 ≤ momentToGo M π G k t h
  | 0, t, h => by
    change 0 ≤ dite (t = H) (fun ht => G (ht ▸ h) ^ 2) (fun _ => 0)
    split_ifs <;> positivity
  | k + 1, t, h => by
    change 0 ≤ (∑ a, (π.actionLaw t h a).toReal *
      √(∑ s, M.prob (History.last t h) a s * momentToGo M π G k (t + 1) (h, a, s))) ^ 2
    positivity

private lemma momentToGo_top (h : History S A H) : momentToGo M π G 0 H h = G h ^ 2 := by
  change dite (H = H) (fun ht => G (ht ▸ h) ^ 2) (fun _ => 0) = _
  exact dite_eq_left (rfl : H = H)

private lemma momentToGo_step {t : ℕ} (ht : t < H) (h : History S A t) :
    momentToGo M π G (H - t) t h = (∑ a, bw M π G t h a) ^ 2 := by
  rw [show H - t = H - (t + 1) + 1 by omega]
  rfl

-- the mean to go of a function of the history under the target policy
private noncomputable def meanToGo (F : History S A H → ℝ) : (k t : ℕ) → History S A t → ℝ
  | 0, t, h => if ht : t = H then F (ht ▸ h) else 0
  | k + 1, t, h => ∑ a, (π.actionLaw t h a).toReal *
      ∑ s, M.prob (History.last t h) a s * meanToGo F k (t + 1) (h, a, s)

private lemma meanToGo_top (F : History S A H → ℝ) (h : History S A H) :
    meanToGo M π F 0 H h = F h := by
  change dite (H = H) (fun ht => F (ht ▸ h)) (fun _ => 0) = _
  exact dite_eq_left (rfl : H = H)

private lemma meanToGo_step (F : History S A H → ℝ) {t : ℕ} (ht : t < H) (h : History S A t) :
    meanToGo M π F (H - t) t h = ∑ a, (π.actionLaw t h a).toReal *
      ∑ s, M.prob (History.last t h) a s * meanToGo M π F (H - (t + 1)) (t + 1) (h, a, s) := by
  rw [show H - t = H - (t + 1) + 1 by omega]
  rfl

-- Jensen's inequality for the square root under probability weights
private lemma sum_mul_sqrt_le (P x : S → ℝ) (hP : ∀ s, 0 ≤ P s) (hP1 : ∑ s, P s = 1)
    (hx : ∀ s, 0 ≤ x s) : ∑ s, P s * √(x s) ≤ √(∑ s, P s * x s) := by
  rw [Real.le_sqrt (sum_nonneg fun s _ => mul_nonneg (hP s) (Real.sqrt_nonneg _))
    (sum_nonneg fun s _ => mul_nonneg (hP s) (hx s))]
  have h := sum_mul_sq_le_sq_mul_sq univ (fun s => √(P s)) (fun s => √(P s) * √(x s))
  have e1 : ∀ s, √(P s) * (√(P s) * √(x s)) = P s * √(x s) := fun s => by
    rw [← mul_assoc, Real.mul_self_sqrt (hP s)]
  have e2 : ∀ s, √(P s) ^ 2 = P s := fun s => Real.sq_sqrt (hP s)
  have e3 : ∀ s, (√(P s) * √(x s)) ^ 2 = P s * x s := fun s => by
    rw [mul_pow, Real.sq_sqrt (hP s), Real.sq_sqrt (hx s)]
  simp only [e1, e2, e3, hP1, one_mul] at h
  exact h

-- the mean to go is at most the square root of the least second moment to go
private lemma sq_meanToGo_le (hM : M.Stochastic) :
    ∀ k t (h : History S A t), meanToGo M π G k t h ^ 2 ≤ momentToGo M π G k t h
  | 0, t, h => by
    change dite (t = H) (fun ht => G (ht ▸ h)) (fun _ => 0) ^ 2 ≤
      dite (t = H) (fun ht => G (ht ▸ h) ^ 2) (fun _ => 0)
    split_ifs <;> simp
  | k + 1, t, h => by
    have ih := sq_meanToGo_le hM k (t + 1)
    have habs : |meanToGo M π G (k + 1) t h| ≤ ∑ a, (π.actionLaw t h a).toReal *
        √(∑ s, M.prob (History.last t h) a s * momentToGo M π G k (t + 1) (h, a, s)) := by
      change |∑ a, (π.actionLaw t h a).toReal * ∑ s, M.prob (History.last t h) a s *
        meanToGo M π G k (t + 1) (h, a, s)| ≤ _
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => ?_)
      rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
      refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun s _ => ?_).trans
        (sum_mul_sqrt_le _ _ (hM.1 _ a) (hM.2 _ a) fun s => momentToGo_nonneg M π G k _ _))
      rw [abs_mul, abs_of_nonneg (hM.1 _ a s)]
      exact mul_le_mul_of_nonneg_left (Real.abs_le_sqrt (ih _)) (hM.1 _ a s)
    have hnn : 0 ≤ ∑ a, (π.actionLaw t h a).toReal *
        √(∑ s, M.prob (History.last t h) a s * momentToGo M π G k (t + 1) (h, a, s)) :=
      sum_nonneg fun a _ => mul_nonneg ENNReal.toReal_nonneg (Real.sqrt_nonneg _)
    change meanToGo M π G (k + 1) t h ^ 2 ≤ (∑ a, (π.actionLaw t h a).toReal *
      √(∑ s, M.prob (History.last t h) a s * momentToGo M π G k (t + 1) (h, a, s))) ^ 2
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) habs 2

-- Cauchy–Schwarz for the second moment of one step
private lemma sq_sum_le_sum (b p c : A → ℝ) (hb : ∀ a, 0 ≤ b a) (hb1 : ∑ a, b a = 1)
    (hc : ∀ a, 0 ≤ c a) (hz : ∀ a, b a = 0 → p a * √(c a) = 0) :
    (∑ a, p a * √(c a)) ^ 2 ≤ ∑ a, b a * ((p a / b a) ^ 2 * c a) := by
  have e : ∀ a, b a * ((p a / b a) ^ 2 * c a) = (p a * √(c a)) ^ 2 / b a := fun a => by
    rcases eq_or_ne (b a) 0 with h0 | h0
    · simp [h0]
    · rw [mul_pow, Real.sq_sqrt (hc a)]
      field_simp
  have h := sum_mul_sq_le_sq_mul_sq univ (fun a => √(b a)) (fun a => p a * √(c a) / √(b a))
  have e1 : ∀ a, √(b a) * (p a * √(c a) / √(b a)) = p a * √(c a) := fun a => by
    rcases eq_or_ne (b a) 0 with h0 | h0
    · rw [hz a h0, h0, Real.sqrt_zero, zero_mul]
    · have : 0 < √(b a) := Real.sqrt_pos.2 (lt_of_le_of_ne (hb a) (Ne.symm h0))
      field_simp
  have e2 : ∀ a, √(b a) ^ 2 = b a := fun a => Real.sq_sqrt (hb a)
  have e3 : ∀ a, (p a * √(c a) / √(b a)) ^ 2 = (p a * √(c a)) ^ 2 / b a := fun a => by
    rw [div_pow, Real.sq_sqrt (hb a)]
  simp only [e1, e2, e3, hb1, one_mul] at h
  simpa only [e] using h

variable [DecidableEq S] (hM : M.Stochastic)

private lemma law_zero (b : HistoryPolicy available) (s₀ s : S) :
    (law M hM b s₀ 0 s).toReal = if s = s₀ then 1 else 0 := by
  rw [law_toReal_apply]
  by_cases hs : s = s₀ <;> simp [weight, factors, History.origin, hs]

private lemma sum_law_zero (b : HistoryPolicy available) (s₀ : S) (f : History S A 0 → ℝ) :
    ∑ x, (law M hM b s₀ 0 x).toReal * f x = f s₀ := by
  rw [sum_eq_single_of_mem (s₀ : History S A 0) (mem_univ _) fun x _ hx => by
    rw [law_zero M hM b s₀ x, ite_eq_right hx, zero_mul]]
  rw [law_zero M hM b s₀ s₀, ite_eq_left rfl, one_mul]

private lemma sum_law (b : HistoryPolicy available) (s₀ : S) (t : ℕ) :
    ∑ h, (law M hM b s₀ t h).toReal = 1 := by
  rw [← ENNReal.toReal_sum fun h _ => PMF.apply_ne_top _ h]
  have h1 := (law M hM b s₀ t).tsum_coe
  rw [tsum_fintype] at h1
  rw [h1, ENNReal.toReal_one]

-- the mean of a function of the history under the target policy is its mean to go at the start
private lemma sum_law_meanToGo (s₀ : S) (F : History S A H → ℝ) : ∀ t, t ≤ H →
    ∑ h, (law M hM π s₀ t h).toReal * meanToGo M π F (H - t) t h = meanToGo M π F H 0 s₀
  | 0, _ => by
    rw [sum_law_zero M hM π s₀ (fun x => meanToGo M π F (H - 0) 0 x)]
    rfl
  | t + 1, ht => by
    rw [← sum_law_meanToGo s₀ F t (by omega)]
    refine (sum_law_succ_mul M hM π s₀ t
      (fun x a s => meanToGo M π F (H - (t + 1)) (t + 1) (x, a, s))).trans ?_
    refine sum_congr rfl fun x _ => ?_
    rw [meanToGo_step M π F (by omega : t < H) x]

-- the importance-weighted mean to go under a behavior of the class is constant in time
private lemma sum_law_isWeight_meanToGo (b : HistoryPolicy available) (s₀ : S)
    (hb : ∀ t h a, b.actionLaw t h a = 0 → (bestBehavior M π G).actionLaw t h a = 0) :
    ∀ t, t ≤ H → ∑ h, (law M hM b s₀ t h).toReal *
      (isWeight π b t h * meanToGo M π G (H - t) t h) = meanToGo M π G H 0 s₀
  | 0, _ => by
    rw [sum_law_zero M hM b s₀ (fun x => isWeight π b 0 x * meanToGo M π G (H - 0) 0 x)]
    exact one_mul _
  | t + 1, ht => by
    rw [← sum_law_isWeight_meanToGo b s₀ hb t (by omega)]
    refine (sum_law_succ_mul M hM b s₀ t (fun x a s => isWeight π b (t + 1) (x, a, s) *
      meanToGo M π G (H - (t + 1)) (t + 1) (x, a, s))).trans ?_
    refine sum_congr rfl fun x _ => ?_
    congr 1
    rw [meanToGo_step M π G (by omega : t < H) x, mul_sum]
    refine sum_congr rfl fun a _ => ?_
    change (b.actionLaw t x a).toReal * ∑ s, M.prob (History.last t x) a s *
      (isWeight π b t x * ((π.actionLaw t x a).toReal / (b.actionLaw t x a).toReal) *
        meanToGo M π G (H - (t + 1)) (t + 1) (x, a, s)) = _
    rcases eq_or_ne (b.actionLaw t x a).toReal 0 with h0 | h0
    · have hb0 : b.actionLaw t x a = 0 :=
        (ENNReal.toReal_eq_zero_iff _).1 h0 |>.resolve_right (PMF.apply_ne_top _ _)
      have hbw := bw_eq_zero M π G t x a (hb t x a hb0)
      rw [h0, zero_mul]
      rcases mul_eq_zero.1 hbw with hπ | hc
      · rw [hπ, zero_mul, mul_zero]
      · have hc0 : cont M π G t x a = 0 := by
          have := Real.sqrt_eq_zero'.1 hc
          exact le_antisymm this (sum_nonneg fun s _ =>
            mul_nonneg (hM.1 _ a s) (momentToGo_nonneg M π G _ _ _))
        have hterm := (sum_eq_zero_iff_of_nonneg fun s _ =>
          mul_nonneg (hM.1 _ a s) (momentToGo_nonneg M π G _ _ _)).1 hc0
        have : ∑ s, M.prob (History.last t x) a s *
            meanToGo M π G (H - (t + 1)) (t + 1) (x, a, s) = 0 := by
          refine sum_eq_zero fun s hs => ?_
          rcases mul_eq_zero.1 (hterm s hs) with hP | hm
          · rw [hP, zero_mul]
          · have hV := sq_meanToGo_le M π G hM (H - (t + 1)) (t + 1) (x, a, s)
            rw [hm] at hV
            rw [pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm hV (sq_nonneg _)), mul_zero]
        rw [this, mul_zero, mul_zero]
    · rw [mul_sum, mul_sum, mul_sum]
      refine sum_congr rfl fun s _ => ?_
      field_simp

-- the importance-weighted least second moment to go under a behavior of the class grows in time
private lemma le_sum_law_secondMoment (b : HistoryPolicy available) (s₀ : S)
    (hb : ∀ t h a, b.actionLaw t h a = 0 → (bestBehavior M π G).actionLaw t h a = 0) :
    ∀ t, t ≤ H → momentToGo M π G H 0 s₀ ≤ ∑ h, (law M hM b s₀ t h).toReal *
      (isWeight π b t h ^ 2 * momentToGo M π G (H - t) t h)
  | 0, _ => by
    rw [sum_law_zero M hM b s₀ (fun x => isWeight π b 0 x ^ 2 * momentToGo M π G (H - 0) 0 x)]
    exact (by simp : momentToGo M π G H 0 s₀ ≤ 1 ^ 2 * momentToGo M π G (H - 0) 0 s₀)
  | t + 1, ht => by
    refine (le_sum_law_secondMoment b s₀ hb t (by omega)).trans (le_of_le_of_eq ?_
      (sum_law_succ_mul M hM b s₀ t (fun x a s => isWeight π b (t + 1) (x, a, s) ^ 2 *
        momentToGo M π G (H - (t + 1)) (t + 1) (x, a, s))).symm)
    refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    rw [momentToGo_step M π G (by omega : t < H) x]
    have key := sq_sum_le_sum (fun a => (b.actionLaw t x a).toReal)
      (fun a => (π.actionLaw t x a).toReal) (cont M π G t x)
      (fun a => ENNReal.toReal_nonneg) ((isRowStochastic_ofPMF fun _ : S => b.actionLaw t x).2 s₀)
      (fun a => sum_nonneg fun s _ => mul_nonneg (hM.1 _ a s) (momentToGo_nonneg M π G _ _ _))
      (fun a h0 => bw_eq_zero M π G t x a (hb t x a
        ((ENNReal.toReal_eq_zero_iff _).1 h0 |>.resolve_right (PMF.apply_ne_top _ _))))
    calc isWeight π b t x ^ 2 * (∑ a, bw M π G t x a) ^ 2
        ≤ isWeight π b t x ^ 2 * ∑ a, (b.actionLaw t x a).toReal *
          (((π.actionLaw t x a).toReal / (b.actionLaw t x a).toReal) ^ 2 *
            cont M π G t x a) := mul_le_mul_of_nonneg_left key (sq_nonneg _)
      _ = _ := by
        rw [mul_sum]
        refine sum_congr rfl fun a _ => ?_
        change _ = (b.actionLaw t x a).toReal * ∑ s, M.prob (History.last t x) a s *
          ((isWeight π b t x * ((π.actionLaw t x a).toReal / (b.actionLaw t x a).toReal)) ^ 2 *
            momentToGo M π G (H - (t + 1)) (t + 1) (x, a, s))
        simp only [cont, mul_sum]
        refine sum_congr rfl fun s _ => ?_
        ring

-- the best behavior attains the bound of one step
omit [DecidableEq S] in
include hM in
private lemma sq_sum_bw_eq (t : ℕ) (x : History S A t) :
    (∑ a, bw M π G t x a) ^ 2 = ∑ a, ((bestBehavior M π G).actionLaw t x a).toReal *
      (((π.actionLaw t x a).toReal / ((bestBehavior M π G).actionLaw t x a).toReal) ^ 2 *
        cont M π G t x a) := by
  have hc : ∀ a, 0 ≤ cont M π G t x a := fun a =>
    sum_nonneg fun s _ => mul_nonneg (hM.1 _ a s) (momentToGo_nonneg M π G _ _ _)
  have hsq : ∀ a, (π.actionLaw t x a).toReal ^ 2 * cont M π G t x a = bw M π G t x a ^ 2 :=
    fun a => by rw [bw, mul_pow, Real.sq_sqrt (hc a)]
  simp only [bestBehavior_toReal]
  by_cases hZ : ∑ a, bw M π G t x a = 0
  · have h0 := (sum_eq_zero_iff_of_nonneg fun a _ => bw_nonneg M π G t x a).1 hZ
    simp only [hZ, ↓reduceIte]
    rw [sq, zero_mul]
    refine (sum_eq_zero fun a _ => ?_).symm
    rcases eq_or_ne (π.actionLaw t x a).toReal 0 with hπ | hπ
    · rw [hπ, zero_mul]
    · have hca : cont M π G t x a = 0 := by
        have := hsq a
        rw [h0 a (mem_univ a), zero_pow two_ne_zero] at this
        exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero 2 hπ)
      rw [hca, mul_zero, mul_zero]
  · simp only [hZ, ↓reduceIte]
    have hpos : 0 < ∑ a, bw M π G t x a :=
      lt_of_le_of_ne (sum_nonneg fun a _ => bw_nonneg M π G t x a) (Ne.symm hZ)
    have e : ∀ a, bw M π G t x a / (∑ a, bw M π G t x a) *
        (((π.actionLaw t x a).toReal / (bw M π G t x a / ∑ a, bw M π G t x a)) ^ 2 *
          cont M π G t x a) = bw M π G t x a * ∑ a, bw M π G t x a := fun a => by
      set Z := ∑ a, bw M π G t x a
      rcases eq_or_ne (bw M π G t x a) 0 with h0 | h0
      · rw [h0]; simp
      · have h3 : ((π.actionLaw t x a).toReal / (bw M π G t x a / Z)) ^ 2 *
            cont M π G t x a = Z ^ 2 := by
          rw [div_div_eq_mul_div, div_pow, mul_pow, div_mul_eq_mul_div, mul_right_comm, hsq a]
          field_simp
        rw [h3]
        field_simp
    rw [sum_congr rfl fun a _ => e a, ← sum_mul, sq]

-- the best behavior attains the least second moment
private lemma eq_sum_law_secondMoment_best (s₀ : S) :
    ∀ t, t ≤ H → momentToGo M π G H 0 s₀ = ∑ h, (law M hM (bestBehavior M π G) s₀ t h).toReal *
      (isWeight π (bestBehavior M π G) t h ^ 2 * momentToGo M π G (H - t) t h)
  | 0, _ => by
    rw [sum_law_zero M hM _ s₀ (fun x => isWeight π _ 0 x ^ 2 * momentToGo M π G (H - 0) 0 x)]
    simp [isWeight]
  | t + 1, ht => by
    refine (eq_sum_law_secondMoment_best s₀ t (by omega)).trans (Eq.trans ?_
      (sum_law_succ_mul M hM _ s₀ t (fun x a s => isWeight π (bestBehavior M π G) (t + 1)
        (x, a, s) ^ 2 * momentToGo M π G (H - (t + 1)) (t + 1) (x, a, s))).symm)
    refine sum_congr rfl fun x _ => congrArg _ ?_
    rw [momentToGo_step M π G (by omega : t < H) x, sq_sum_bw_eq M π G hM t x, mul_sum]
    refine sum_congr rfl fun a _ => ?_
    simp only [cont, mul_sum]
    refine sum_congr rfl fun s _ => ?_
    change _ = _ * (M.prob (History.last t x) a s * ((isWeight π (bestBehavior M π G) t x *
      ((π.actionLaw t x a).toReal / ((bestBehavior M π G).actionLaw t x a).toReal)) ^ 2 *
        momentToGo M π G (H - (t + 1)) (t + 1) (x, a, s)))
    ring

-- under deterministic transitions, a sum against a row is the value at its successor
omit [Fintype A] [DecidableEq S] in
include hM in
private lemma sum_prob_det (hdet : ∀ s a, ∃ s', M.prob s a s' = 1) (s : S) (a : A) :
    ∃ s', ∀ f : S → ℝ, ∑ s'', M.prob s a s'' * f s'' = f s' := by
  classical
  obtain ⟨s', hs'⟩ := hdet s a
  refine ⟨s', fun f => ?_⟩
  have hrest : ∀ s'' ∈ univ, s'' ≠ s' → M.prob s a s'' = 0 := by
    intro s'' _ hne
    have h1 := hM.2 s a
    rw [← add_sum_erase _ _ (mem_univ s'), hs'] at h1
    have h2 : ∑ x ∈ univ.erase s', M.prob s a x = 0 := by linarith
    exact (sum_eq_zero_iff_of_nonneg fun x _ => hM.1 s a x).1 h2 s'' (mem_erase.2 ⟨hne, mem_univ _⟩)
  rw [sum_eq_single_of_mem s' (mem_univ _) fun s'' h hne => by rw [hrest s'' h hne, zero_mul],
    hs', one_mul]

-- under deterministic transitions, the root of the least second moment is the mean of `|G|`
omit [DecidableEq S] in
include hM in
private lemma sqrt_momentToGo (hdet : ∀ s a, ∃ s', M.prob s a s' = 1) :
    ∀ k t (h : History S A t), √(momentToGo M π G k t h) = meanToGo M π (fun h => |G h|) k t h
  | 0, t, h => by
    change √(dite (t = H) (fun ht => G (ht ▸ h) ^ 2) (fun _ => 0)) =
      dite (t = H) (fun ht => |G (ht ▸ h)|) (fun _ => 0)
    split_ifs
    · exact Real.sqrt_sq_eq_abs _
    · exact Real.sqrt_zero
  | k + 1, t, h => by
    change √((∑ a, (π.actionLaw t h a).toReal *
      √(∑ s, M.prob (History.last t h) a s * momentToGo M π G k (t + 1) (h, a, s))) ^ 2) =
      ∑ a, (π.actionLaw t h a).toReal * ∑ s, M.prob (History.last t h) a s *
        meanToGo M π (fun h => |G h|) k (t + 1) (h, a, s)
    rw [Real.sqrt_sq (sum_nonneg fun a _ => mul_nonneg ENNReal.toReal_nonneg (Real.sqrt_nonneg _))]
    refine sum_congr rfl fun a _ => ?_
    obtain ⟨s', hs'⟩ := sum_prob_det M hM hdet (History.last t h) a
    rw [hs' (fun s => momentToGo M π G k (t + 1) (h, a, s)),
      hs' (fun s => meanToGo M π (fun h => |G h|) k (t + 1) (h, a, s)),
      sqrt_momentToGo hdet k (t + 1)]

end Proofs

variable [Fintype S] [Fintype A] [DecidableEq S]

/-- **Among a class of behavior policies that contains the best behavior policy $b^*$ and every
policy that plays all actions of $\pi$, the importance-sampling estimate $\rho G$ has mean
$E_\pi[G]$, and $b^*$ gives it the least second moment $m_0(s_0)$ and the least variance
$m_0(s_0) - E_\pi[G]^2$.** Let a Markov decision process have finitely many states $S$ and actions
$A$ and transition probabilities $P(s' \mid s, a) \ge 0$ summing to $1$ over $s'$, let $\pi$ be a
history-dependent target policy, $s_0$ a start state, $H$ a horizon and $G$ a real function of the
histories of $H$ transitions. For a history-dependent behavior policy $b$, let $\rho_b$ be the
importance weight $\prod_{j < H} \pi(a_j \mid h_j) / b(a_j \mid h_j)$ of a history of $H$
transitions (with $x / 0 = 0$), and let $E_b$ and $\mathrm{Var}_b$ be the mean and the variance
under the law of that history when $b$ plays from $s_0$. Let $m_0(s_0)$ be the least second moment
to go and $b^*$ the best behavior policy. Let $C$ be the set of behavior policies $b$ with
$b(a \mid h) > 0$ whenever $b^*(a \mid h) > 0$. Then:

1. $b^* \in C$;
2. every $b$ with $b(a \mid h) > 0$ whenever $\pi(a \mid h) > 0$ belongs to $C$;
3. for every $b \in C$, $E_b[\rho_b G] = E_\pi[G]$;
4. for every $b \in C$, $E_b[(\rho_b G)^2] \ge E_{b^*}[(\rho_{b^*} G)^2]$;
5. $E_{b^*}[(\rho_{b^*} G)^2] = m_0(s_0)$;
6. for every $b \in C$, $\mathrm{Var}_b[\rho_b G] \ge \mathrm{Var}_{b^*}[\rho_{b^*} G]$;
7. $\mathrm{Var}_{b^*}[\rho_{b^*} G] = m_0(s_0) - E_\pi[G]^2$.

Source: in substance, a best behavior policy proportional to $\pi$ times the square root of the
second moment to go, obtained by a backward recursion, is in S. Liu and S. Zhang, *Efficient policy
evaluation with offline data informed behavior policy design*, Proceedings of the 41st International
Conference on Machine Learning (2024), for the per-decision estimate, and in S. Mukherjee, J. P.
Hanna and R. Nowak, *ReVar: strengthening policy evaluation via reduced variance sampling*,
Proceedings of the 38th Conference on Uncertainty in Artificial Intelligence (2022), for decision
trees; the case of one step with deterministic transitions, where $b^*$ is proportional to
$\pi |G|$, is in substance the optimal proposal of H. Kahn and A. W. Marshall, *Methods of reducing
sample size in Monte Carlo computations*, Journal of the Operations Research Society of America 1
(1953). Derived here: the whole-trajectory estimate on histories, the class $C$, and the proofs. -/
theorem isMinOn_secondMoment_bestBehavior (M : MDP S A ℝ) (hM : M.Stochastic)
    (π : HistoryPolicy available) (s₀ : S) {H : ℕ} (G : History S A H → ℝ) :
    let C := {b : HistoryPolicy available |
      ∀ t h a, b.actionLaw t h a = 0 → (bestBehavior M π G).actionLaw t h a = 0}
    bestBehavior M π G ∈ C ∧
    (∀ b : HistoryPolicy available,
      (∀ t h a, π.actionLaw t h a ≠ 0 → b.actionLaw t h a ≠ 0) → b ∈ C) ∧
    (∀ b ∈ C, expectation (fun h => (law M hM b s₀ H h).toReal)
      (fun h => isWeight π b H h * G h) = expectation (fun h => (law M hM π s₀ H h).toReal) G) ∧
    IsMinOn (fun b => expectation (fun h => (law M hM b s₀ H h).toReal)
      (fun h => (isWeight π b H h * G h) ^ 2)) C (bestBehavior M π G) ∧
    expectation (fun h => (law M hM (bestBehavior M π G) s₀ H h).toReal)
      (fun h => (isWeight π (bestBehavior M π G) H h * G h) ^ 2) = momentToGo M π G H 0 s₀ ∧
    IsMinOn (fun b => variance (fun h => (law M hM b s₀ H h).toReal)
      (fun h => isWeight π b H h * G h)) C (bestBehavior M π G) ∧
    variance (fun h => (law M hM (bestBehavior M π G) s₀ H h).toReal)
      (fun h => isWeight π (bestBehavior M π G) H h * G h) =
      momentToGo M π G H 0 s₀ - expectation (fun h => (law M hM π s₀ H h).toReal) G ^ 2 := by
  intro C
  have hmem : bestBehavior M π G ∈ C := fun _ _ _ h => h
  have hunb : ∀ b ∈ C, expectation (fun h => (law M hM b s₀ H h).toReal)
      (fun h => isWeight π b H h * G h) = expectation (fun h => (law M hM π s₀ H h).toReal) G := by
    intro b hb
    have h1 := sum_law_isWeight_meanToGo M π G hM b s₀ hb H le_rfl
    have h2 := sum_law_meanToGo M π hM s₀ G H le_rfl
    simp only [Nat.sub_self, meanToGo_top] at h1 h2
    exact h1.trans h2.symm
  have hsm : ∀ b : HistoryPolicy available, expectation (fun h => (law M hM b s₀ H h).toReal)
      (fun h => (isWeight π b H h * G h) ^ 2) = ∑ h, (law M hM b s₀ H h).toReal *
        (isWeight π b H h ^ 2 * momentToGo M π G (H - H) H h) := fun b => by
    refine sum_congr rfl fun h _ => ?_
    dsimp only
    rw [Nat.sub_self, momentToGo_top, mul_pow]
  have hbest : expectation (fun h => (law M hM (bestBehavior M π G) s₀ H h).toReal)
      (fun h => (isWeight π (bestBehavior M π G) H h * G h) ^ 2) = momentToGo M π G H 0 s₀ := by
    rw [hsm]
    exact (eq_sum_law_secondMoment_best M π G hM s₀ H le_rfl).symm
  have hle : ∀ b ∈ C, momentToGo M π G H 0 s₀ ≤ expectation (fun h => (law M hM b s₀ H h).toReal)
      (fun h => (isWeight π b H h * G h) ^ 2) := fun b hb => by
    rw [hsm]
    exact le_sum_law_secondMoment M π G hM b s₀ hb H le_rfl
  have hvar : ∀ b ∈ C, variance (fun h => (law M hM b s₀ H h).toReal)
      (fun h => isWeight π b H h * G h) = expectation (fun h => (law M hM b s₀ H h).toReal)
        (fun h => (isWeight π b H h * G h) ^ 2) -
        expectation (fun h => (law M hM π s₀ H h).toReal) G ^ 2 := fun b hb => by
    rw [variance_eq_sub (sum_law M hM b s₀ H), hunb b hb]
  refine ⟨hmem, fun b hb t h a h0 => bestBehavior_eq_zero M π G t h a
    (by_contra fun hne => hb t h a hne h0), hunb, isMinOn_iff.2 fun b hb => ?_, hbest,
    isMinOn_iff.2 fun b hb => ?_, ?_⟩
  · rw [hbest]
    exact hle b hb
  · rw [hvar _ hmem, hvar b hb, hbest]
    exact sub_le_sub_right (hle b hb) _
  · rw [hvar _ hmem, hbest]

/-- **With deterministic transitions, the least second moment is $E_\pi[|G|]^2$, so the least
variance of the importance-sampling estimate is $E_\pi[|G|]^2 - E_\pi[G]^2$, and it is $0$ when $G$
has one sign.** Let a Markov decision process have finitely many states $S$ and actions $A$ and
transition probabilities $P(s' \mid s, a) \ge 0$ summing to $1$ over $s'$, let $\pi$ be a
history-dependent target policy, $s_0$ a start state, $H$ a horizon and $G$ a real function of the
histories of $H$ transitions. For a history-dependent behavior policy $b$, let $\rho_b$ be the
importance weight $\prod_{j < H} \pi(a_j \mid h_j) / b(a_j \mid h_j)$ of a history of $H$
transitions (with $x / 0 = 0$), and let $E_b$ and $\mathrm{Var}_b$ be the mean and the variance
under the law of that history when $b$ plays from $s_0$. Let $m_0(s_0)$ be the least second moment
to go and $b^*$ the best behavior policy. Assume that every transition is deterministic: for every
state $s$ and action $a$ some state $s'$ has $P(s' \mid s, a) = 1$. Then:

1. $m_0(s_0) = E_\pi[|G|]^2$;
2. $\mathrm{Var}_{b^*}[\rho_{b^*} G] = E_\pi[|G|]^2 - E_\pi[G]^2$;
3. if $G \ge 0$ at every history of $H$ transitions, or $G \le 0$ at every such history, then
   $\mathrm{Var}_{b^*}[\rho_{b^*} G] = 0$.

Source: in substance, that with deterministic transitions and returns of one sign a behavior policy
with variance $0$ exists is in J. P. Hanna, P. S. Thomas, P. Stone and S. Niekum, *Data-efficient
policy evaluation through behavior policy search*, Proceedings of the 34th International Conference
on Machine Learning (2017). Derived here: items 1 and 2, returns of both signs, and the proofs. -/
theorem momentToGo_of_deterministic (M : MDP S A ℝ) (hM : M.Stochastic)
    (hdet : ∀ s a, ∃ s', M.prob s a s' = 1) (π : HistoryPolicy available) (s₀ : S) {H : ℕ}
    (G : History S A H → ℝ) :
    momentToGo M π G H 0 s₀ =
      expectation (fun h => (law M hM π s₀ H h).toReal) (fun h => |G h|) ^ 2 ∧
    variance (fun h => (law M hM (bestBehavior M π G) s₀ H h).toReal)
      (fun h => isWeight π (bestBehavior M π G) H h * G h) =
      expectation (fun h => (law M hM π s₀ H h).toReal) (fun h => |G h|) ^ 2 -
        expectation (fun h => (law M hM π s₀ H h).toReal) G ^ 2 ∧
    ((∀ h, 0 ≤ G h) ∨ (∀ h, G h ≤ 0) →
      variance (fun h => (law M hM (bestBehavior M π G) s₀ H h).toReal)
        (fun h => isWeight π (bestBehavior M π G) H h * G h) = 0) := by
  have h1 : momentToGo M π G H 0 s₀ =
      expectation (fun h => (law M hM π s₀ H h).toReal) (fun h => |G h|) ^ 2 := by
    have h2 := sum_law_meanToGo M π hM s₀ (fun h => |G h|) H le_rfl
    simp only [Nat.sub_self, meanToGo_top] at h2
    rw [← Real.sq_sqrt (momentToGo_nonneg M π G H 0 s₀), sqrt_momentToGo M π G hM hdet]
    exact congrArg (· ^ 2) h2.symm
  have hv := (isMinOn_secondMoment_bestBehavior M hM π s₀ G).2.2.2.2.2.2
  refine ⟨h1, by rw [hv, h1], fun hsign => ?_⟩
  rw [hv, h1, sub_eq_zero]
  rcases hsign with hs | hs
  · congr 1
    exact sum_congr rfl fun h _ => by dsimp only; rw [abs_of_nonneg (hs h)]
  · have e : expectation (fun h => (law M hM π s₀ H h).toReal) (fun h => |G h|) =
        -expectation (fun h => (law M hM π s₀ H h).toReal) G := by
      unfold expectation
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun h _ => by dsimp only; rw [abs_of_nonpos (hs h), mul_neg]
    rw [e, neg_sq]

/-- **With random transitions, the least variance of the importance-sampling estimate can be
positive for a nonnegative return: with one action and a return $0$ or $2$ with probability $1/2$
each, the least second moment is $2$, while $E_\pi[|G|]^2 = 1$, and the least variance is $1$.**
There is a Markov decision process with the two states false and true, one action, and transition
probabilities $P(s' \mid s, a) = 1/2$, a target policy $\pi$ and a return $G \ge 0$ on the histories
of one transition such that, from the start state false, the least second moment to go is $2$,
$E_\pi[|G|] = 1$ and the best behavior policy $b^*$ gives the importance-sampling estimate the
variance $1$. A behavior policy chooses only the actions; with one action it is the target policy
itself, and the randomness of the transitions stays.

Source: derived here. -/
theorem exists_least_variance_pos :
    ∃ (M : MDP Bool Unit ℝ) (hM : M.Stochastic)
      (π : HistoryPolicy fun _ : Bool => (Set.univ : Set Unit)) (G : History Bool Unit 1 → ℝ),
      (∀ h, 0 ≤ G h) ∧ momentToGo M π G 1 0 false = 2 ∧
      expectation (fun h => (law M hM π false 1 h).toReal) (fun h => |G h|) = 1 ∧
      variance (fun h => (law M hM (bestBehavior M π G) false 1 h).toReal)
        (fun h => isWeight π (bestBehavior M π G) 1 h * G h) = 1 := by
  let M : MDP Bool Unit ℝ := ⟨fun _ _ => 0, fun _ _ _ => 1 / 2⟩
  have hM : M.Stochastic := ⟨fun _ _ _ => by norm_num [M], fun _ _ => by
    simp only [M, Fintype.sum_bool]; norm_num⟩
  let π : HistoryPolicy fun _ : Bool => (Set.univ : Set Unit) :=
    ⟨fun _ _ => PMF.pure (), fun _ _ _ ha => (ha (Set.mem_univ _)).elim⟩
  let G : History Bool Unit 1 → ℝ := fun h => if h.2.2 then 2 else 0
  have hG : ∀ h, 0 ≤ G h := fun h => by simp only [G]; split_ifs <;> norm_num
  have hm : momentToGo M π G 1 0 false = 2 := by
    change (∑ a : Unit, ((PMF.pure ()) a).toReal * √(∑ s : Bool, (1 / 2 : ℝ) *
      momentToGo M π G 0 1 (false, a, s))) ^ 2 = 2
    simp only [momentToGo_top, Fintype.sum_bool, Fintype.univ_unit, sum_singleton,
      PMF.pure_apply, ↓reduceIte, ENNReal.toReal_one, one_mul, G]
    norm_num
  have hE : ∀ F : History Bool Unit 1 → ℝ, expectation (fun h => (law M hM π false 1 h).toReal) F =
      (F (false, (), true) + F (false, (), false)) / 2 := by
    intro F
    refine (sum_law_succ_mul M hM π false 0 (fun x a s => F (x, a, s))).trans ?_
    rw [sum_law_zero M hM π false (fun x => ∑ a, (π.actionLaw 0 x a).toReal *
      ∑ s, M.prob (History.last 0 x) a s * F (x, a, s))]
    change ∑ a : Unit, ((PMF.pure ()) a).toReal * ∑ s : Bool, (1 / 2 : ℝ) * F (false, a, s) = _
    simp only [Fintype.sum_bool, Fintype.univ_unit, sum_singleton, PMF.pure_apply, ↓reduceIte,
      ENNReal.toReal_one, one_mul]
    ring
  have hv := (isMinOn_secondMoment_bestBehavior M hM π false G).2.2.2.2.2.2
  refine ⟨M, hM, π, G, hG, hm, ?_, ?_⟩
  · rw [hE]
    norm_num [G]
  · rw [hv, hm, hE]
    norm_num [G]

end Cslib.Algorithms.Lean.MarkovDecision.BestBehavior
