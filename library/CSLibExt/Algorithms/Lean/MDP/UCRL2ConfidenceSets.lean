/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.RobustL1Ball
public import CSLibExt.Algorithms.Lean.MDP.HistoryPolicy

/-!
# Confidence sets and extended value iteration of UCRL2

UCRL2 learns in an unknown MDP with nonempty finite state and action sets, rewards in $[0, 1]$
and a confidence parameter $\delta \in (0, 1)$, in episodes. At the start $t_k$ of an episode it
forms from the history the counts $N_k(s, a)$, the empirical rewards $\hat r_k(s, a)$
and laws $\hat p_k(\cdot \mid s, a)$, normalized by $\max\{1, N_k(s, a)\}$, and the set
$\mathcal{M}_k$ of plausible MDPs, whose rewards lie within
$\sqrt{7 \log(2 S A t_k / \delta) / (2 \max\{1, N_k\})}$ of the empirical ones and whose laws lie
within $\ell^1$ distance $\sqrt{14 S \log(2 A t_k / \delta) / \max\{1, N_k\}}$ of the empirical
laws. A history of $t$ steps is a `History` whose actions carry the observed rewards, and the
current time is $t_k = t + 1$.

Extended value iteration searches $\mathcal{M}_k$ for an optimistic MDP and policy: with $u_0 = 0$,
$u_{i+1}(s) = \max_a \{\tilde r(s, a) + \max_{q} \sum_{s'} q(s') u_i(s')\}$, with the largest
plausible rewards $\tilde r$ and $q$ ranging over the plausible laws, until the span of
$u_{i+1} - u_i$ is below $\varepsilon$. The inner maximum moves probability $\beta/2$ to a state of
largest value from the state of least value on the support, when that state carries at least
$\beta/2$.

* `visitCount`, `rewardSum`, `transitionCount`, `empiricalReward`, `empiricalLaw`: the statistics.
* `rewardRadius`, `transitionRadius`, `plausibleMDPs`: the confidence sets, with the $\ell^1$ balls
  `lawsNear`.
* `bestNext`, `bestNext_bounds`: the inner maximum.
* `extendedValueIteration`, `EVIStops`, `IsEVIChoice`, `optimisticReward`, `evi`: extended value
  iteration.

## References

* T. Jaksch, R. Ortner and P. Auer, *Near-optimal regret bounds for reinforcement learning*, Journal
  of Machine Learning Research 11 (2010), 1563–1600, Section 3 with Figure 1, (3) and (4); Section
  3.1 with Figure 2 and (5).
-/

@[expose] public section

open Finset
open scoped Pointwise

namespace Cslib.Algorithms.Lean.MarkovDecision.UCRL2

open RobustL1Ball (lawsNear worstNext worstNext_bounds)

universe u

variable {S A : Type u} [DecidableEq S] [DecidableEq A]

/-! ### Statistics of a history -/

/-- **Visit counts.** For a history $h$ of $t$ steps, each recording a state $s_\tau$, an action
$a_\tau$, a reward $r_\tau$ and the next state $s_{\tau+1}$, the number $N(s, a)$ of steps
$\tau < t$ with $(s_\tau, a_\tau) = (s, a)$.

Source: T. Jaksch, R. Ortner and P. Auer, *Near-optimal regret bounds for reinforcement learning*,
Journal of Machine Learning Research 11 (2010), 1563–1600, Section 3, Figure 1, in substance. -/
def visitCount : (t : ℕ) → History S (A × ℝ) t → S → A → ℕ
  | 0, _, _, _ => 0
  | t + 1, h, s, a => visitCount t h.1 s a +
      if History.last t h.1 = s ∧ h.2.1.1 = a then 1 else 0

/-- **Reward sums.** For a history $h$ of $t$ steps, each recording a state $s_\tau$, an action
$a_\tau$, a reward $r_\tau$ and the next state $s_{\tau+1}$, the sum of the rewards $r_\tau$ of the
steps $\tau < t$ with $(s_\tau, a_\tau) = (s, a)$.

Source: T. Jaksch, R. Ortner and P. Auer, *Near-optimal regret bounds for reinforcement learning*,
Journal of Machine Learning Research 11 (2010), 1563–1600, Section 3, Figure 1, in substance. -/
noncomputable def rewardSum : (t : ℕ) → History S (A × ℝ) t → S → A → ℝ
  | 0, _, _, _ => 0
  | t + 1, h, s, a => rewardSum t h.1 s a +
      if History.last t h.1 = s ∧ h.2.1.1 = a then h.2.1.2 else 0

/-- **Transition counts.** For a history $h$ of $t$ steps, each recording a state $s_\tau$, an
action $a_\tau$, a reward $r_\tau$ and the next state $s_{\tau+1}$, the number of steps $\tau < t$
with $(s_\tau, a_\tau, s_{\tau+1}) = (s, a, s')$.

Source: T. Jaksch, R. Ortner and P. Auer, *Near-optimal regret bounds for reinforcement learning*,
Journal of Machine Learning Research 11 (2010), 1563–1600, Section 3, Figure 1, in substance. -/
def transitionCount : (t : ℕ) → History S (A × ℝ) t → S → A → S → ℕ
  | 0, _, _, _, _ => 0
  | t + 1, h, s, a, s' => transitionCount t h.1 s a s' +
      if History.last t h.1 = s ∧ h.2.1.1 = a ∧ h.2.2 = s' then 1 else 0

/-- **Empirical mean reward.** For a history of $t$ steps, $\hat r(s, a)$ is the sum of the rewards
of the pair $(s, a)$ divided by $\max\{1, N(s, a)\}$.

Source: T. Jaksch, R. Ortner and P. Auer, *Near-optimal regret bounds for reinforcement learning*,
Journal of Machine Learning Research 11 (2010), 1563–1600, Section 3, Figure 1, in substance. -/
noncomputable def empiricalReward (t : ℕ) (h : History S (A × ℝ) t) (s : S) (a : A) : ℝ :=
  rewardSum t h s a / (max 1 (visitCount t h s a) : ℕ)

/-- **Empirical transition law.** For a history of $t$ steps, $\hat p(s' \mid s, a)$ is the number
of transitions from $(s, a)$ to $s'$ divided by $\max\{1, N(s, a)\}$; it is $0$ for a pair that was
never visited.

Source: T. Jaksch, R. Ortner and P. Auer, *Near-optimal regret bounds for reinforcement learning*,
Journal of Machine Learning Research 11 (2010), 1563–1600, Section 3, Figure 1, in substance. -/
noncomputable def empiricalLaw (t : ℕ) (h : History S (A × ℝ) t) (s : S) (a : A) (s' : S) :
    ℝ :=
  transitionCount t h s a s' / (max 1 (visitCount t h s a) : ℕ)

/-- **For every history and every pair $(s, a)$, the transition counts sum to the visit count:
$\sum_{s'} N(s, a, s') = N(s, a)$.**

Source: derived here. -/
theorem sum_transitionCount [Fintype S] (t : ℕ) (h : History S (A × ℝ) t) (s : S) (a : A) :
    ∑ s', transitionCount t h s a s' = visitCount t h s a := by
  induction t with
  | zero => simp [transitionCount, visitCount]
  | succ t ih =>
    simp only [transitionCount, visitCount, Finset.sum_add_distrib, ih h.1]
    congr 1
    by_cases hc : History.last t h.1 = s ∧ h.2.1.1 = a
    · simp only [hc, true_and, ite_true]
      rw [Finset.sum_ite_eq]
      simp
    · simp only [hc, ite_false]
      refine Finset.sum_eq_zero fun s' _ ↦ ?_
      rw [ite_eq_right_iff]
      intro h'
      exact absurd ⟨h'.1, h'.2.1⟩ hc

/-- **For every history and every pair $(s, a)$ with $N(s, a) \ge 1$, the empirical transition law
$\hat p(\cdot \mid s, a)$ is a probability law.**

Source: derived here. -/
theorem empiricalLaw_nonneg_and_sum_eq_one [Fintype S] (t : ℕ) (h : History S (A × ℝ) t) (s : S)
    (a : A) (hN : 1 ≤ visitCount t h s a) :
    (∀ s', 0 ≤ empiricalLaw t h s a s') ∧ ∑ s', empiricalLaw t h s a s' = 1 := by
  refine ⟨fun s' ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), ?_⟩
  have hpos : (0 : ℝ) < (max 1 (visitCount t h s a) : ℕ) := by exact_mod_cast by omega
  simp only [empiricalLaw, ← Finset.sum_div]
  rw [div_eq_one_iff_eq hpos.ne', max_eq_right hN]
  exact_mod_cast sum_transitionCount t h s a

/-! ### Confidence sets -/

/-- **Confidence radius of the rewards.** For finite sets of $S$ states and $A$ actions, $\delta$, a
time $t_k$ and a count $N$, the radius $\sqrt{7 \log(2 S A t_k / \delta) / (2 \max\{1, N\})}$. The
UCRL2 range is $\delta \in (0, 1)$ and $S, A, t_k \ge 1$, where the logarithm is positive. For
other inputs, the real logarithm is extended by $\log 0 = 0$ and $\log x = \log |x|$ for $x < 0$,
the square root of a negative number is $0$, and division by $0$ gives $0$.

Source: T. Jaksch, R. Ortner and P. Auer, *Near-optimal regret bounds for reinforcement learning*,
Journal of Machine Learning Research 11 (2010), 1563–1600, Section 3, (3), in substance. -/
noncomputable def rewardRadius (S A : Type u) [Fintype S] [Fintype A] (δ : ℝ) (tk N : ℕ) : ℝ :=
  √(7 * Real.log (2 * Fintype.card S * Fintype.card A * tk / δ) / (2 * (max 1 N : ℕ)))

/-- **Confidence radius of the transition laws.** For finite sets of $S$ states and $A$ actions,
$\delta$, a time $t_k$ and a count $N$, the radius
$\sqrt{14 S \log(2 A t_k / \delta) / \max\{1, N\}}$. The UCRL2 range is $\delta \in (0, 1)$ and
$S, A, t_k \ge 1$, where the logarithm is positive. For other inputs, the real logarithm is
extended by $\log 0 = 0$ and $\log x = \log |x|$ for $x < 0$, the square root of a negative
number is $0$, and division by $0$ gives $0$.

Source: T. Jaksch, R. Ortner and P. Auer, *Near-optimal regret bounds for reinforcement learning*,
Journal of Machine Learning Research 11 (2010), 1563–1600, Section 3, (4), in substance. -/
noncomputable def transitionRadius (S A : Type u) [Fintype S] [Fintype A] (δ : ℝ) (tk N : ℕ) :
    ℝ :=
  √(14 * Fintype.card S * Real.log (2 * Fintype.card A * tk / δ) / (max 1 N : ℕ))

/-- **Plausible MDPs.** For $\delta$ and a history $h$ of $t$ steps, with $t_k = t + 1$ the current
time, the set $\mathcal{M}_k$ of the MDPs with rewards $\tilde r(s, a) \in [0, 1]$ and transition
laws $\tilde p(\cdot \mid s, a)$ such that, for every pair, $|\tilde r(s, a) - \hat r(s, a)|$ is at
most the reward radius at $N(s, a)$ and $\tilde p(\cdot \mid s, a)$ is a law within $\ell^1$
distance of $\hat p(\cdot \mid s, a)$ at most the transition radius at $N(s, a)$.

Source: T. Jaksch, R. Ortner and P. Auer, *Near-optimal regret bounds for reinforcement learning*,
Journal of Machine Learning Research 11 (2010), 1563–1600, Section 3, Figure 1 and (3), (4), in
substance. -/
def plausibleMDPs [Fintype S] [Fintype A] (δ : ℝ) (t : ℕ) (h : History S (A × ℝ) t) :
    Set (MDP S A ℝ) :=
  {M' | ∀ s a, M'.reward s a ∈ Set.Icc (0 : ℝ) 1 ∧
    |M'.reward s a - empiricalReward t h s a| ≤ rewardRadius S A δ (t + 1) (visitCount t h s a) ∧
    M'.prob s a ∈
      lawsNear (empiricalLaw t h s a) (transitionRadius S A δ (t + 1) (visitCount t h s a))}

/-- **Every plausible MDP is stochastic.**

Source: derived here. -/
theorem stochastic_of_mem_plausibleMDPs [Fintype S] [Fintype A] {δ : ℝ} {t : ℕ}
    {h : History S (A × ℝ) t} {M' : MDP S A ℝ} (hM' : M' ∈ plausibleMDPs δ t h) :
    M'.Stochastic :=
  ⟨fun s a s' ↦ (hM' s a).2.2.1 s', fun s a ↦ (hM' s a).2.2.2.1⟩

/-! ### Extended value iteration -/

/-- **Best mean of a function over the laws within an $\ell^1$ distance of a vector.** For a finite
set $S$, vectors $p, V : S \to \mathbb{R}$ and $\beta$, the supremum of $\sum_s q(s) V(s)$ over the
laws $q$ with $\sum_s |q(s) - p(s)| \le \beta$; the supremum of the empty set is $0$. For $V = u_i$
it is the inner maximum of extended value iteration.

Source: T. Jaksch, R. Ortner and P. Auer, *Near-optimal regret bounds for reinforcement learning*,
Journal of Machine Learning Research 11 (2010), 1563–1600, Section 3.1, (5), in substance. -/
noncomputable def bestNext [Fintype S] (p V : S → ℝ) (β : ℝ) : ℝ :=
  sSup ((fun q ↦ ∑ s, q s * V s) '' lawsNear p β)

omit [DecidableEq S] in
-- the best mean is minus the worst mean of `-V`
private theorem bestNext_eq_neg [Fintype S] (p V : S → ℝ) (β : ℝ) :
    bestNext p V β = -worstNext p (fun s ↦ -V s) β := by
  have e : (fun q ↦ ∑ s, q s * -V s) '' lawsNear p β =
      -((fun q ↦ ∑ s, q s * V s) '' lawsNear p β) := by
    ext x
    simp only [Set.mem_image, Set.mem_neg, mul_neg, Finset.sum_neg_distrib]
    constructor
    · rintro ⟨q, hq, rfl⟩; exact ⟨q, hq, (neg_neg _).symm⟩
    · rintro ⟨q, hq, hx⟩; exact ⟨q, hq, by rw [hx, neg_neg]⟩
  rw [bestNext, RobustL1Ball.worstNext, e, Real.sInf_neg, neg_neg]

omit [DecidableEq S] in
-- the largest value of `-V` is minus the least value of `V`
private theorem sup'_neg [Fintype S] [Nonempty S] (V : S → ℝ) :
    univ.sup' univ_nonempty (fun s ↦ -V s) = -univ.inf' univ_nonempty V := by
  obtain ⟨s₁, -, hs₁⟩ := Finset.exists_min_image univ V univ_nonempty
  have hm : univ.inf' univ_nonempty V = V s₁ :=
    le_antisymm (Finset.inf'_le _ (mem_univ s₁)) (Finset.le_inf' _ _ fun s _ ↦ hs₁ s (mem_univ s))
  rw [hm]
  exact le_antisymm (Finset.sup'_le _ _ fun s _ ↦ neg_le_neg (hs₁ s (mem_univ s)))
    (Finset.le_sup' (fun s ↦ -V s) (mem_univ s₁))

omit [DecidableEq S] in
-- the least value of `-V` is minus the largest value of `V`
private theorem inf'_neg [Fintype S] [Nonempty S] (V : S → ℝ) :
    univ.inf' univ_nonempty (fun s ↦ -V s) = -univ.sup' univ_nonempty V := by
  have := sup'_neg (fun s ↦ -V s)
  simp only [neg_neg] at this
  linarith

omit [DecidableEq S] in
/-- **The inner maximum of extended value iteration. For a finite nonempty set $S$, a law $p$ on
$S$, $\beta \ge 0$ and $V : S \to \mathbb{R}$, the best mean $B$ of $V$ over the laws within
$\ell^1$ distance $\beta$ of $p$ satisfies $B \le \sum_s p(s) V(s) + (\beta/2)(\max V - \min V)$,
and $B = \sum_s p(s) V(s) + (\beta/2)(\max V - V(s_0))$ when $s_0$ has $p(s_0) \ge \beta/2$ and the
least value of $V$ on the support of $p$:** mass $\beta/2$ moves from $s_0$ to a state with the
largest value.

Source: T. Jaksch, R. Ortner and P. Auer, *Near-optimal regret bounds for reinforcement learning*,
Journal of Machine Learning Research 11 (2010), 1563–1600, Section 3.1, Figure 2, in substance;
derived here from the worst mean over the same laws. -/
theorem bestNext_bounds [Fintype S] [Nonempty S] {p : S → ℝ} (hp0 : ∀ s, 0 ≤ p s)
    (hp1 : ∑ s, p s = 1) {β : ℝ} (hβ : 0 ≤ β) (V : S → ℝ) :
    bestNext p V β ≤
        ∑ s, p s * V s + β / 2 * (univ.sup' univ_nonempty V - univ.inf' univ_nonempty V) ∧
      ∀ s₀, β / 2 ≤ p s₀ → (∀ s, 0 < p s → V s₀ ≤ V s) →
        bestNext p V β = ∑ s, p s * V s + β / 2 * (univ.sup' univ_nonempty V - V s₀) := by
  obtain ⟨h1, h2⟩ := worstNext_bounds hp0 hp1 hβ (fun s ↦ -V s)
  rw [sup'_neg, inf'_neg] at h1
  have hsum : ∑ s, p s * -V s = -∑ s, p s * V s := by
    simp only [mul_neg, Finset.sum_neg_distrib]
  rw [hsum] at h1
  refine ⟨?_, fun s₀ hs₀ hmin ↦ ?_⟩
  · rw [bestNext_eq_neg]
    linarith
  · have := h2 s₀ hs₀ fun s hs ↦ neg_le_neg (hmin s hs)
    rw [inf'_neg, hsum] at this
    rw [bestNext_eq_neg, this]
    ring

/-- **Extended value iteration.** For rewards $\tilde r(s, a)$, vectors $p(\cdot \mid s, a)$ and
radii $\beta(s, a)$, the values $u_0 = 0$ and
$u_{i+1}(s) = \max_a \big(\tilde r(s, a) + B_i(s, a)\big)$, where $B_i(s, a)$ is the best mean of
$u_i$ over the laws within $\ell^1$ distance $\beta(s, a)$ of $p(\cdot \mid s, a)$.

Source: T. Jaksch, R. Ortner and P. Auer, *Near-optimal regret bounds for reinforcement learning*,
Journal of Machine Learning Research 11 (2010), 1563–1600, Section 3.1, (5), in substance. -/
noncomputable def extendedValueIteration [Fintype S] [Fintype A] [Nonempty A]
    (r : S → A → ℝ) (p : S → A → S → ℝ) (β : S → A → ℝ) : ℕ → S → ℝ
  | 0 => fun _ ↦ 0
  | i + 1 => fun s ↦ univ.sup' univ_nonempty fun a ↦
      r s a + bestNext (p s a) (extendedValueIteration r p β i) (β s a)

/-- **Stopping rule of extended value iteration.** For values $u$ and $v$ on a finite nonempty set
of states and $\varepsilon$: $\max_s (v(s) - u(s)) - \min_s (v(s) - u(s)) < \varepsilon$.

Source: T. Jaksch, R. Ortner and P. Auer, *Near-optimal regret bounds for reinforcement learning*,
Journal of Machine Learning Research 11 (2010), 1563–1600, Section 3.1, Figure 2, in substance. -/
def EVIStops [Fintype S] [Nonempty S] (u v : S → ℝ) (ε : ℝ) : Prop :=
  univ.sup' univ_nonempty (fun s ↦ v s - u s) - univ.inf' univ_nonempty (fun s ↦ v s - u s) < ε

/-- **Greedy choice of extended value iteration.** For rewards $\tilde r$, vectors $p$, radii
$\beta$ and values $u$: every $q(\cdot \mid s, a)$ is a law within distance $\beta(s, a)$ of
$p(\cdot \mid s, a)$ with mean of $u$ equal to the best mean, and $\pi(s)$ maximizes
$\tilde r(s, a)$ plus the best mean of $u$.

Source: T. Jaksch, R. Ortner and P. Auer, *Near-optimal regret bounds for reinforcement learning*,
Journal of Machine Learning Research 11 (2010), 1563–1600, Section 3.1, in substance. -/
def IsEVIChoice [Fintype S] (r : S → A → ℝ) (p : S → A → S → ℝ) (β : S → A → ℝ) (u : S → ℝ)
    (π : S → A) (q : S → A → S → ℝ) : Prop :=
  (∀ s a, q s a ∈ lawsNear (p s a) (β s a) ∧ ∑ s', q s a s' * u s' = bestNext (p s a) u (β s a)) ∧
    ∀ s a, r s a + bestNext (p s a) u (β s a) ≤ r s (π s) + bestNext (p s (π s)) u (β s (π s))

/-- **Largest plausible reward.** For $\delta$ and a history of $t$ steps,
$\min\{1, \hat r(s, a) + d\}$ with $d$ the reward radius at $t_k = t + 1$ and $N(s, a)$.

Source: T. Jaksch, R. Ortner and P. Auer, *Near-optimal regret bounds for reinforcement learning*,
Journal of Machine Learning Research 11 (2010), 1563–1600, Section 3.1, in substance. -/
noncomputable def optimisticReward [Fintype S] [Fintype A] (δ : ℝ) (t : ℕ)
    (h : History S (A × ℝ) t) (s : S) (a : A) : ℝ :=
  min 1 (empiricalReward t h s a + rewardRadius S A δ (t + 1) (visitCount t h s a))

/-- **A history has rewards in $[0, 1]$** when every recorded reward lies in $[0, 1]$.

Source: introduced here as notation. -/
def RewardsIn01 : (t : ℕ) → History S (A × ℝ) t → Prop
  | 0, _ => True
  | t + 1, h => RewardsIn01 t h.1 ∧ h.2.1.2 ∈ Set.Icc (0 : ℝ) 1

-- with rewards in `[0, 1]`, the sum of the rewards of a pair lies between `0` and its count
private theorem rewardSum_mem (t : ℕ) (h : History S (A × ℝ) t) (hr : RewardsIn01 t h) (s : S)
    (a : A) : 0 ≤ rewardSum t h s a ∧ rewardSum t h s a ≤ visitCount t h s a := by
  induction t with
  | zero => simp [rewardSum, visitCount]
  | succ t ih =>
    obtain ⟨ih0, ih1⟩ := ih h.1 hr.1
    simp only [rewardSum, visitCount]
    push_cast
    split_ifs
    · exact ⟨by linarith [hr.2.1], by linarith [hr.2.2]⟩
    · exact ⟨by linarith, by linarith⟩

/-- **For a history with rewards in $[0, 1]$, every empirical mean reward lies in $[0, 1]$.**

Source: derived here. -/
theorem empiricalReward_mem_Icc (t : ℕ) (h : History S (A × ℝ) t) (hr : RewardsIn01 t h)
    (s : S) (a : A) : empiricalReward t h s a ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨h0, h1⟩ := rewardSum_mem t h hr s a
  have hpos : (0 : ℝ) < (max 1 (visitCount t h s a) : ℕ) := by exact_mod_cast by omega
  refine ⟨div_nonneg h0 hpos.le, (div_le_one hpos).2 (h1.trans ?_)⟩
  exact_mod_cast le_max_right 1 _

/-- **Every plausible MDP has rewards at most the largest plausible reward.**

Source: derived here. -/
theorem reward_le_optimisticReward [Fintype S] [Fintype A] {δ : ℝ} {t : ℕ}
    {h : History S (A × ℝ) t} {M' : MDP S A ℝ} (hM' : M' ∈ plausibleMDPs δ t h) (s : S) (a : A) :
    M'.reward s a ≤ optimisticReward δ t h s a :=
  le_min (hM' s a).1.2 (by linarith [(abs_le.1 (hM' s a).2.1).2])

/-- **For a history with rewards in $[0, 1]$ and laws $q(\cdot \mid s, a)$ within the transition
radius of $\hat p(\cdot \mid s, a)$, the MDP with the largest plausible rewards and the laws $q$ is
plausible.**

Source: derived here. -/
theorem mk_optimisticReward_mem_plausibleMDPs [Fintype S] [Fintype A] {δ : ℝ} {t : ℕ}
    {h : History S (A × ℝ) t} (hr : RewardsIn01 t h) {q : S → A → S → ℝ}
    (hq : ∀ s a, q s a ∈ lawsNear (empiricalLaw t h s a)
      (transitionRadius S A δ (t + 1) (visitCount t h s a))) :
    (⟨optimisticReward δ t h, q⟩ : MDP S A ℝ) ∈ plausibleMDPs δ t h := by
  intro s a
  obtain ⟨h0, h1⟩ := empiricalReward_mem_Icc t h hr s a
  have hrad : 0 ≤ rewardRadius S A δ (t + 1) (visitCount t h s a) := Real.sqrt_nonneg _
  refine ⟨⟨le_min zero_le_one (by linarith), min_le_left _ _⟩, ?_, hq s a⟩
  change |min 1 _ - _| ≤ _
  rw [abs_le]
  constructor
  · exact le_trans (by linarith) (sub_le_sub_right (le_min h1 (by linarith)) _)
  · linarith [min_le_right 1 (empiricalReward t h s a + rewardRadius S A δ (t + 1)
      (visitCount t h s a))]

/-- **Extended value iteration of UCRL2** at $\delta$ and a history of $t$ steps: with the largest
plausible rewards, the empirical laws and the transition radii at $t_k = t + 1$.

Source: T. Jaksch, R. Ortner and P. Auer, *Near-optimal regret bounds for reinforcement learning*,
Journal of Machine Learning Research 11 (2010), 1563–1600, Section 3.1, in substance. -/
noncomputable def evi [Fintype S] [Fintype A] [Nonempty A] (δ : ℝ) (t : ℕ)
    (h : History S (A × ℝ) t) : ℕ → S → ℝ :=
  extendedValueIteration (optimisticReward δ t h) (empiricalLaw t h)
    fun s a ↦ transitionRadius S A δ (t + 1) (visitCount t h s a)

end Cslib.Algorithms.Lean.MarkovDecision.UCRL2
