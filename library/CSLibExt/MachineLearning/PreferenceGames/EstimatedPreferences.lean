/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.PreferenceGames.RegularizedNash
public import CSLibExt.MachineLearning.PreferenceGames.UnregularizedGame
import CSLibExt.MachineLearning.KLRegularizedRewardError
import MathlibExt.InformationTheory.GallagerExponent
import MathlibExt.InformationTheory.PinskerPMF

/-!
# Estimated preferences in the regularized preference game

In Nash learning from human feedback, a policy over answers is trained against a preference: a
number $P(y, y')$, read as the probability that the answer $y$ is preferred to the answer $y'$. The
true preference is not known; training uses an estimate $\hat P$, made from finitely many
comparisons or by a learned model. How far can the errors of $\hat P$ move the trained policy, and
what do they cost in the true game?

Let $Y$ be a finite set of answers, $\mu$ a probability on $Y$, the reference, and $\tau > 0$ a
temperature. For a preference $Q$ the best response to a probability $\pi'$ on $Y$ is proportional
to $\mu(y) \exp(\sum_{y'} \pi'(y') Q(y, y')/\tau)$, and the regularized preference of $\rho$ over
$\rho'$ is $\sum_{y, y'} \rho(y) \rho'(y') Q(y, y')$ minus $\tau \mathrm{KL}(\rho\|\mu)$ plus $\tau
\mathrm{KL}(\rho'\|\mu)$. The divergences are taken as real numbers, an infinite one as $0$. So the
best response, a Gibbs map, optimizes the regularized preference over the policies supported on
$\mu$, hence over every policy when $\mu(y) > 0$ for every $y$. The true preference satisfies
$P(y, y') + P(y', y) = 1$; the estimate need not, and $|P(y, y') - \hat P(y, y')| \le \varepsilon$
for all $y, y'$. Let $\pi$ and $\hat\pi$ be fixed points of the two best-response maps. When
$\mu(y) > 0$ for every $y$, $\pi$ is the policy of the Nash equilibrium of the true regularized
game, whose value is $1/2$.

## Results

* `nash_estimated_close`: for every reference, the two divergences between $\pi$ and $\hat\pi$
  are finite, their sum is
  $\frac{1}{\tau} \sum_y (\pi(y) - \hat\pi(y)) \sum_{y'} \hat\pi(y') (P(y, y') - \hat P(y, y'))$,
  $\sum_y |\pi(y) - \hat\pi(y)| \le \varepsilon/\tau$ and
  $\mathrm{KL}(\pi\|\hat\pi) + \mathrm{KL}(\hat\pi\|\pi) \le (\varepsilon/\tau)^2$.
* `regularizedPreference_estimated_le`: if $\mu(y) > 0$ for every $y$, the largest gain of a policy
  against $\hat\pi$ in the true game is $\tau \mathrm{KL}(\hat\pi\|T)$, where $T$ is the best
  response to $\hat\pi$ for $P$, and it is at most $\min(2\varepsilon, \varepsilon^2/(2\tau))$; so
  $\hat\pi$ secures at least $1/2 - \min(2\varepsilon, \varepsilon^2/(2\tau))$ against every policy.
* `isVonNeumannWinner_jump`: without the penalty, for every $\varepsilon > 0$ two preferences on two
  answers differing by at most $\varepsilon$ have distinct unique von Neumann winners at 1-norm
  distance $2$. The comparison scores $1/2 \pm \varepsilon/2$ are probabilities for $\varepsilon \le
  1$.

With the penalty, every policy that is its own best response under the estimate is close to the true
one: an error of $\varepsilon$ moves it by at most $\varepsilon/\tau$ in the 1-norm. For a reference
that gives every answer a positive probability, its cost in the true game is at most
$\min(2\varepsilon, \varepsilon^2/(2\tau))$. Without the penalty an arbitrarily small error can move
the winner from one point mass to another. The bounds apply to every fixed point of the estimated
best-response map, without assuming uniqueness.

Suppose that the values of $P$ lie in $[0, 1]$, that each unordered pair $\{y, y'\}$ of distinct
answers is compared $N \ge 1$ times independently, $y$ winning against $y'$ with probability $P(y,
y')$, and that $\hat P(y, y')$ is the frequency of the wins of $y$, with $\hat P(y', y) = 1 - \hat
P(y, y')$ and $\hat P(y, y) = 1/2$. On the event that all errors are at most $\varepsilon$, the
bounds above hold. Nothing is claimed on how $\hat\pi$ is computed or learned: the statements are
about exact fixed points.

## Implementation notes

`bestResponse` denotes the Gibbs map of the reward $y \mapsto \sum_{y'} \pi'(y') Q(y, y')$; it
optimizes the real regularized payoff over policies supported on $\mu$, hence over every policy for
full-support $\mu$. The divergences are read as real numbers through `toReal`, which sends an
infinite divergence to `0`. A fixed point vanishes exactly where $\mu$ does, so both divergences are
finite without a condition on $\mu$. On the support of $\mu$ the logarithms of $\pi$ and $\hat\pi$
differ by the difference of the rewards divided by $\tau$, plus a constant; the constant disappears
because $\sum_y (\pi(y) - \hat\pi(y)) = 0$, and the part of the reward due to $\pi - \hat\pi$
disappears because $P(y, y') + P(y', y) = 1$. Pinsker's inequality for both divergences then gives
the 1-norm bound. The bound of the gain is that of KL-regularized reward maximization with a
misestimated reward, applied to the rewards $y \mapsto \sum_{y'} \hat\pi(y') P(y, y')$ and
$y \mapsto \sum_{y'} \hat\pi(y') \hat P(y, y')$, which differ by at most $\varepsilon$.

## References

* [R. Munos et al., *Nash Learning from Human Feedback*, ICML 2024 (Section 3, the game without the
  penalty; Section 4, Proposition 1, proof in Appendix E, the regularized game and its Nash
  equilibrium)][munos2024nash] (not read; unverified)
-/

@[expose] public section

namespace Cslib.MachineLearning.PreferenceGame

open MeasureTheory InformationTheory KLRegularizedReward
open MathlibExt.InformationTheory.GallagerExponent (sum_toReal_eq_one)
open scoped ENNReal

variable {Y : Type*} [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]

omit [MeasurableSpace Y] [MeasurableSingletonClass Y] in
-- A fixed point of the best response vanishes exactly where the reference does.
private theorem eq_zero_iff_of_fixed {P : Y → Y → ℝ} {μ : PMF Y} {τ : ℝ} {π : PMF Y}
    (hπ : bestResponse P μ τ π = π) (y : Y) : π y = 0 ↔ μ y = 0 := by
  rw [← hπ]
  exact optimalPolicy_eq_zero_iff _ _ τ () y

omit [MeasurableSpace Y] [MeasurableSingletonClass Y] in
-- The logarithm of a fixed point of the best response, where the reference is positive.
private theorem log_fixed {P : Y → Y → ℝ} {μ : PMF Y} {τ : ℝ} {π : PMF Y}
    (hπ : bestResponse P μ τ π = π) {y : Y} (hy : μ y ≠ 0) :
    Real.log (π y).toReal = Real.log (μ y).toReal + preferenceAgainst P π y / τ -
      Real.log (partitionFunction (fun q : Unit × Y => preferenceAgainst P π q.2)
        (fun _ => μ) τ ()) := by
  have hZ := partitionFunction_pos (fun q : Unit × Y => preferenceAgainst P π q.2)
    (fun _ => μ) τ ()
  have hw : 0 < (μ y).toReal := ENNReal.toReal_pos hy (PMF.apply_ne_top _ _)
  have he := Real.exp_pos (preferenceAgainst P π y / τ)
  have h := optimalPolicy_toReal (fun q : Unit × Y => preferenceAgainst P π q.2)
    (fun _ => μ) τ () y
  have hb : bestResponse P μ τ π = optimalPolicy
      (fun q : Unit × Y => preferenceAgainst P π q.2) (fun _ => μ) τ () := rfl
  rw [← hb, hπ] at h
  rw [h, Real.log_div (mul_pos hw he).ne' hZ.ne', Real.log_mul hw.ne' he.ne', Real.log_exp]

omit [MeasurableSpace Y] [MeasurableSingletonClass Y] in
-- `∑ y, ∑ y', d(y) d(y') P(y, y') = 0` when `∑ d = 0` and `P(y, y') + P(y', y) = 1`.
private theorem sum_sum_mul_eq_zero {P : Y → Y → ℝ} (hP : ∀ y y', P y y' + P y' y = 1)
    {d : Y → ℝ} (hd : ∑ y, d y = 0) : ∑ y, d y * ∑ y', d y' * P y y' = 0 := by
  have hswap : ∑ y, d y * ∑ y', d y' * P y y' = ∑ y, d y * ∑ y', d y' * P y' y := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => by ring
  have h2 : ∑ y, d y * ∑ y', d y' * P y y' + ∑ y, d y * ∑ y', d y' * P y' y = 0 := by
    rw [← Finset.sum_add_distrib]
    calc ∑ y, (d y * ∑ y', d y' * P y y' + d y * ∑ y', d y' * P y' y)
        = ∑ y, d y * ∑ y', d y' := by
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [← mul_add, ← Finset.sum_add_distrib]
          congr 1
          exact Finset.sum_congr rfl fun y' _ => by rw [← mul_add, hP, mul_one]
      _ = 0 := by rw [← Finset.sum_mul, hd, zero_mul]
  linarith

omit [MeasurableSpace Y] [MeasurableSingletonClass Y] in
-- `|∑ y', p(y') (P - Ph)(y, y')| ≤ ε` for a probability mass function `p`.
private theorem abs_sum_mul_sub_le (p : PMF Y) {P Ph : Y → Y → ℝ} {ε : ℝ}
    (hε : ∀ y y', |P y y' - Ph y y'| ≤ ε) (y : Y) :
    |∑ y', (p y').toReal * (P y y' - Ph y y')| ≤ ε := by
  calc |∑ y', (p y').toReal * (P y y' - Ph y y')|
      ≤ ∑ y', (p y').toReal * |P y y' - Ph y y'| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y' _ => ?_)
        rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    _ ≤ ∑ y', (p y').toReal * ε :=
        Finset.sum_le_sum fun y' _ => mul_le_mul_of_nonneg_left (hε y y') ENNReal.toReal_nonneg
    _ = ε := by rw [← Finset.sum_mul, sum_toReal_eq_one, one_mul]

-- Pinsker's inequality for two divergences that are finite.
private theorem sq_sum_abs_le (p q : PMF Y) (h : klDiv p.toMeasure q.toMeasure ≠ ⊤) :
    (∑ y, |(p y).toReal - (q y).toReal|) ^ 2 ≤ 2 * (klDiv p.toMeasure q.toMeasure).toReal := by
  have hp := pinsker_pmf p q
  rw [ENNReal.ofReal_le_iff_le_toReal (ENNReal.mul_ne_top ENNReal.ofNat_ne_top h),
    ENNReal.toReal_mul, ENNReal.toReal_ofNat] at hp
  exact hp

/-- **If two preferences differ by at most $\varepsilon$ and the true one satisfies
$P(y, y') + P(y', y) = 1$, then for a temperature $\tau > 0$ policies $\pi, \hat\pi$ that are their
own best responses in the two KL-regularized games satisfy
$\sum_y |\pi(y) - \hat\pi(y)| \le \varepsilon/\tau$ and
$\mathrm{KL}(\pi\|\hat\pi) + \mathrm{KL}(\hat\pi\|\pi) \le (\varepsilon/\tau)^2$.** Let $Y$ be a
finite set of answers, $\mu$ a probability on $Y$, the reference, and $\tau > 0$ a temperature. For
a preference $Q : Y \times Y \to \mathbb{R}$, where $Q(y, y')$ is read as the probability that $y$
is preferred to $y'$, the best response to a probability $\pi'$ on $Y$ is the probability
proportional to $\mu(y) \exp(\sum_{y'} \pi'(y') Q(y, y')/\tau)$. Let $P$ and $\hat P$ be
preferences with $P(y, y') + P(y', y) = 1$ and $|P(y, y') - \hat P(y, y')| \le \varepsilon$ for all
$y, y'$; nothing is assumed on $\hat P$ beyond this, and $\varepsilon \ge 0$ follows. Let $\pi$ and
$\hat\pi$ be fixed points of the best-response maps of $P$ and of $\hat P$: each is a best response
to itself. The reference $\mu$ need not give every answer positive probability. Then:

1. the divergences $\mathrm{KL}(\pi\|\hat\pi)$ and $\mathrm{KL}(\hat\pi\|\pi)$ are finite;
2. the sum of the two divergences is $\frac{1}{\tau} \sum_y (\pi(y) - \hat\pi(y))\, e(y)$, where
   $e(y) = \sum_{y'} \hat\pi(y') (P(y, y') - \hat P(y, y'))$;
3. $\sum_y |\pi(y) - \hat\pi(y)| \le \varepsilon/\tau$;
4. $\mathrm{KL}(\pi\|\hat\pi) + \mathrm{KL}(\hat\pi\|\pi) \le (\varepsilon/\tau)^2$.

Source: derived here, except the case $\hat P = P$ with $\mu(y) > 0$ for every $y$, the uniqueness
of the fixed point, which is that of the Nash equilibrium of the regularized game: [R. Munos et al.,
*Nash Learning from Human Feedback*, ICML 2024 (Section 4, Proposition 1, proof in Appendix
E)][munos2024nash] (not read; unverified). -/
theorem nash_estimated_close {P Ph : Y → Y → ℝ} (hP : ∀ y y', P y y' + P y' y = 1)
    {μ : PMF Y} {τ ε : ℝ} (hτ : 0 < τ) (hε : ∀ y y', |P y y' - Ph y y'| ≤ ε) {π πh : PMF Y}
    (hπ : bestResponse P μ τ π = π) (hπh : bestResponse Ph μ τ πh = πh) :
    klDiv π.toMeasure πh.toMeasure ≠ ⊤ ∧ klDiv πh.toMeasure π.toMeasure ≠ ⊤ ∧
    (klDiv π.toMeasure πh.toMeasure).toReal + (klDiv πh.toMeasure π.toMeasure).toReal =
      (∑ y, ((π y).toReal - (πh y).toReal) * ∑ y', (πh y').toReal * (P y y' - Ph y y')) / τ ∧
    ∑ y, |(π y).toReal - (πh y).toReal| ≤ ε / τ ∧
    (klDiv π.toMeasure πh.toMeasure).toReal + (klDiv πh.toMeasure π.toMeasure).toReal ≤
      (ε / τ) ^ 2 := by
  have hz : ∀ y, π y = 0 ↔ πh y = 0 := fun y => by
    rw [eq_zero_iff_of_fixed hπ, eq_zero_iff_of_fixed hπh]
  have hac₁ : ∀ y, πh y = 0 → π y = 0 := fun y h => (hz y).2 h
  have hac₂ : ∀ y, π y = 0 → πh y = 0 := fun y h => (hz y).1 h
  have hk₁ : klDiv π.toMeasure πh.toMeasure ≠ ⊤ :=
    klDiv_ne_top (toMeasure_absolutelyContinuous hac₁) Integrable.of_finite
  have hk₂ : klDiv πh.toMeasure π.toMeasure ≠ ⊤ :=
    klDiv_ne_top (toMeasure_absolutelyContinuous hac₂) Integrable.of_finite
  set d : Y → ℝ := fun y => (π y).toReal - (πh y).toReal with hd
  have hdsum : ∑ y, d y = 0 := by
    simp only [hd, Finset.sum_sub_distrib, sum_toReal_eq_one, sub_self]
  set Z := partitionFunction (fun q : Unit × Y => preferenceAgainst P π q.2) (fun _ => μ) τ ()
  set Zh := partitionFunction (fun q : Unit × Y => preferenceAgainst Ph πh q.2) (fun _ => μ) τ ()
  -- the sum of the two divergences
  have hsum : (klDiv π.toMeasure πh.toMeasure).toReal + (klDiv πh.toMeasure π.toMeasure).toReal =
      ∑ y, d y * ((preferenceAgainst P π y - preferenceAgainst Ph πh y) / τ -
        Real.log Z + Real.log Zh) := by
    rw [toReal_klDiv_toMeasure hac₁, toReal_klDiv_toMeasure hac₂, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hμy : μ y = 0
    · have h1 : π y = 0 := (eq_zero_iff_of_fixed hπ y).2 hμy
      have h2 : πh y = 0 := (eq_zero_iff_of_fixed hπh y).2 hμy
      simp [hd, h1, h2]
    · have h1 : π y ≠ 0 := fun h => hμy ((eq_zero_iff_of_fixed hπ y).1 h)
      have h2 : πh y ≠ 0 := fun h => hμy ((eq_zero_iff_of_fixed hπh y).1 h)
      have p1 : 0 < (π y).toReal := ENNReal.toReal_pos h1 (PMF.apply_ne_top _ _)
      have p2 : 0 < (πh y).toReal := ENNReal.toReal_pos h2 (PMF.apply_ne_top _ _)
      rw [Real.log_div p1.ne' p2.ne', Real.log_div p2.ne' p1.ne', log_fixed hπ hμy,
        log_fixed hπh hμy]
      simp only [hd]
      ring
  -- the constants disappear because `∑ d = 0`
  have hsum' : (klDiv π.toMeasure πh.toMeasure).toReal + (klDiv πh.toMeasure π.toMeasure).toReal =
      (∑ y, d y * (preferenceAgainst P π y - preferenceAgainst Ph πh y)) / τ := by
    rw [hsum]
    have e : ∀ y, d y * ((preferenceAgainst P π y - preferenceAgainst Ph πh y) / τ -
        Real.log Z + Real.log Zh) = d y * (preferenceAgainst P π y -
          preferenceAgainst Ph πh y) / τ + d y * (Real.log Zh - Real.log Z) := fun y => by ring
    rw [Finset.sum_congr rfl fun y _ => e y, Finset.sum_add_distrib, ← Finset.sum_mul, hdsum,
      zero_mul, add_zero, Finset.sum_div]
  -- the part of the true preference disappears
  have hident : (klDiv π.toMeasure πh.toMeasure).toReal +
      (klDiv πh.toMeasure π.toMeasure).toReal =
      (∑ y, d y * ∑ y', (πh y').toReal * (P y y' - Ph y y')) / τ := by
    rw [hsum']
    congr 1
    have e : ∀ y, preferenceAgainst P π y - preferenceAgainst Ph πh y =
        ∑ y', d y' * P y y' + ∑ y', (πh y').toReal * (P y y' - Ph y y') := fun y => by
      simp only [preferenceAgainst, hd, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun y' _ => by ring
    simp_rw [e, mul_add, Finset.sum_add_distrib, sum_sum_mul_eq_zero hP hdsum, zero_add]
  refine ⟨hk₁, hk₂, hident, ?_⟩
  -- Pinsker's inequality on both divergences
  set L := ∑ y, |d y| with hL
  have hpin : L ^ 2 ≤ (klDiv π.toMeasure πh.toMeasure).toReal +
      (klDiv πh.toMeasure π.toMeasure).toReal := by
    have h1 := sq_sum_abs_le π πh hk₁
    have h2 := sq_sum_abs_le πh π hk₂
    have e : ∑ y, |(πh y).toReal - (π y).toReal| = L := by
      rw [hL]; exact Finset.sum_congr rfl fun y _ => abs_sub_comm _ _
    rw [e] at h2
    linarith
  have hupper : (klDiv π.toMeasure πh.toMeasure).toReal +
      (klDiv πh.toMeasure π.toMeasure).toReal ≤ ε / τ * L := by
    rw [hident, div_le_iff₀ hτ]
    calc ∑ y, d y * ∑ y', (πh y').toReal * (P y y' - Ph y y')
        ≤ ∑ y, |d y| * ε := by
          refine Finset.sum_le_sum fun y _ => ?_
          calc d y * ∑ y', (πh y').toReal * (P y y' - Ph y y')
              ≤ |d y * ∑ y', (πh y').toReal * (P y y' - Ph y y')| := le_abs_self _
            _ = |d y| * |∑ y', (πh y').toReal * (P y y' - Ph y y')| := abs_mul _ _
            _ ≤ |d y| * ε := mul_le_mul_of_nonneg_left (abs_sum_mul_sub_le πh hε y)
                (abs_nonneg _)
      _ = ε / τ * L * τ := by rw [← Finset.sum_mul, hL]; field_simp
  have hL0 : 0 ≤ L := Finset.sum_nonneg fun y _ => abs_nonneg _
  have hε0 : 0 ≤ ε := by
    obtain ⟨y, -⟩ := π.support_nonempty
    exact (abs_nonneg _).trans (hε y y)
  have hLle : L ≤ ε / τ := by
    rcases hL0.eq_or_lt with h0 | hpos
    · rw [← h0]; positivity
    · have : L * L ≤ ε / τ * L := by nlinarith
      exact le_of_mul_le_mul_right this hpos
  refine ⟨hLle, hupper.trans ?_⟩
  rw [sq]
  exact mul_le_mul_of_nonneg_left hLle (by positivity)

/-- **If $P(y,y') + P(y',y) = 1$ for all answers, $\tau > 0$ and the reference gives every answer
positive probability, no policy gains more than $\min(2\varepsilon, \varepsilon^2/(2\tau))$ above
$1/2$ in the true regularized game against a policy that is its own best response for preferences
wrong by at most $\varepsilon$.** Let $Y$ be a finite set of answers, $\mu$ a probability on $Y$,
the reference, and $\tau > 0$ a temperature. For a preference $Q : Y \times Y \to \mathbb{R}$, where
$Q(y, y')$ is read as the probability that $y$ is preferred to $y'$, the best response to a
probability $\pi'$ on $Y$ is the probability proportional to $\mu(y) \exp(\sum_{y'} \pi'(y') Q(y,
y')/\tau)$. Assume $\mu(y) > 0$ for every $y$. Let $P$ and $\hat P$ be preferences with $P(y, y') +
P(y', y) = 1$ and $|P(y, y') - \hat P(y, y')| \le \varepsilon$ for all $y, y'$, and let $\hat\pi$ be
a fixed point of the best-response map of $\hat P$. In the true game, the regularized preference of
a policy $\rho$ over a policy $\rho'$ is $\sum_{y, y'} \rho(y) \rho'(y') P(y, y')$ minus $\tau
\mathrm{KL}(\rho\|\mu)$ plus $\tau \mathrm{KL}(\rho'\|\mu)$. Let $T$ be the best response to
$\hat\pi$ for $P$. Then:

1. for every policy $\rho$, the regularized preference of $\rho$ over $\hat\pi$ is at most that of
   $T$ over $\hat\pi$;
2. the gain of $T$, its regularized preference over $\hat\pi$ minus $1/2$, is
   $\tau \mathrm{KL}(\hat\pi\|T)$;
3. $\tau \mathrm{KL}(\hat\pi\|T) \le \min(2\varepsilon, \varepsilon^2/(2\tau))$;
4. for every policy $\rho$, the regularized preference of $\hat\pi$ over $\rho$ is at least
   $1/2 - \min(2\varepsilon, \varepsilon^2/(2\tau))$.

Source: for $\hat P = P$, $\hat\pi$ is the policy of the Nash equilibrium of the regularized game,
and item 4 says that it has a regularized preference at least $1/2$ over every policy: [R. Munos et
al., *Nash Learning from Human Feedback*, ICML 2024 (Section 4, Proposition 1, proof in Appendix
E)][munos2024nash] (not read; unverified). Derived here: items 1 and 2, from the identity that
writes the regularized preference of a policy over $\hat\pi$ as that of the best response to
$\hat\pi$ minus $\tau$ times the divergence of the policy from that best response, and items 3 and 4
for estimated preferences, with their proofs. -/
theorem regularizedPreference_estimated_le {P Ph : Y → Y → ℝ}
    (hP : ∀ y y', P y y' + P y' y = 1) {μ : PMF Y} (hμ : ∀ y, μ y ≠ 0) {τ ε : ℝ} (hτ : 0 < τ)
    (hε : ∀ y y', |P y y' - Ph y y'| ≤ ε) {πh : PMF Y} (hπh : bestResponse Ph μ τ πh = πh) :
    (∀ ρ, regularizedPreference P μ τ ρ πh ≤
      regularizedPreference P μ τ (bestResponse P μ τ πh) πh) ∧
    regularizedPreference P μ τ (bestResponse P μ τ πh) πh - 1 / 2 =
      τ * (klDiv πh.toMeasure (bestResponse P μ τ πh).toMeasure).toReal ∧
    τ * (klDiv πh.toMeasure (bestResponse P μ τ πh).toMeasure).toReal ≤
      min (2 * ε) (ε ^ 2 / (2 * τ)) ∧
    ∀ ρ, 1 / 2 - min (2 * ε) (ε ^ 2 / (2 * τ)) ≤ regularizedPreference P μ τ πh ρ := by
  set T := bestResponse P μ τ πh with hT
  have hgap : ∀ ρ, regularizedPreference P μ τ ρ πh =
      regularizedPreference P μ τ T πh - τ * (klDiv ρ.toMeasure T.toMeasure).toReal :=
    fun ρ => regularizedPreference_eq_bestResponse_sub P hμ hτ.ne' ρ πh
  have h1 : ∀ ρ, regularizedPreference P μ τ ρ πh ≤ regularizedPreference P μ τ T πh := by
    intro ρ
    rw [hgap ρ]
    have := mul_nonneg hτ.le (ENNReal.toReal_nonneg (a := klDiv ρ.toMeasure T.toMeasure))
    linarith
  have h2 : regularizedPreference P μ τ T πh - 1 / 2 =
      τ * (klDiv πh.toMeasure T.toMeasure).toReal := by
    have := hgap πh
    rw [regularizedPreference_self hP μ τ πh] at this
    linarith
  -- the bound on the divergence, from that of a misestimated reward
  have h3 : τ * (klDiv πh.toMeasure T.toMeasure).toReal ≤ min (2 * ε) (ε ^ 2 / (2 * τ)) := by
    have h := (promptObjective_optimalPolicy_sub_le
      (fun q : Unit × Y => preferenceAgainst P πh q.2)
      (fun q : Unit × Y => preferenceAgainst Ph πh q.2) (fun _ => μ) hτ () (a := -ε) (b := ε)
      fun y _ => by
        have hb := abs_sum_mul_sub_le πh hε y
        have e : preferenceAgainst Ph πh y - preferenceAgainst P πh y =
            -∑ y', (πh y').toReal * (P y y' - Ph y y') := by
          simp only [preferenceAgainst, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun y' _ => by ring
        simp only [Set.mem_Icc]
        rw [e]
        constructor <;> linarith [abs_le.1 hb]).2.2
    have e1 : optimalPolicy (fun q : Unit × Y => preferenceAgainst Ph πh q.2) (fun _ => μ) τ () =
        πh := hπh
    have e2 : optimalPolicy (fun q : Unit × Y => preferenceAgainst P πh q.2) (fun _ => μ) τ () =
        T := rfl
    rw [e1, e2] at h
    refine h.trans (le_of_eq ?_)
    congr 1
    · ring
    · field_simp; ring
  refine ⟨h1, h2, h3, fun ρ => ?_⟩
  have hsw := regularizedPreference_add_swap hP μ τ πh ρ
  have := h1 ρ
  linarith

/-- **Without the penalty two preferences differing by at most $\varepsilon$ can have von Neumann
winners at distance $2$ in the 1-norm, for every $\varepsilon > 0$.** Take two answers, true and
false, and $\varepsilon > 0$. Under the first preference, true is preferred to false with
probability $1/2 + \varepsilon/2$ and false to true with probability $1/2 - \varepsilon/2$; under
the second, true is preferred to false with probability $1/2 - \varepsilon/2$ and false to true with
probability $1/2 + \varepsilon/2$; an answer is preferred to itself with probability $1/2$ under
both. These numbers are probabilities only for $\varepsilon \le 1$; the statement holds for every
$\varepsilon > 0$. For probabilities $\pi$ and $\pi'$ on the answers and a preference $Q$, let
$Q(\pi \succ \pi') = \sum_{y, y'} \pi(y) \pi'(y') Q(y, y')$; a von Neumann winner of $Q$ is a
probability $\pi$ with $Q(\pi \succ \pi') \ge 1/2$ for every $\pi'$. Then:

1. the two preferences differ by at most $\varepsilon$ at every pair of answers;
2. the only von Neumann winner of the first preference is the point mass at true;
3. the only von Neumann winner of the second preference is the point mass at false;
4. the two point masses are at distance $2$ in the 1-norm.

Source: derived here. The preference game without the penalty is Section 3 of [R. Munos et al.,
*Nash Learning from Human Feedback*][munos2024nash] (not read; unverified). -/
theorem isVonNeumannWinner_jump {ε : ℝ} (hε : 0 < ε) :
    (∀ y y' : Bool, |(1 / 2 + ε / 2 * ((if y then 1 else 0) - (if y' then 1 else 0))) -
      (1 / 2 - ε / 2 * ((if y then 1 else 0) - (if y' then 1 else 0)))| ≤ ε) ∧
    (∀ π, Unregularized.IsVonNeumannWinner
      (fun y y' : Bool => 1 / 2 + ε / 2 * ((if y then 1 else 0) - (if y' then 1 else 0))) π ↔
        π = PMF.pure true) ∧
    (∀ π, Unregularized.IsVonNeumannWinner
      (fun y y' : Bool => 1 / 2 - ε / 2 * ((if y then 1 else 0) - (if y' then 1 else 0))) π ↔
        π = PMF.pure false) ∧
    ∑ y, |(PMF.pure true y).toReal - (PMF.pure false y).toReal| = 2 := by
  refine ⟨fun y y' => ?_, fun π => ?_, fun π => ?_, ?_⟩
  · cases y <;> cases y' <;> norm_num [abs_le] <;> linarith
  · refine Unregularized.isVonNeumannWinner_iff_eq_pure (fun y y' => by ring) fun y' hy' => ?_
    cases y' <;> simp_all
  · refine Unregularized.isVonNeumannWinner_iff_eq_pure (fun y y' => by ring) fun y' hy' => ?_
    cases y' <;> simp_all
  · simp [PMF.pure_apply]
    norm_num

end Cslib.MachineLearning.PreferenceGame
