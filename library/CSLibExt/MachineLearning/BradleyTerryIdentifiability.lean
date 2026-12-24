/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.BradleyTerryPlackettLuce
public import CSLibExt.MachineLearning.RewardEquivalence
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

/-!
# Identifiability of the reward under Bradley–Terry preferences

Let preferences follow the Bradley–Terry model of a latent reward $r^*$, so that a response $y$ is
preferred to $y'$ at the prompt $x$ with probability $\sigma(r^*(x, y) - r^*(x, y'))$. The
population Bradley–Terry loss of a reward $r$, an expectation over a prompt $x \sim \rho$ and two
responses $y, y' \sim \mu(\cdot \mid x)$ drawn independently, sums over ordered pairs; the pairs
$(y, y')$ and $(y', y)$ together give the binary cross-entropy of the preference
$\sigma(r(x, y) - r(x, y'))$ against the true one. By the Gibbs inequality for two-point laws, the
loss is smallest exactly when the two preferences agree for every pair of positive weight. So when
$\mu(\cdot \mid x)$ charges every response, $r$ minimizes the loss exactly when, at every prompt
with $\rho(x) > 0$, $r(x, \cdot) - r^*(x, \cdot)$ is constant: the data identify the reward up to a
function of the prompt, and only on prompts that $\rho$ charges. The minimum value is half the
expected binary entropy of the true preferences.

## Main statements

* The population loss of a reward exceeds that of $r^*$ by half an expected divergence between
  two-point laws; so $r^*$ minimizes it, with value half the expected binary entropy of the
  preferences.
* The minimizers are the rewards that differ from $r^*$ by a constant at every prompt that $\rho$
  charges; when $\rho$ charges every prompt, they are the rewards equivalent to $r^*$.

## Implementation notes

The population loss is `bradleyTerryPopulationLoss` of
`CSLibExt.MachineLearning.BradleyTerryPlackettLuce`: a sum over ordered pairs $(y, y')$ of the
weight $p(x, y, y')$ times $-\log \sigma(r(x, y) - r(x, y'))$. With $p$ the Bradley–Terry
preference of $r^*$, write $d^*$ and $d$ for the differences $r^*(x, y) - r^*(x, y')$ and
$r(x, y) - r(x, y')$. Since $\sigma(-t) = 1 - \sigma(t)$, the pair $(y, y')$ contributes
$-\sigma(d^*) \log \sigma(d)$ and the pair $(y', y)$ contributes
$-(1 - \sigma(d^*)) \log(1 - \sigma(d))$, and the two make a binary cross-entropy. As the weights
are symmetric in the two responses, the loss is half the sum of these cross-entropies over the
ordered pairs. The pairs with $y = y'$ contribute $\frac{1}{2} \log 2$ times their weight,
whatever $r$ is.

## References

Background for the model and the question; the statements of this module are derived here.

* [R. Rafailov, A. Sharma, E. Mitchell, C. D. Manning, S. Ermon and C. Finn, *Direct Preference
  Optimization: Your Language Model is Secretly a Reward Model*][rafailov2023direct] (not read;
  unverified)
* [B. Zhu, M. I. Jordan and J. Jiao, *Principled Reinforcement Learning with Human Feedback from
  Pairwise or K-wise Comparisons*][zhu2023principled] (not read; unverified)
-/

@[expose] public section

open Real Finset

namespace Cslib.MachineLearning

variable {X Y : Type*}

/-! ### A Gibbs inequality for two-point laws -/

-- `q - s ≤ q log (q / s)` for positive `q` and `s`, strictly when `s ≠ q`.
private theorem sub_le_mul_log_div {q s : ℝ} (hq : 0 < q) (hs : 0 < s) :
    q - s ≤ q * log (q / s) := by
  have h := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hs hq)) hq.le
  have h' : log (q / s) = -log (s / q) := by rw [← log_inv, inv_div]
  have hqs : q * (s / q - 1) = s - q := by field_simp
  rw [h']
  linarith

private theorem sub_lt_mul_log_div {q s : ℝ} (hq : 0 < q) (hs : 0 < s) (hne : s ≠ q) :
    q - s < q * log (q / s) := by
  have hne' : s / q ≠ 1 := fun h => hne (by rwa [div_eq_one_iff_eq hq.ne'] at h)
  have h := mul_lt_mul_of_pos_left (log_lt_sub_one_of_pos (div_pos hs hq) hne') hq
  have h' : log (q / s) = -log (s / q) := by rw [← log_inv, inv_div]
  have hqs : q * (s / q - 1) = s - q := by field_simp
  rw [h']
  linarith

-- The divergence between the two-point laws `(σ a, σ (-a))` and `(σ b, σ (-b))`.
private noncomputable def sigmoidKL (a b : ℝ) : ℝ :=
  sigmoid a * log (sigmoid a / sigmoid b) + sigmoid (-a) * log (sigmoid (-a) / sigmoid (-b))

private theorem sigmoidKL_nonneg (a b : ℝ) : 0 ≤ sigmoidKL a b := by
  have h1 := sub_le_mul_log_div (sigmoid_pos a) (sigmoid_pos b)
  have h2 := sub_le_mul_log_div (sigmoid_pos (-a)) (sigmoid_pos (-b))
  rw [sigmoid_neg, sigmoid_neg] at h2
  unfold sigmoidKL
  rw [sigmoid_neg, sigmoid_neg]
  linarith

private theorem sigmoidKL_eq_zero_iff (a b : ℝ) : sigmoidKL a b = 0 ↔ b = a := by
  constructor
  · intro h
    by_contra hne
    have hne' : sigmoid b ≠ sigmoid a := fun h' => hne (sigmoid_injective h')
    have h1 := sub_lt_mul_log_div (sigmoid_pos a) (sigmoid_pos b) hne'
    have h2 := sub_le_mul_log_div (sigmoid_pos (-a)) (sigmoid_pos (-b))
    rw [sigmoid_neg, sigmoid_neg] at h2
    unfold sigmoidKL at h
    rw [sigmoid_neg, sigmoid_neg] at h
    linarith
  · rintro rfl
    simp [sigmoidKL, div_self (sigmoid_pos _).ne']

/-! ### The population loss under Bradley–Terry preferences -/

variable [Fintype X] [Fintype Y]

-- Exchanging the two responses of a pair does not change a sum with weights `w y * w y'`.
private theorem sum_sum_mul_swap (w : Y → ℝ) (F : Y → Y → ℝ) :
    ∑ y, ∑ y', w y * w y' * F y' y = ∑ y, ∑ y', w y * w y' * F y y' := by
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun y' _ => by ring

-- The loss of `r` exceeds that of `r⋆` by half an expected divergence.
private theorem bradleyTerryPopulationLoss_sub (ρ : PMF X) (μ : X → PMF Y) (rs r : X × Y → ℝ) :
    bradleyTerryPopulationLoss ρ μ (bradleyTerry rs) r -
        bradleyTerryPopulationLoss ρ μ (bradleyTerry rs) rs =
      (1 / 2) * ∑ x, (ρ x).toReal * ∑ y, ∑ y', (μ x y).toReal * (μ x y').toReal *
        sigmoidKL (rs (x, y) - rs (x, y')) (r (x, y) - r (x, y')) := by
  simp only [bradleyTerryPopulationLoss, bradleyTerry_eq_sigmoid]
  rw [mul_sum, neg_sub_neg, ← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  set w : Y → ℝ := fun y => (μ x y).toReal with hw
  set F : Y → Y → ℝ := fun y y' => sigmoid (rs (x, y) - rs (x, y')) *
    (log (sigmoid (rs (x, y) - rs (x, y'))) - log (sigmoid (r (x, y) - r (x, y')))) with hF
  have hKL : ∀ y y', sigmoidKL (rs (x, y) - rs (x, y')) (r (x, y) - r (x, y')) =
      F y y' + F y' y := by
    intro y y'
    simp only [sigmoidKL, hF]
    rw [show rs (x, y') - rs (x, y) = -(rs (x, y) - rs (x, y')) by ring,
      show r (x, y') - r (x, y) = -(r (x, y) - r (x, y')) by ring,
      log_div (sigmoid_pos _).ne' (sigmoid_pos _).ne',
      log_div (sigmoid_pos _).ne' (sigmoid_pos _).ne']
  have hsum : ∑ y, ∑ y', w y * w y' *
      sigmoidKL (rs (x, y) - rs (x, y')) (r (x, y) - r (x, y')) =
      2 * ∑ y, ∑ y', w y * w y' * F y y' := by
    simp only [hKL, mul_add, sum_add_distrib, sum_sum_mul_swap w F]
    ring
  change (ρ x).toReal * ∑ y, ∑ y', w y * w y' *
      (sigmoid (rs (x, y) - rs (x, y')) * log (sigmoid (rs (x, y) - rs (x, y')))) -
    (ρ x).toReal * ∑ y, ∑ y', w y * w y' *
      (sigmoid (rs (x, y) - rs (x, y')) * log (sigmoid (r (x, y) - r (x, y')))) =
    (1 / 2) * ((ρ x).toReal * ∑ y, ∑ y', w y * w y' *
      sigmoidKL (rs (x, y) - rs (x, y')) (r (x, y) - r (x, y')))
  rw [hsum, ← mul_sub, ← sum_sub_distrib]
  simp only [← sum_sub_distrib, ← mul_sub, hF]
  ring

/-- **The latent reward minimizes the population Bradley–Terry loss.** Let $X$ and $Y$ be finite
types of prompts and responses, $\rho$ a probability mass function on $X$, $\mu(\cdot \mid x)$ a
probability mass function on $Y$ for every prompt $x$, and $r^* : X \times Y \to \mathbb{R}$ a
reward. When the preferences are those of the Bradley–Terry model of $r^*$,
$p^*(y \succ y' \mid x) = \sigma(r^*(x, y) - r^*(x, y'))$ with $\sigma(t) = 1/(1 + e^{-t})$, every
reward $r : X \times Y \to \mathbb{R}$ has population Bradley–Terry loss

$$\mathcal{L}_{\mathrm{BT}}(r) = -\sum_{x \in X} \rho(x) \sum_{y, y' \in Y}
  \mu(y \mid x)\, \mu(y' \mid x)\, p^*(y \succ y' \mid x)
  \log \sigma\bigl(r(x, y) - r(x, y')\bigr) \ \ge\ \mathcal{L}_{\mathrm{BT}}(r^*)
  = \frac{1}{2} \sum_{x \in X} \rho(x) \sum_{y, y' \in Y} \mu(y \mid x)\, \mu(y' \mid x)\,
  H\bigl(p^*(y \succ y' \mid x)\bigr),$$

where $H(q) = -q \log q - (1 - q) \log (1 - q)$ is the binary entropy and $\log$ is the natural
logarithm.

Source: derived here. -/
theorem bradleyTerryPopulationLoss_bradleyTerry_le (ρ : PMF X) (μ : X → PMF Y)
    (rs r : X × Y → ℝ) :
    bradleyTerryPopulationLoss ρ μ (bradleyTerry rs) rs ≤
        bradleyTerryPopulationLoss ρ μ (bradleyTerry rs) r ∧
      bradleyTerryPopulationLoss ρ μ (bradleyTerry rs) rs =
        (1 / 2) * ∑ x, (ρ x).toReal * ∑ y, ∑ y', (μ x y).toReal * (μ x y').toReal *
          binEntropy (bradleyTerry rs x y y') := by
  constructor
  · have h := bradleyTerryPopulationLoss_sub ρ μ rs r
    have hnn : 0 ≤ ∑ x, (ρ x).toReal * ∑ y, ∑ y', (μ x y).toReal * (μ x y').toReal *
        sigmoidKL (rs (x, y) - rs (x, y')) (r (x, y) - r (x, y')) :=
      sum_nonneg fun x _ => mul_nonneg ENNReal.toReal_nonneg (sum_nonneg fun y _ =>
        sum_nonneg fun y' _ => mul_nonneg (mul_nonneg ENNReal.toReal_nonneg
          ENNReal.toReal_nonneg) (sigmoidKL_nonneg _ _))
    linarith
  · simp only [bradleyTerryPopulationLoss, bradleyTerry_eq_sigmoid]
    rw [mul_sum, ← sum_neg_distrib]
    refine sum_congr rfl fun x _ => ?_
    set w : Y → ℝ := fun y => (μ x y).toReal with hw
    set G : Y → Y → ℝ := fun y y' => negMulLog (sigmoid (rs (x, y) - rs (x, y'))) with hG
    have hH : ∀ y y', binEntropy (sigmoid (rs (x, y) - rs (x, y'))) = G y y' + G y' y := by
      intro y y'
      simp only [binEntropy_eq_negMulLog_add_negMulLog_one_sub, hG]
      rw [← sigmoid_neg, neg_sub]
    have hsum : ∑ y, ∑ y', w y * w y' * binEntropy (sigmoid (rs (x, y) - rs (x, y'))) =
        2 * ∑ y, ∑ y', w y * w y' * G y y' := by
      simp only [hH, mul_add, sum_add_distrib, sum_sum_mul_swap w G]
      ring
    change -((ρ x).toReal * ∑ y, ∑ y', w y * w y' *
        (sigmoid (rs (x, y) - rs (x, y')) * log (sigmoid (rs (x, y) - rs (x, y'))))) =
      1 / 2 * ((ρ x).toReal * ∑ y, ∑ y', w y * w y' *
        binEntropy (sigmoid (rs (x, y) - rs (x, y'))))
    rw [hsum]
    simp only [hG, negMulLog, neg_mul, mul_neg, sum_neg_distrib]
    ring

/-- **Bradley–Terry preferences identify the reward up to a function of the prompt.** Let $X$ and
$Y$ be finite types of prompts and responses, $\rho$ a probability mass function on $X$, and
$\mu(\cdot \mid x)$ a probability mass function on $Y$ that charges every response, for every
prompt $x$. Let the preferences be those of the Bradley–Terry model of a reward
$r^* : X \times Y \to \mathbb{R}$, $p^*(y \succ y' \mid x) = \sigma(r^*(x, y) - r^*(x, y'))$ with
$\sigma(t) = 1/(1 + e^{-t})$. Then a reward $r : X \times Y \to \mathbb{R}$ minimizes the
population Bradley–Terry loss

$$\mathcal{L}_{\mathrm{BT}}(r) = -\sum_{x \in X} \rho(x) \sum_{y, y' \in Y}
  \mu(y \mid x)\, \mu(y' \mid x)\, p^*(y \succ y' \mid x)
  \log \sigma\bigl(r(x, y) - r(x, y')\bigr)$$

over all rewards if and only if, at every prompt $x$ with $\rho(x) > 0$, the difference
$r(x, y) - r^*(x, y)$ is the same for all responses $y$.

Source: derived here. -/
theorem bradleyTerryPopulationLoss_bradleyTerry_minimizer_iff (ρ : PMF X) (μ : X → PMF Y)
    (hμ : ∀ x y, μ x y ≠ 0) (rs r : X × Y → ℝ) :
    (∀ r' : X × Y → ℝ, bradleyTerryPopulationLoss ρ μ (bradleyTerry rs) r ≤
        bradleyTerryPopulationLoss ρ μ (bradleyTerry rs) r') ↔
      ∀ x, ρ x ≠ 0 → ∃ c : ℝ, ∀ y, r (x, y) - rs (x, y) = c := by
  have hsub := bradleyTerryPopulationLoss_sub ρ μ rs r
  have hw : ∀ x y, 0 < (μ x y).toReal := fun x y =>
    ENNReal.toReal_pos (hμ x y) ((μ x).apply_ne_top y)
  constructor
  · intro hmin x hx
    have hle := hmin rs
    have hge := (bradleyTerryPopulationLoss_bradleyTerry_le ρ μ rs r).1
    have hzero : ∑ x, (ρ x).toReal * ∑ y, ∑ y', (μ x y).toReal * (μ x y').toReal *
        sigmoidKL (rs (x, y) - rs (x, y')) (r (x, y) - r (x, y')) = 0 := by linarith
    have hterm := (sum_eq_zero_iff_of_nonneg fun x _ => mul_nonneg ENNReal.toReal_nonneg
      (sum_nonneg fun y _ => sum_nonneg fun y' _ => mul_nonneg (mul_nonneg
        ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (sigmoidKL_nonneg _ _))).1 hzero x
      (mem_univ x)
    have hρ : 0 < (ρ x).toReal := ENNReal.toReal_pos hx (ρ.apply_ne_top x)
    have hinner := (mul_eq_zero.1 (hterm)).resolve_left hρ.ne'
    have hpair : ∀ y y', r (x, y) - r (x, y') = rs (x, y) - rs (x, y') := by
      intro y y'
      have h1 := (sum_eq_zero_iff_of_nonneg fun y _ => sum_nonneg fun y' _ => mul_nonneg
        (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (sigmoidKL_nonneg _ _)).1
        hinner y (mem_univ y)
      have h2 := (sum_eq_zero_iff_of_nonneg fun y' _ => mul_nonneg
        (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (sigmoidKL_nonneg _ _)).1
        h1 y' (mem_univ y')
      have h3 := (mul_eq_zero.1 h2).resolve_left (mul_pos (hw x y) (hw x y')).ne'
      exact (sigmoidKL_eq_zero_iff _ _).1 h3
    obtain ⟨y₀, -⟩ := (μ x).support_nonempty
    exact ⟨r (x, y₀) - rs (x, y₀), fun y => by linarith [hpair y y₀]⟩
  · intro hc r'
    have hzero : ∑ x, (ρ x).toReal * ∑ y, ∑ y', (μ x y).toReal * (μ x y').toReal *
        sigmoidKL (rs (x, y) - rs (x, y')) (r (x, y) - r (x, y')) = 0 := by
      refine sum_eq_zero fun x _ => ?_
      by_cases hx : ρ x = 0
      · rw [hx, ENNReal.toReal_zero, zero_mul]
      · obtain ⟨c, hc⟩ := hc x hx
        refine mul_eq_zero_of_right _ (sum_eq_zero fun y _ => sum_eq_zero fun y' _ => ?_)
        have : r (x, y) - r (x, y') = rs (x, y) - rs (x, y') := by
          linarith [hc y, hc y']
        rw [this, (sigmoidKL_eq_zero_iff _ _).2 rfl, mul_zero]
    have hge := (bradleyTerryPopulationLoss_bradleyTerry_le ρ μ rs r').1
    linarith

/-- **With every prompt charged, the minimizers are the rewards equivalent to the latent one.** Let
$X$ and $Y$ be finite types of prompts and responses, $\rho$ a probability mass function on $X$
with $\rho(x) > 0$ for every prompt $x$, and $\mu(\cdot \mid x)$ a probability mass function on
$Y$ that charges every response, for every prompt $x$. Let the preferences be those of the
Bradley–Terry model of a reward $r^* : X \times Y \to \mathbb{R}$,
$p^*(y \succ y' \mid x) = \sigma(r^*(x, y) - r^*(x, y'))$ with $\sigma(t) = 1/(1 + e^{-t})$. Then
a reward $r$ minimizes the population Bradley–Terry loss over all rewards if and only if $r$ is
equivalent to $r^*$: $r(x, y) - r^*(x, y) = f(x)$ for all $x$ and $y$, for some
$f : X \to \mathbb{R}$.

Source: derived here. -/
theorem bradleyTerryPopulationLoss_bradleyTerry_minimizer_iff_rewardSetoid (ρ : PMF X)
    (hρ : ∀ x, ρ x ≠ 0) (μ : X → PMF Y) (hμ : ∀ x y, μ x y ≠ 0) (rs r : X × Y → ℝ) :
    (∀ r' : X × Y → ℝ, bradleyTerryPopulationLoss ρ μ (bradleyTerry rs) r ≤
        bradleyTerryPopulationLoss ρ μ (bradleyTerry rs) r') ↔ rewardSetoid X Y r rs := by
  rw [bradleyTerryPopulationLoss_bradleyTerry_minimizer_iff ρ μ hμ, rewardSetoid_apply]
  constructor
  · intro h
    choose f hf using fun x => h x (hρ x)
    exact ⟨f, fun x y => hf x y⟩
  · rintro ⟨f, hf⟩ x _
    exact ⟨f x, hf x⟩

end Cslib.MachineLearning
