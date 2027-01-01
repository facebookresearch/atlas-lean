/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.DirectPreferenceOptimization
public import CSLibExt.MachineLearning.EquivalentRewardPreferences
public import CSLibExt.MachineLearning.KLRegularizedOptimalPolicy
import MathlibExt.Probability.FiniteProbability

/-!
# Rewards and preferences through the KL-regularized optimal policy

For a reward $r$, a reference policy $\pi_{\mathrm{ref}}$ and $\beta > 0$, the KL-regularized
optimal policy is $\pi_r(y \mid x) = \pi_{\mathrm{ref}}(y \mid x)\, e^{r(x,y)/\beta} / Z_r(x)$.
Taking logarithms gives back the reward from the policy, up to a function of the prompt. Can rewards
then be replaced by policies, through the implicit reward
$r_\pi(x, y) = \beta \log(\pi(y \mid x)/\pi_{\mathrm{ref}}(y \mid x))$, without losing anything
that preferences can see?

* `implicitReward_optimalPolicy`: at a response the reference charges,
  $r_{\pi_r}(x, y) = r(x, y) - \beta \log Z_r(x)$.
* `implicitReward_optimalPolicy_spec`: when the reference charges every response, every reward is
  the implicit reward of its optimal policy plus $\beta \log Z_r$; every class of rewards that
  differ by a function of the prompt contains exactly one implicit reward of a positive policy,
  namely $r_{\pi_r}$ in the class of $r$; and the optimal policy of $r_\pi$ is $\pi$ itself.
* `bradleyTerry_plackettLuce_implicitReward_optimalPolicy`: Bradley–Terry and Plackett–Luce
  preferences of a reward $r$ are those of the implicit reward of $\pi_r$, at responses the
  reference charges.

**Reading.** Preferences under these models see a reward only through differences between
responses to one prompt, and the term $\beta \log Z_r(x)$ cancels in them. Fitting a policy
through its implicit reward is therefore fitting a reward, and the optimal policy of the fitted
reward is the fitted policy.

## Conventions

The coefficient $\beta$ is any nonzero real number; for $\beta > 0$ the tilted policy $\pi_r$ is
the optimal policy of KL-regularized reward maximization. Prompts form any type and responses a
finite type.

## References

* R. Rafailov, A. Sharma, E. Mitchell, C. D. Manning, S. Ermon and C. Finn, *Direct Preference
  Optimization: Your Language Model is Secretly a Reward Model*, NeurIPS 2023.
-/

@[expose] public section

namespace Cslib.MachineLearning

open Finset KLRegularizedReward
open MathlibExt.Probability.FiniteProbability (sum_toReal_eq_one)

variable {X Y : Type*} [Fintype Y]

omit [Fintype Y] in
-- A mass is positive exactly when it is nonzero.
private theorem toReal_pos_iff' (q : PMF Y) (y : Y) : 0 < (q y).toReal ↔ q y ≠ 0 :=
  ⟨fun h h0 ↦ by simp [h0] at h, fun h ↦ ENNReal.toReal_pos h (PMF.apply_ne_top q y)⟩

/-- **For finitely many responses and β ≠ 0, at a response the reference charges, the implicit
reward of the tilted policy is the reward
minus a function of the prompt.** Let $X$ be a type of prompts, $Y$ a finite type of responses,
$r : X \times Y \to \mathbb{R}$ a reward, $\pi_{\mathrm{ref}}$ a reference policy and $\beta \ne 0$.
Let $Z_r(x) = \sum_y \pi_{\mathrm{ref}}(y \mid x)\, e^{r(x,y)/\beta}$ and
$\pi_r(y \mid x) = \pi_{\mathrm{ref}}(y \mid x)\, e^{r(x,y)/\beta} / Z_r(x)$, the optimal policy of
KL-regularized reward maximization when $\beta > 0$. For every prompt $x$ and response $y$ with
$\pi_{\mathrm{ref}}(y \mid x) > 0$,

$$
\beta \log \frac{\pi_r(y \mid x)}{\pi_{\mathrm{ref}}(y \mid x)} = r(x, y) - \beta \log Z_r(x).
$$

Source: R. Rafailov, A. Sharma, E. Mitchell, C. D. Manning, S. Ermon and C. Finn, *Direct
Preference Optimization: Your Language Model is Secretly a Reward Model*, NeurIPS 2023, in
substance. -/
theorem implicitReward_optimalPolicy (r : X × Y → ℝ) (πref : X → PMF Y) {β : ℝ} (hβ : β ≠ 0)
    {x : X} {y : Y} (hy : πref x y ≠ 0) :
    implicitReward β (optimalPolicy r πref β) πref (x, y) =
      r (x, y) - β * Real.log (partitionFunction r πref β x) := by
  have h1 : 0 < (πref x y).toReal := (toReal_pos_iff' _ _).2 hy
  have hZ := partitionFunction_pos r πref β x
  have hq : (optimalPolicy r πref β x y).toReal / (πref x y).toReal =
      Real.exp (r (x, y) / β) / partitionFunction r πref β x := by
    rw [optimalPolicy_toReal]
    field_simp
  simp only [implicitReward]
  rw [hq, Real.log_div (Real.exp_pos _).ne' hZ.ne', Real.log_exp, mul_sub,
    mul_div_cancel₀ _ hβ]

/-- **Reward reparameterization through the optimal policy.** Let $X$ be a type of prompts, $Y$ a
finite type of responses, $\beta \ne 0$, and $\pi_{\mathrm{ref}}$ a reference policy with
$\pi_{\mathrm{ref}}(y \mid x) > 0$ for all $x$ and $y$. For a reward $r$ let $Z_r$ and $\pi_r$ be
the partition function and the tilted policy
$\pi_r(y \mid x) = \pi_{\mathrm{ref}}(y \mid x)\, e^{r(x,y)/\beta} / Z_r(x)$, the optimal policy of
KL-regularized reward maximization when $\beta > 0$, and for a policy $\pi$ let
$r_\pi(x, y) = \beta \log(\pi(y \mid x)/\pi_{\mathrm{ref}}(y \mid x))$. Two rewards are equivalent
when they differ by a function of the prompt. Then:

1. $r(x, y) = r_{\pi_r}(x, y) + \beta \log Z_r(x)$ for every reward $r$ and all $x$ and $y$;
2. for every reward $r$, $\pi_r(y \mid x) > 0$ for all $x$ and $y$, and $r_{\pi_r}$ is equivalent
   to $r$;
3. if $\pi$ and $\pi'$ are policies with $\pi(y \mid x) > 0$ and $\pi'(y \mid x) > 0$ for all $x$
   and $y$, and $r_\pi$ and $r_{\pi'}$ are equivalent, then $r_\pi = r_{\pi'}$;
4. equivalent rewards $r$ and $r'$ have $r_{\pi_r} = r_{\pi_{r'}}$;
5. for a policy $\pi$ with $\pi(y \mid x) > 0$ for all $x$ and $y$, the partition function of
   $r_\pi$ is $1$ at every prompt and $\pi_{r_\pi} = \pi$.

So every class of equivalent rewards contains exactly one reward $r_\pi$ with $\pi$ positive, which
in the class of $r$ is $r_{\pi_r}$.

Source's version: the source takes $\beta > 0$ and finite sets of prompts and responses.

Source: R. Rafailov, A. Sharma, E. Mitchell, C. D. Manning, S. Ermon and C. Finn, *Direct
Preference Optimization: Your Language Model is Secretly a Reward Model*, NeurIPS 2023, in
substance. -/
theorem implicitReward_optimalPolicy_spec (πref : X → PMF Y) {β : ℝ} (hβ : β ≠ 0)
    (href : ∀ x y, πref x y ≠ 0) :
    (∀ (r : X × Y → ℝ) x y, r (x, y) =
        implicitReward β (optimalPolicy r πref β) πref (x, y) +
          β * Real.log (partitionFunction r πref β x)) ∧
      (∀ r : X × Y → ℝ, (∀ x y, optimalPolicy r πref β x y ≠ 0) ∧
        rewardSetoid X Y (implicitReward β (optimalPolicy r πref β) πref) r) ∧
      (∀ π π' : X → PMF Y, (∀ x y, π x y ≠ 0) → (∀ x y, π' x y ≠ 0) →
        rewardSetoid X Y (implicitReward β π πref) (implicitReward β π' πref) →
          implicitReward β π πref = implicitReward β π' πref) ∧
      (∀ r r' : X × Y → ℝ, rewardSetoid X Y r r' →
        implicitReward β (optimalPolicy r πref β) πref =
          implicitReward β (optimalPolicy r' πref β) πref) ∧
      ∀ π : X → PMF Y, (∀ x y, π x y ≠ 0) →
        (∀ x, partitionFunction (implicitReward β π πref) πref β x = 1) ∧
          optimalPolicy (implicitReward β π πref) πref β = π := by
  -- `exp (r_π / β) = π / πref` at a response both charge.
  have hexp : ∀ (π : X → PMF Y) x y, π x y ≠ 0 →
      Real.exp (implicitReward β π πref (x, y) / β) = (π x y).toReal / (πref x y).toReal := by
    intro π x y hπ
    have h1 : 0 < (π x y).toReal := (toReal_pos_iff' _ _).2 hπ
    have h2 : 0 < (πref x y).toReal := (toReal_pos_iff' _ _).2 (href x y)
    rw [implicitReward, mul_div_cancel_left₀ _ hβ, Real.exp_log (div_pos h1 h2)]
  have hZ1 : ∀ π : X → PMF Y, (∀ x y, π x y ≠ 0) →
      ∀ x, partitionFunction (implicitReward β π πref) πref β x = 1 := by
    intro π hπ x
    unfold partitionFunction
    rw [← sum_toReal_eq_one (π x)]
    refine sum_congr rfl fun y _ ↦ ?_
    rw [hexp π x y (hπ x y), mul_div_cancel₀ _ ((toReal_pos_iff' _ _).2 (href x y)).ne']
  refine ⟨fun r x y ↦ ?_, fun r ↦ ⟨fun x y ↦ ?_, ?_⟩, fun π π' hπ hπ' h ↦ ?_,
    fun r r' h ↦ ?_, fun π hπ ↦ ⟨hZ1 π hπ, ?_⟩⟩
  · rw [implicitReward_optimalPolicy r πref hβ (href x y)]
    ring
  · exact (optimalPolicy_eq_zero_iff _ _ _ _ _).not.2 (href x y)
  · refine rewardSetoid_apply.2 ⟨fun x ↦ -(β * Real.log (partitionFunction r πref β x)),
      fun x y ↦ ?_⟩
    rw [implicitReward_optimalPolicy r πref hβ (href x y)]
    ring
  · -- `r_π - r_{π'} = f(x)` gives `π = e^{f/β} π'`; summing over responses, `f = 0`.
    obtain ⟨f, hf⟩ := rewardSetoid_apply.1 h
    have hscale : ∀ x y, (π x y).toReal = Real.exp (f x / β) * (π' x y).toReal := by
      intro x y
      have h2 : 0 < (πref x y).toReal := (toReal_pos_iff' _ _).2 (href x y)
      have e1 := hexp π x y (hπ x y)
      have e2 := hexp π' x y (hπ' x y)
      have hsum : implicitReward β π πref (x, y) / β =
          f x / β + implicitReward β π' πref (x, y) / β := by
        rw [← add_div, ← hf x y]
        ring
      rw [hsum, Real.exp_add, e2] at e1
      field_simp at e1
      linarith
    have hf0 : ∀ x, f x = 0 := by
      intro x
      have hs := sum_toReal_eq_one (π x)
      simp_rw [hscale x, ← mul_sum, sum_toReal_eq_one (π' x), mul_one] at hs
      have := Real.exp_eq_one_iff (f x / β) |>.1 hs
      rcases div_eq_zero_iff.1 this with h0 | h0
      · exact h0
      · exact absurd h0 hβ
    funext q
    have := hf q.1 q.2
    rw [hf0] at this
    linarith
  · rw [optimalPolicy_eq_of_rewardSetoid h πref β]
  · funext x
    ext y
    rw [← ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
      optimalPolicy_toReal, hZ1 π hπ x, div_one, hexp π x y (hπ x y),
      mul_div_cancel₀ _ ((toReal_pos_iff' _ _).2 (href x y)).ne']

/-- **Preference probabilities in terms of the optimal policy.** Let $X$ be a type of prompts, $Y$
a finite type of responses, $r^* : X \times Y \to \mathbb{R}$ a reward, $\pi_{\mathrm{ref}}$ a
reference policy, $\beta \ne 0$, and $\pi^* = \pi_{r^*}$ the tilted policy
$\pi^*(y \mid x) = \pi_{\mathrm{ref}}(y \mid x)\, e^{r^*(x,y)/\beta} / Z_{r^*}(x)$, the optimal
policy of KL-regularized reward maximization when $\beta > 0$. Write
$\hat r(x, y) = \beta \log(\pi^*(y \mid x)/\pi_{\mathrm{ref}}(y \mid x))$.

1. If the preferences $p^*$ follow the Bradley–Terry model with reward $r^*$, that is,
   $p^*(y_1 \succ y_2 \mid x) = e^{r^*(x,y_1)}/(e^{r^*(x,y_1)} + e^{r^*(x,y_2)})$ for all $x$,
   $y_1$ and $y_2$, then for every prompt $x$ and responses $y_1, y_2$ with
   $\pi_{\mathrm{ref}}(y_1 \mid x) > 0$ and $\pi_{\mathrm{ref}}(y_2 \mid x) > 0$,
   $p^*(y_1 \succ y_2 \mid x) = \sigma\bigl(\hat r(x, y_1) - \hat r(x, y_2)\bigr)$, where
   $\sigma(t) = 1/(1 + e^{-t})$.
2. For every prompt $x$, responses $y_0, \dots, y_{K-1}$ with
   $\pi_{\mathrm{ref}}(y_k \mid x) > 0$ for every $k$, and every ranking $\tau$, the Plackett–Luce
   probability of $\tau$ computed with $r^*$ equals the one computed with $\hat r$.

Source's version: the source takes $\beta > 0$ and finite sets of prompts and responses.

Source: R. Rafailov, A. Sharma, E. Mitchell, C. D. Manning, S. Ermon and C. Finn, *Direct
Preference Optimization: Your Language Model is Secretly a Reward Model*, NeurIPS 2023, in
substance. -/
theorem bradleyTerry_plackettLuce_implicitReward_optimalPolicy (r : X × Y → ℝ)
    (πref : X → PMF Y) {β : ℝ} (hβ : β ≠ 0) :
    (∀ p : X → Y → Y → ℝ, p = bradleyTerry r → ∀ x y₁ y₂, πref x y₁ ≠ 0 → πref x y₂ ≠ 0 →
      p x y₁ y₂ = Real.sigmoid (implicitReward β (optimalPolicy r πref β) πref (x, y₁) -
        implicitReward β (optimalPolicy r πref β) πref (x, y₂))) ∧
      ∀ (x : X) {K : ℕ} (y : Fin K → Y), (∀ k, πref x (y k) ≠ 0) → ∀ τ : Equiv.Perm (Fin K),
        plackettLuce r x y τ =
          plackettLuce (implicitReward β (optimalPolicy r πref β) πref) x y τ := by
  set rhat := implicitReward β (optimalPolicy r πref β) πref with hrhat
  set c : X → ℝ := fun x ↦ β * Real.log (partitionFunction r πref β x) with hc
  -- The reward shifted by the prompt term, equivalent to `r`, agrees with `r̂` on the support.
  set s : X × Y → ℝ := fun q ↦ r q - c q.1 with hs
  have hsr : rewardSetoid X Y s r := rewardSetoid_apply.2 ⟨fun x ↦ -c x, fun x y ↦ by
    simp only [hs]; ring⟩
  have hagree : ∀ x y, πref x y ≠ 0 → rhat (x, y) = s (x, y) := fun x y hy ↦
    implicitReward_optimalPolicy r πref hβ hy
  refine ⟨fun p hp x y₁ y₂ h₁ h₂ ↦ ?_, fun x K y hy τ ↦ ?_⟩
  · rw [hp, bradleyTerry_eq_sigmoid, hagree x y₁ h₁, hagree x y₂ h₂]
    simp only [hs]
    ring_nf
  · rw [← (plackettLuce_eq_of_rewardSetoid hsr).1 x y τ]
    unfold plackettLuce
    refine prod_congr rfl fun k _ ↦ ?_
    rw [hagree x _ (hy _)]
    congr 1
    exact sum_congr rfl fun j _ ↦ by rw [hagree x _ (hy _)]

end Cslib.MachineLearning
