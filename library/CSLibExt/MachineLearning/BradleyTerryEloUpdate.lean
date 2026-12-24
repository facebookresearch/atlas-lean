/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.BradleyTerryPlackettLuce
public import CSLibExt.MachineLearning.Discriminative.LogisticRegression
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# The Bradley–Terry loss and the Elo update

Players $i$ of a finite set carry ratings $s_i \in \mathbb{R}$. In the Bradley–Terry model with
scale $\sigma > 0$, player $i$ beats player $j$ with probability
$P_s(i \succ j) = 1/(1 + e^{-(s_i - s_j)/\sigma})$. The loss of a game won by $i$ against $j$ is
$-\log P_s(i \succ j)$. It is convex in the ratings and its gradient is
$-\frac{1 - P_s(i \succ j)}{\sigma}(e_i - e_j)$. The Elo update, which moves $K(1 - P_s(i \succ j))$
rating points from the loser to the winner, is the gradient step of size $K\sigma$ on this loss.
Averaged over games, the update is the gradient step on the population loss. When games follow
the Bradley–Terry model with ratings $s^\star$, the population loss has zero gradient at $s^\star$.

## Main definitions and statements

* `pairLoss σ i j s`: the loss $-\log P_s(i \succ j)$ of a game won by `i` against `j`.
* `eloUpdate K σ i j s`: the Elo update after `i` beats `j`.
* `eloUpdate_eq_sub_gradient`: it is the gradient step of size `K * σ` and keeps the total rating.
* `sum_smul_eloUpdate_sub`: the average update under weights on games is minus `K * σ` times the
  gradient of the population loss.
* `gradient_populationLoss_bradleyTerry_eq_zero`: for games drawn from the Bradley–Terry model
  with ratings `s⋆`, the population loss has zero gradient at `s⋆`, where the average update
  vanishes.

The convexity and the gradient of the game loss (`pairLoss_spec`) are the one-sample case of
main's `LogisticRegression.convexOn_risk` and `hasGradientAt_risk`; `populationLoss_spec` sums
them.

## References

* R. Rafailov, A. Sharma, E. Mitchell, C. D. Manning, S. Ermon and C. Finn, *Direct Preference
  Optimization: Your Language Model is Secretly a Reward Model*, NeurIPS 2023 (not read;
  unverified).
* M. Gheshlaghi Azar, M. Rowland, B. Piot, D. Guo, D. Calandriello, M. Valko and R. Munos, *A
  General Theoretical Paradigm to Understand Learning from Human Preferences*, AISTATS 2024 (not
  read; unverified).
* A. E. Elo, *The Rating of Chessplayers, Past and Present*, 1978 (not read; unverified).

## Implementation notes

Ratings are points of `EuclideanSpace ℝ ι`, so gradients are vectors of ratings; `e_i` is
`EuclideanSpace.single i 1`. The loss is main's `LogisticRegression.logLoss true` composed with
the linear map `s ↦ (s i - s j) / σ`, and the win probability is main's Bradley–Terry preference
for the reward `s / σ` (`winProb_eq_bradleyTerry`). For chess ratings, `σ = 400 / log 10` gives
the base-10 form `1 / (1 + 10 ^ ((s j - s i) / 400))`.
-/

@[expose] public section

namespace Cslib.MachineLearning.EloRating

open Real Finset InnerProductSpace
open Cslib.MachineLearning.LogisticRegression (logLoss convexOn_logLoss hasDerivAt_logLoss)
open scoped Gradient

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### The win probability and the loss of a game -/

-- The Bradley–Terry probability `1 / (1 + e^{-(s i - s j) / σ})` that `i` beats `j`.
@[nolint docBlame]
noncomputable def winProb (σ : ℝ) (s : EuclideanSpace ℝ ι) (i j : ι) : ℝ :=
  sigmoid ((s i - s j) / σ)

omit [Fintype ι] [DecidableEq ι] in
-- The win probability is main's Bradley–Terry preference for the reward `s / σ` at one prompt.
theorem winProb_eq_bradleyTerry (σ : ℝ) (s : EuclideanSpace ℝ ι) (i j : ι) :
    winProb σ s i j = bradleyTerry (fun q : Unit × ι => s q.2 / σ) () i j := by
  rw [bradleyTerry_eq_sigmoid, winProb, sub_div]

omit [Fintype ι] [DecidableEq ι] in
-- Swapping the players: `P_s(j ≻ i) = 1 - P_s(i ≻ j)`.
theorem winProb_swap (σ : ℝ) (s : EuclideanSpace ℝ ι) (i j : ι) :
    winProb σ s j i = 1 - winProb σ s i j := by
  rw [winProb, winProb, ← sigmoid_neg]
  congr 1
  ring

/-- **Bradley–Terry loss of a game.** Let $\iota$ be a finite set of players with ratings
$s \in \mathbb{R}^\iota$, and let $\sigma$ be a real scale. In the Bradley–Terry model with scale
$\sigma$, player $i$ beats player $j$ with probability
$P_s(i \succ j) = 1/(1 + e^{-(s_i - s_j)/\sigma})$, with $t / 0 = 0$. The loss of a game won by
$i$ against $j$ is

$$\ell_\sigma(s; i \succ j) = -\log P_s(i \succ j),$$

where $\log$ is the natural logarithm. For $i = j$, $P_s(i \succ i) = 1/2$ and the loss is
$\log 2$.

Source: the loss is the negative log-likelihood of one comparison under the Bradley–Terry model,
with $s_i / \sigma$ as the reward of player $i$; the model and the loss are those of R. Rafailov,
A. Sharma, E. Mitchell, C. D. Manning, S. Ermon and C. Finn, *Direct Preference Optimization: Your
Language Model is Secretly a Reward Model*, NeurIPS 2023, Section 3, equations (1) and (2) (not
read; unverified), and of M. Gheshlaghi Azar, M. Rowland, B. Piot, D. Guo, D. Calandriello,
M. Valko and R. Munos, *A General Theoretical Paradigm to Understand Learning from Human
Preferences*, AISTATS 2024, Section 3.1.1, equations (1) and (2) (not read; unverified). -/
noncomputable def pairLoss (σ : ℝ) (i j : ι) (s : EuclideanSpace ℝ ι) : ℝ :=
  -log (winProb σ s i j)

-- The linear map `s ↦ (s i - s j) / σ`.
@[nolint docBlame]
noncomputable def diffMap (σ : ℝ) (i j : ι) : StrongDual ℝ (EuclideanSpace ℝ ι) :=
  σ⁻¹ • (EuclideanSpace.proj i - EuclideanSpace.proj j)

omit [Fintype ι] [DecidableEq ι] in
-- The values of the linear map `s ↦ (s i - s j) / σ`.
theorem diffMap_apply (σ : ℝ) (i j : ι) (s : EuclideanSpace ℝ ι) :
    diffMap σ i j s = (s i - s j) / σ := by
  simp [diffMap, div_eq_inv_mul]

omit [Fintype ι] [DecidableEq ι] in
-- The game loss is the log-loss of the label `true` at the score `(s i - s j) / σ`.
theorem pairLoss_eq_logLoss (σ : ℝ) (i j : ι) (s : EuclideanSpace ℝ ι) :
    pairLoss σ i j s = logLoss true ((s i - s j) / σ) := by
  rw [pairLoss, winProb, LogisticRegression.logLoss_eq_neg_log,
    LogisticRegression.bernoulliDist_weights, unitInterval.coe_sigmoid]
  rfl

-- The gradient direction `e_i - e_j`.
@[nolint docBlame]
noncomputable def gameDir (i j : ι) : EuclideanSpace ℝ ι :=
  EuclideanSpace.single i 1 - EuclideanSpace.single j 1

-- The inner product with `e_i - e_j` is the difference of two coordinates.
theorem inner_gameDir (i j : ι) (v : EuclideanSpace ℝ ι) :
    ⟪gameDir i j, v⟫_ℝ = v i - v j := by
  simp [gameDir, inner_sub_left, EuclideanSpace.inner_single_left]

-- Convexity and gradient of the game loss: it is convex in the ratings, with gradient
-- `-((1 - P_s(i ≻ j)) / σ) • (e_i - e_j)` (zero for `i = j`). This is the one-sample case of main's
-- logistic-regression risk lemmas `LogisticRegression.convexOn_risk` and `hasGradientAt_risk`,
-- with the feature `(e_i - e_j) / σ` and the label `true`, written in rating coordinates.
theorem pairLoss_spec (σ : ℝ) (i j : ι) :
    ConvexOn ℝ Set.univ (pairLoss σ i j) ∧
      ∀ s, HasGradientAt (pairLoss σ i j)
        (-((1 - winProb σ s i j) / σ) • gameDir i j) s := by
  have hfun : pairLoss σ i j = logLoss true ∘ diffMap σ i j := by
    funext s
    rw [pairLoss_eq_logLoss, Function.comp_apply, diffMap_apply]
  refine ⟨?_, fun s => ?_⟩
  · rw [hfun]
    exact (convexOn_logLoss true).comp_linearMap (diffMap σ i j).toLinearMap
  · rw [hasGradientAt_iff_hasFDerivAt, hfun]
    have h := (hasDerivAt_logLoss true (diffMap σ i j s)).comp_hasFDerivAt s
      (diffMap σ i j).hasFDerivAt
    convert h using 1
    ext v
    rw [toDual_apply_apply, real_inner_smul_left, inner_gameDir, smul_apply,
      diffMap_apply, diffMap_apply, smul_eq_mul, winProb, LogisticRegression.ind]
    simp only [ite_true]
    ring

/-! ### Weighted sums of game losses -/

-- A finite sum of functions with gradients has the sum of the gradients as its gradient.
private theorem hasGradientAt_sum {α F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] (u : Finset α) {f : α → F → ℝ} {g : α → F} {x : F}
    (h : ∀ k ∈ u, HasGradientAt (f k) (g k) x) :
    HasGradientAt (fun y => ∑ k ∈ u, f k y) (∑ k ∈ u, g k) x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_sum]
  exact HasFDerivAt.fun_sum fun k hk => h k hk

private theorem hasGradientAt_const_mul {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace F] {f : F → ℝ} {g x : F} (h : HasGradientAt f g x)
    (c : ℝ) :
    HasGradientAt (fun y => c * f y) (c • g) x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_smulₛₗ, starRingEnd_apply, star_trivial]
  exact (hasGradientAt_iff_hasFDerivAt.mp h).const_mul c

-- The population loss `L_w(s) = ∑ i j, w i j * ℓ(s; i ≻ j)`: for all real weights its gradient
-- is the weighted sum of the game gradients, and for nonnegative weights it is convex (a
-- nonnegative combination of convex functions, as in main's `convexOn_finset_sum`).
theorem populationLoss_spec (σ : ℝ) (w : ι → ι → ℝ) :
    (∀ s, HasGradientAt (fun s => ∑ i, ∑ j, w i j * pairLoss σ i j s)
      (∑ i, ∑ j, w i j • (-((1 - winProb σ s i j) / σ) • gameDir i j)) s) ∧
    ((∀ i j, 0 ≤ w i j) → ConvexOn ℝ Set.univ fun s => ∑ i, ∑ j, w i j * pairLoss σ i j s) := by
  refine ⟨fun s => hasGradientAt_sum _ fun i _ => hasGradientAt_sum _ fun j _ =>
    hasGradientAt_const_mul ((pairLoss_spec σ i j).2 s) (w i j), fun hw => ?_⟩
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  simp only [smul_eq_mul, mul_sum]
  rw [← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  have h := (pairLoss_spec σ i j).1.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
  simp only [smul_eq_mul] at h
  nlinarith [mul_le_mul_of_nonneg_left h (hw i j)]

/-! ### The Elo update -/

/-- **Elo update.** Let $\iota$ be a finite set of players with ratings $s \in \mathbb{R}^\iota$,
$\sigma$ a real scale and $K$ a real step. For players $i \ne j$, let
$E = P_s(i \succ j) = 1/(1 + e^{-(s_i - s_j)/\sigma})$, with $t / 0 = 0$, be the Bradley–Terry
probability that $i$ beats $j$; at $\sigma = 0$ it is $1/2$. After $i$ beats $j$, the Elo update
moves $K(1 - E)$ rating points from $j$ to $i$:

$$s_i' = s_i + K(1 - E), \qquad s_j' = s_j - K(1 - E),$$

and $s_k' = s_k$ for every other player $k$. For $i = j$ the ratings do not change.

Source: introduced here. Background: A. E. Elo, *The Rating of Chessplayers, Past and Present*,
1978 (not read; unverified). -/
noncomputable def eloUpdate (K σ : ℝ) (i j : ι) (s : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  s + (K * (1 - winProb σ s i j)) • gameDir i j

/-- **The Elo update is a gradient step on the Bradley–Terry loss.** Let $\iota$ be a finite set of
players with ratings $s \in \mathbb{R}^\iota$, $\sigma$ a real scale with $\sigma \ne 0$ and $K$ a
real step. Let $P_s(i \succ j) = 1/(1 + e^{-(s_i - s_j)/\sigma})$, let
$\ell_\sigma(s; i \succ j) = -\log P_s(i \succ j)$ be the loss of a game won by $i$ against $j$,
and let $s'$ be the Elo update of $s$ after $i$ beats $j$: $s_i' = s_i + K(1 - P_s(i \succ j))$,
$s_j' = s_j - K(1 - P_s(i \succ j))$ for $i \ne j$, every other rating unchanged. Then

$$s' = s - K\sigma\, \nabla_s \ell_\sigma(s; i \succ j),$$

and the total rating is kept: $\sum_{k} s'_k = \sum_k s_k$.

Source: derived here. -/
theorem eloUpdate_eq_sub_gradient {σ : ℝ} (hσ : σ ≠ 0) (K : ℝ) (i j : ι)
    (s : EuclideanSpace ℝ ι) :
    eloUpdate K σ i j s = s - (K * σ) • ∇ (pairLoss σ i j) s ∧
      ∑ k, eloUpdate K σ i j s k = ∑ k, s k := by
  refine ⟨?_, ?_⟩
  · have hc : K * σ * -((1 - winProb σ s i j) / σ) = -(K * (1 - winProb σ s i j)) := by
      field_simp
    rw [((pairLoss_spec σ i j).2 s).gradient, eloUpdate, smul_smul, hc, neg_smul, sub_neg_eq_add]
  · simp [eloUpdate, gameDir, sum_add_distrib, mul_sub, sum_sub_distrib, mul_ite]

/-- **The average Elo update is a gradient step on the population loss.** Let $\iota$ be a finite
set of players with ratings $s \in \mathbb{R}^\iota$, $\sigma$ a real scale with $\sigma \ne 0$, $K$
a real step and $w : \iota \times \iota \to \mathbb{R}$ weights on games (every real value is
allowed), $w(i, j)$ standing for the probability of a game won by $i$ against $j$. Let
$P_s(i \succ j) = 1/(1 + e^{-(s_i - s_j)/\sigma})$,
let $L_w(s) = \sum_{i, j} w(i, j)\, (-\log P_s(i \succ j))$ be the population loss, and let
$s'_{ij}$ be the Elo update of $s$ after $i$ beats $j$. Then

$$\sum_{i, j} w(i, j)\, (s'_{ij} - s) = -K\sigma\, \nabla L_w(s).$$

When $w$ is a probability distribution on games, the left side is the expected Elo update.

Source: derived here. -/
theorem sum_smul_eloUpdate_sub {σ : ℝ} (hσ : σ ≠ 0) (K : ℝ) (w : ι → ι → ℝ)
    (s : EuclideanSpace ℝ ι) :
    ∑ i, ∑ j, w i j • (eloUpdate K σ i j s - s) =
      -(K * σ) • ∇ (fun s => ∑ i, ∑ j, w i j * pairLoss σ i j s) s := by
  rw [((populationLoss_spec σ w).1 s).gradient, smul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [smul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [eloUpdate, add_sub_cancel_left, smul_smul, smul_smul, smul_smul]
  congr 1
  field_simp

omit [DecidableEq ι] in
-- A double sum of an antisymmetric family of vectors vanishes.
private theorem sum_sum_eq_zero_of_antisymm (f : ι → ι → EuclideanSpace ℝ ι)
    (h : ∀ i j, f j i = -f i j) : ∑ i, ∑ j, f i j = 0 := by
  have h2 : ∑ j, ∑ i, f i j = -∑ j, ∑ i, f j i := by
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun j _ => by
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun i _ => h j i
  have h' : ∑ i, ∑ j, f i j = -∑ i, ∑ j, f i j := sum_comm.trans h2
  have h3 : (2 : ℝ) • ∑ i, ∑ j, f i j = 0 := by
    rw [two_smul]
    nth_rewrite 2 [h']
    exact add_neg_cancel _
  exact (smul_eq_zero.mp h3).resolve_left two_ne_zero

/-- **The true ratings are a stationary point of the Bradley–Terry population loss.** Let $\iota$
be a finite set of players, $\sigma$ any real scale, $K$ a real step,
$s^\star \in \mathbb{R}^\iota$ true ratings and $q : \iota \times \iota \to \mathbb{R}$ weights on
pairings (every real value is allowed), $q(i, j)$ standing for the probability that $i$ and $j$
play. Let $P_s(i \succ j) = 1/(1 + e^{-(s_i - s_j)/\sigma})$, with $t / 0 = 0$. If a pairing
$(i, j)$ is won by $i$ with probability $P_{s^\star}(i \succ j)$ and by $j$ otherwise, a game won
by $i$ against $j$ has probability
$w^\star(i, j) = (q(i, j) + q(j, i))\, P_{s^\star}(i \succ j)$. Let
$L^\star(s) = \sum_{i, j} w^\star(i, j)\, (-\log P_s(i \succ j))$ be the population loss and
$s'_{ij}$ the Elo update of $s^\star$ after $i$ beats $j$. Then

$$\nabla L^\star(s^\star) = 0 \qquad \text{and} \qquad
  \sum_{i, j} w^\star(i, j)\, (s'_{ij} - s^\star) = 0:$$

at the true ratings the average Elo update vanishes.

Source: derived here. -/
theorem gradient_populationLoss_bradleyTerry_eq_zero (σ K : ℝ) (q : ι → ι → ℝ)
    (sstar : EuclideanSpace ℝ ι) :
    ∇ (fun s => ∑ i, ∑ j, (q i j + q j i) * winProb σ sstar i j * pairLoss σ i j s) sstar = 0 ∧
      ∑ i, ∑ j, ((q i j + q j i) * winProb σ sstar i j) •
        (eloUpdate K σ i j sstar - sstar) = 0 := by
  have hd : ∀ i j : ι, gameDir j i = -gameDir i j := fun i j => by simp [gameDir]
  have hgrad := ((populationLoss_spec σ fun i j => (q i j + q j i) * winProb σ sstar i j).1
    sstar).gradient
  refine ⟨hgrad.trans (sum_sum_eq_zero_of_antisymm _ fun i j => ?_),
    sum_sum_eq_zero_of_antisymm _ fun i j => ?_⟩
  · beta_reduce
    rw [winProb_swap σ sstar i j, hd i j]
    simp only [smul_neg, smul_smul]
    congr 2
    ring
  · beta_reduce
    simp only [eloUpdate, add_sub_cancel_left]
    rw [winProb_swap σ sstar i j, hd i j]
    simp only [smul_neg, smul_smul]
    congr 2
    ring

end Cslib.MachineLearning.EloRating
