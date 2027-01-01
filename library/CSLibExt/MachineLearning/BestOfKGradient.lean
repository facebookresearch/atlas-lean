/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.ProbabilityMassFunction.ScoreFunction
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The policy gradient of the best of k answers, for real rewards

A policy $\pi_\theta$ on a finite set $Y$ of answers, a real reward $r$ on $Y$ (for instance the
score of a reward model) and $k \ge 2$ independent draws $y_1, \dots, y_k$ from $\pi_\theta$ define
the expected best reward $M_k(\theta) = \mathbb{E}\, \max_i r(y_i)$. Training for the best of $k$
answers follows its gradient. Where every $\pi_\theta(y)$ is positive and differentiable, it is a
policy gradient in two forms. In the first, each draw is weighted by its margin over the best of the
other draws, $\max(r(y_i) - \max_{j \ne i} r(y_j), 0)$, so that only a strictly best draw counts. In
the second, it is the ordinary policy gradient
$\mathbb{E}_{y \sim \pi_\theta}[R_k(r(y))\, \nabla_\theta \log \pi_\theta(y)]$ for the reward

$$R_k(a) = k\, \mathbb{E}\, \max\bigl(a - \max_{j \le k - 1} r(y'_j), 0\bigr)$$

of $k - 1$ independent draws $y'_j$ from $\pi_\theta$, a nondecreasing and convex function of the
value $a$, equal to $0$ at every $a$ at most all rewards. The margins have total mean
$k (M_k - M_{k-1})$.

* `drawMax`, `bestOfK`, `bestOfKReward`: the largest reward of draws, $M_k$ and $R_k$.
* `gradient_bestOfK`: the gradient of $M_k$ in the two forms.
* `bestOfKReward_shape`: $R_k$ is nondecreasing and convex, and $0$ at most all rewards.
* `bestOfK_weights_mass`: the total mean of the margins.

The tests compare with `CSLibExt.MachineLearning.VerifiableRewards.PassAtKGradient` for rewards
$0$ and $1$, $k = 2$ and a logistic family on 2 answers: $M_2$ is pass@2, at $\theta = 0$ the
reward form of the gradient gives the pass@2 gradient $1/4$, and each margin is the weight of the
pass@2 estimate from $n = 2$ draws less the pass@1 estimate from the other draw.

## Conventions

The gradient is Mathlib's, in a real Hilbert space of parameters, and $\log$ is the natural
logarithm. Expectations over $k$ independent draws are sums over $Y^k$ weighted by
$\prod_i \pi(y_i)$, and the largest reward of no draw is $0$.

## References

* Y. Tang, K. Zheng, G. Synnaeve and R. Munos, *Optimizing language models for inference time
  objectives using reinforcement learning*, preprint, 2025.
* Y. Chow et al., *Inference-aware fine-tuning for best-of-N sampling in large language models*,
  ICLR 2025.
-/

@[expose] public section

open Finset InnerProductSpace
open scoped Gradient

namespace Cslib.MachineLearning.BestOfKGradient

variable {E Y : Type*} [Fintype Y]

/-- **Largest reward among draws.** For a reward $r : Y \to \mathbb{R}$ and draws
$y_1, \dots, y_k \in Y$, the largest reward $\max_i r(y_i)$; it is $0$ when $k = 0$.

Source: introduced here, as notation. -/
noncomputable def drawMax (r : Y → ℝ) {k : ℕ} (y : Fin k → Y) : ℝ := ⨆ m, r (y m)

/-- **Expected best of k rewards.** For weights $\pi$ on a finite set $Y$, a reward
$r : Y \to \mathbb{R}$ and $k \ge 0$,

$$M_k = \sum_{y \in Y^k} \Bigl(\prod_{i=1}^{k} \pi(y_i)\Bigr) \max_i r(y_i),$$

the expected largest reward of $k$ independent draws from $\pi$ when $\pi$ is a probability.

Source: introduced here, as notation. -/
noncomputable def bestOfK (π r : Y → ℝ) (k : ℕ) : ℝ :=
  ∑ y : Fin k → Y, (∏ m, π (y m)) * drawMax r y

/-- **Reward of the best of k.** For weights $\pi$ on a finite set $Y$, a reward
$r : Y \to \mathbb{R}$, $k \ge 1$ and a real $a$,

$$R_k(a) = k \sum_{y \in Y^{k-1}} \Bigl(\prod_{j=1}^{k-1} \pi(y_j)\Bigr)
  \max\bigl(a - \max_j r(y_j), 0\bigr),$$

which is $k$ times the expected excess of $a$ over the largest reward of $k - 1$ independent
draws from $\pi$ when $\pi$ is a probability. For $k = 0$ it is $0$.

Source: introduced here. -/
noncomputable def bestOfKReward (π r : Y → ℝ) (k : ℕ) (a : ℝ) : ℝ :=
  k * ∑ y : Fin (k - 1) → Y, (∏ j, π (y j)) * max (a - drawMax r y) 0

-- A sum over `Y^(N + 1)`, split into the draw `i` and the others.
private theorem sum_insertNth {M : Type*} [AddCommMonoid M] {N : ℕ} (m : Fin (N + 1))
    (F : (Fin (N + 1) → Y) → M) :
    ∑ y, F y = ∑ z, ∑ y' : Fin N → Y, F (Fin.insertNth (α := fun _ => Y) m z y') := by
  rw [← (Fin.insertNthEquiv (fun _ => Y) m).sum_comp, Fintype.sum_prod_type]
  rfl

omit [Fintype Y] in
-- The weight of the draws, with the draw `i` taken apart.
private theorem prod_insertNth (π : Y → ℝ) {N : ℕ} (m : Fin (N + 1)) (z : Y) (y' : Fin N → Y) :
    ∏ j, π (Fin.insertNth (α := fun _ => Y) m z y' j) = π z * ∏ j, π (y' j) := by
  rw [Fin.prod_univ_succAbove _ m]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]

omit [Fintype Y] in
-- The largest reward of the draws other than `i`.
private theorem otherMax_insertNth (r : Y → ℝ) {N : ℕ} (m : Fin (N + 1)) (z : Y)
    (y' : Fin N → Y) :
    ⨆ j : {j : Fin (N + 1) // j ≠ m}, r (Fin.insertNth (α := fun _ => Y) m z y' j) =
      drawMax r y' := by
  rw [← (finSuccAboveEquiv m).iSup_comp]
  simp [finSuccAboveEquiv_apply, drawMax]

omit [Fintype Y] in
-- The largest reward of all the draws, with the draw `i` taken apart.
private theorem drawMax_insertNth (r : Y → ℝ) {N : ℕ} (hN : 0 < N) (m : Fin (N + 1)) (z : Y)
    (y' : Fin N → Y) :
    drawMax r (Fin.insertNth (α := fun _ => Y) m z y') = max (r z) (drawMax r y') := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have hb := (Set.finite_range fun j => r (Fin.insertNth (α := fun _ => Y) m z y' j)).bddAbove
  have hb' := (Set.finite_range fun j => r (y' j)).bddAbove
  unfold drawMax
  apply le_antisymm
  · refine ciSup_le fun j => ?_
    rcases Fin.eq_self_or_eq_succAbove m j with rfl | ⟨j', rfl⟩
    · simp
    · rw [Fin.insertNth_apply_succAbove]
      exact (le_ciSup hb' j').trans (le_max_right (r z) (⨆ j, r (y' j)))
  · refine max_le ?_ (ciSup_le fun j' => ?_)
    · simpa using le_ciSup hb m
    · simpa using le_ciSup hb (m.succAbove j')

-- `max a b = max (a - b) 0 + b`.
private theorem max_eq_max_sub_add (a b : ℝ) : max a b = max (a - b) 0 + b := by
  rw [← max_add_add_right]; simp

section Gradient

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

-- The gradient of an expectation over `k` independent draws: the score of the draws is the sum
-- of the scores of the single draws.
private theorem hasGradientAt_draws (p : E → PMF Y) {k : ℕ} (f : (Fin k → Y) → ℝ) {θ : E}
    (hpos : ∀ y, 0 < p θ y) (hdiff : ∀ y, DifferentiableAt ℝ (fun θ' => (p θ' y).toReal) θ) :
    HasGradientAt (fun θ' => ∑ y : Fin k → Y, (∏ m, (p θ' (y m)).toReal) * f y)
      (∑ y, ((∏ m, (p θ (y m)).toReal) * f y) •
        ∑ m, ∇ (fun θ' => Real.log (p θ' (y m)).toReal) θ) θ := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hterm : ∀ y ∈ (univ : Finset (Fin k → Y)), HasFDerivAt
      (fun θ' => (∏ m, (p θ' (y m)).toReal) * f y) (f y • ∑ m, (∏ j ∈ univ.erase m,
        (p θ (y j)).toReal) • fderiv ℝ (fun θ' => (p θ' (y m)).toReal) θ) θ := fun y _ =>
    (HasFDerivAt.finsetProd fun m _ => (hdiff (y m)).hasFDerivAt).mul_const (f y)
  refine (HasFDerivAt.fun_sum hterm).congr_fderiv ?_
  rw [map_sum]
  refine sum_congr rfl fun y _ => ?_
  simp only [map_smulₛₗ, map_sum, starRingEnd_apply, star_trivial, gradient,
    LinearIsometryEquiv.apply_symm_apply, smul_sum, smul_smul]
  refine sum_congr rfl fun m _ => ?_
  have hp : (p θ (y m)).toReal ≠ 0 :=
    (ENNReal.toReal_pos (hpos _).ne' ((p θ).apply_ne_top _)).ne'
  rw [((hdiff (y m)).hasFDerivAt.log hp).fderiv, smul_smul, ← prod_erase_mul _ _ (mem_univ m)]
  congr 1
  field_simp

/-- **For $k \ge 2$, at a parameter where every probability is positive and differentiable, the
gradient of the expected best of k rewards weights each draw by its margin over the best of the
other draws, and is the policy gradient for the reward $R_k$.** Let $Y$ be a finite set, $E$ a real
Hilbert space, $\theta \mapsto \pi_\theta$ a family of probability mass functions on $Y$ indexed by
$E$, $r : Y \to \mathbb{R}$ and $k \ge 2$. At a point $\theta$ where $\pi_\theta(y) > 0$ and
$\theta' \mapsto \pi_{\theta'}(y)$ is differentiable for every $y \in Y$,

$$\nabla_\theta M_k(\theta) = \mathbb{E}\Bigl[\sum_{i=1}^{k}
  \max\bigl(r(y_i) - \max_{j \ne i} r(y_j), 0\bigr)\, \nabla_\theta \log \pi_\theta(y_i)\Bigr]
  = \sum_{y \in Y} \pi_\theta(y)\, R_k(r(y))\, \nabla_\theta \log \pi_\theta(y),$$

where $y_1, \dots, y_k$ are independent draws from $\pi_\theta$, $M_k(\theta)$ is the expected
best of $k$ rewards of $\pi_\theta$, $R_k$ is the reward of the best of $k$ for the weights
$\pi_\theta$, and $\log$ is the natural logarithm.

Source: derived here. Background: Y. Tang, K. Zheng, G. Synnaeve and R. Munos, *Optimizing
language models for inference time objectives using reinforcement learning*, preprint, 2025;
Y. Chow et al., *Inference-aware fine-tuning for best-of-N sampling in large language models*,
ICLR 2025. -/
theorem gradient_bestOfK (p : E → PMF Y) (r : Y → ℝ) {k : ℕ} (hk : 2 ≤ k) {θ : E}
    (hpos : ∀ y, 0 < p θ y) (hdiff : ∀ y, DifferentiableAt ℝ (fun θ' => (p θ' y).toReal) θ) :
    ∇ (fun θ' => bestOfK (fun z => (p θ' z).toReal) r k) θ =
        ∑ y : Fin k → Y, (∏ m, (p θ (y m)).toReal) •
          ∑ m, max (r (y m) - ⨆ j : {j : Fin k // j ≠ m}, r (y j)) 0 •
            ∇ (fun θ' => Real.log (p θ' (y m)).toReal) θ ∧
      ∇ (fun θ' => bestOfK (fun z => (p θ' z).toReal) r k) θ =
        ∑ z, ((p θ z).toReal * bestOfKReward (fun z => (p θ z).toReal) r k (r z)) •
          ∇ (fun θ' => Real.log (p θ' z).toReal) θ := by
  obtain ⟨N, rfl⟩ : ∃ N, k = N + 1 := ⟨k - 1, by omega⟩
  have hN : 0 < N := by omega
  set π : Y → ℝ := fun z => (p θ z).toReal with hπ
  set s : Y → E := fun z => ∇ (fun θ' => Real.log (p θ' z).toReal) θ with hs
  have hscore : ∑ z, π z • s z = 0 := PMF.sum_toReal_smul_gradient_log_eq_zero p hpos hdiff
  set A : Y → ℝ := fun z => ∑ y' : Fin N → Y, (∏ j, π (y' j)) * max (r z - drawMax r y') 0
  -- The part of the draw `i`, through the largest reward and through the weights.
  have h1 : ∀ m : Fin (N + 1), ∑ y : Fin (N + 1) → Y, ((∏ j, π (y j)) * drawMax r y) • s (y m) =
      ∑ z, (π z * A z) • s z := by
    intro m
    rw [sum_insertNth m]
    have : ∀ z, ∑ y' : Fin N → Y, ((∏ j, π (Fin.insertNth (α := fun _ => Y) m z y' j)) *
        drawMax r (Fin.insertNth (α := fun _ => Y) m z y')) •
          s (Fin.insertNth (α := fun _ => Y) m z y' m) =
        (π z * A z) • s z + (∑ y' : Fin N → Y, (∏ j, π (y' j)) * drawMax r y') • (π z • s z) := by
      intro z
      simp only [prod_insertNth, drawMax_insertNth r hN, Fin.insertNth_apply_same,
        max_eq_max_sub_add (r z), smul_smul, A, mul_sum, sum_smul]
      rw [← sum_smul, ← sum_smul, sum_mul, ← add_smul, ← sum_add_distrib]
      exact congrArg (· • s z) (sum_congr rfl fun y' _ => by ring)
    rw [sum_congr rfl fun z _ => this z, sum_add_distrib, ← smul_sum, hscore, smul_zero, add_zero]
  have h2 : ∀ m : Fin (N + 1), ∑ y : Fin (N + 1) → Y, (∏ j, π (y j)) •
      (max (r (y m) - ⨆ j : {j : Fin (N + 1) // j ≠ m}, r (y j)) 0 • s (y m)) =
      ∑ z, (π z * A z) • s z := by
    intro m
    rw [sum_insertNth m]
    refine sum_congr rfl fun z _ => ?_
    simp only [prod_insertNth, otherMax_insertNth, Fin.insertNth_apply_same, smul_smul, A,
      mul_sum, sum_smul]
    exact sum_congr rfl fun y' _ => by congr 1; ring
  have hg := (hasGradientAt_draws p (k := N + 1) (drawMax r) hpos hdiff).gradient
  change ∇ (fun θ' => ∑ y : Fin (N + 1) → Y, (∏ m, (p θ' (y m)).toReal) * drawMax r y) θ = _ at hg
  refine ⟨?_, ?_⟩
  · change ∇ (fun θ' => ∑ y : Fin (N + 1) → Y, (∏ m, (p θ' (y m)).toReal) * drawMax r y) θ = _
    rw [hg]
    simp_rw [smul_sum]
    rw [sum_comm]
    conv_rhs => rw [sum_comm]
    exact sum_congr rfl fun m _ => (h1 m).trans (h2 m).symm
  · change ∇ (fun θ' => ∑ y : Fin (N + 1) → Y, (∏ m, (p θ' (y m)).toReal) * drawMax r y) θ = _
    rw [hg]
    simp_rw [smul_sum]
    rw [sum_comm, sum_congr rfl fun m _ => h1 m, sum_const, card_univ, Fintype.card_fin, smul_sum]
    refine sum_congr rfl fun z _ => ?_
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    change _ = (π z * ((N + 1 : ℕ) * A z)) • s z
    congr 1
    ring

end Gradient

/-- **For nonnegative weights the reward of the best of k is nondecreasing and convex in the value,
and for $k \ge 2$ it is $0$ at every value at most all rewards.** For nonnegative weights $\pi$ on a
finite set $Y$, a reward $r : Y \to \mathbb{R}$ and $k \ge 0$, the function $a \mapsto R_k(a)$ is
nondecreasing and convex on $\mathbb{R}$; for $k \ge 2$, $R_k(a) = 0$ at every $a$ with $a \le r(y)$
for all $y \in Y$.

Source: derived here. -/
theorem bestOfKReward_shape (π r : Y → ℝ) (hπ : ∀ z, 0 ≤ π z) (k : ℕ) :
    Monotone (bestOfKReward π r k) ∧ ConvexOn ℝ Set.univ (bestOfKReward π r k) ∧
      (2 ≤ k → ∀ a, (∀ z, a ≤ r z) → bestOfKReward π r k a = 0) := by
  have hw : ∀ y : Fin (k - 1) → Y, 0 ≤ (k : ℝ) * ∏ j, π (y j) :=
    fun y => mul_nonneg (Nat.cast_nonneg k) (prod_nonneg fun j _ => hπ _)
  have e : ∀ a, bestOfKReward π r k a =
      ∑ y, ((k : ℝ) * ∏ j, π (y j)) * max (a - drawMax r y) 0 := fun a => by
    rw [bestOfKReward, mul_sum]
    exact sum_congr rfl fun y _ => by ring
  refine ⟨fun a b hab => ?_, ⟨convex_univ, fun a _ b _ u v hu hv huv => ?_⟩, fun hk a ha => ?_⟩
  · rw [e, e]
    exact sum_le_sum fun y _ =>
      mul_le_mul_of_nonneg_left (max_le_max (by linarith) le_rfl) (hw y)
  · simp only [e, smul_eq_mul]
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun y _ => ?_
    have ha := mul_le_mul_of_nonneg_left (le_max_left (a - drawMax r y) 0) hu
    have hb := mul_le_mul_of_nonneg_left (le_max_left (b - drawMax r y) 0) hv
    have hd : u * drawMax r y + v * drawMax r y = drawMax r y := by rw [← add_mul, huv, one_mul]
    have h1 : max (u * a + v * b - drawMax r y) 0 ≤
        u * max (a - drawMax r y) 0 + v * max (b - drawMax r y) 0 :=
      max_le (by linarith) (by positivity)
    calc _ ≤ ((k : ℝ) * ∏ j, π (y j)) *
          (u * max (a - drawMax r y) 0 + v * max (b - drawMax r y) 0) :=
          mul_le_mul_of_nonneg_left h1 (hw y)
      _ = _ := by ring
  · rw [e]
    refine sum_eq_zero fun y _ => ?_
    have hle : a ≤ drawMax r y :=
      (ha _).trans (le_ciSup (Set.finite_range fun j => r (y j)).bddAbove ⟨0, by omega⟩)
    rw [max_eq_right (by linarith), mul_zero]

/-- **For $k \ge 2$ and weights of sum $1$, the margins over the other draws have total mean
$k (M_k - M_{k-1})$.** For weights $\pi$ on a finite set $Y$ with $\sum_y \pi(y) = 1$, a reward
$r : Y \to \mathbb{R}$ and $k \ge 2$,

$$\sum_{y \in Y^k} \Bigl(\prod_{i=1}^{k} \pi(y_i)\Bigr) \sum_{i=1}^{k}
  \max\bigl(r(y_i) - \max_{j \ne i} r(y_j), 0\bigr) = k\, (M_k - M_{k-1}).$$

Source: derived here. -/
theorem bestOfK_weights_mass (π r : Y → ℝ) (hπ : ∑ z, π z = 1) {k : ℕ} (hk : 2 ≤ k) :
    ∑ y : Fin k → Y, (∏ m, π (y m)) *
        ∑ m, max (r (y m) - ⨆ j : {j : Fin k // j ≠ m}, r (y j)) 0 =
      k * (bestOfK π r k - bestOfK π r (k - 1)) := by
  obtain ⟨N, rfl⟩ : ∃ N, k = N + 1 := ⟨k - 1, by omega⟩
  have hN : 0 < N := by omega
  have hi : ∀ m : Fin (N + 1), ∑ y : Fin (N + 1) → Y, (∏ j, π (y j)) *
      max (r (y m) - ⨆ j : {j : Fin (N + 1) // j ≠ m}, r (y j)) 0 =
      bestOfK π r (N + 1) - bestOfK π r N := by
    intro m
    have hM' : bestOfK π r N = ∑ z, ∑ y' : Fin N → Y, π z * (∏ j, π (y' j)) * drawMax r y' := by
      simp_rw [mul_assoc, ← mul_sum, ← sum_mul, hπ, one_mul, bestOfK]
    rw [hM', bestOfK, sum_insertNth m, sum_insertNth m, ← sum_sub_distrib]
    refine sum_congr rfl fun z _ => ?_
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun y' _ => ?_
    rw [prod_insertNth, Fin.insertNth_apply_same, otherMax_insertNth,
      drawMax_insertNth r hN, max_eq_max_sub_add (r z)]
    ring
  simp_rw [mul_sum]
  rw [sum_comm, sum_congr rfl fun m _ => hi m, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.add_sub_cancel]

end Cslib.MachineLearning.BestOfKGradient
