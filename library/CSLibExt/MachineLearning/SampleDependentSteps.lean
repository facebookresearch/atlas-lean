/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.GeneralizationBounds.SGDStability

import CSLibExt.MachineLearning.LatentVariable.GaussianMixture
import MathlibExt.Analysis.InnerProductSpace.NormDerivative
import MathlibExt.Analysis.Series.AveragingRecursion
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Steps that depend on the drawn example in the stochastic gradient method

Where does the stochastic gradient method go when its step depends on the example that it draws, as
for an exact line search on the drawn example? The losses here are
$f_k(w) = \frac{h_k}2 \|w - c_k\|^2$ with different centres $c_k$. In the notation below, the mean
iterate tends to a weighted centre $c_\alpha$ of the examples when $0 < \bar a < 2$, and the
averaged iterates tend to $c_\alpha$ in mean square when $\bar q < 1$. For $h_k > 0$ and steps
$\theta/h_k$ with $\theta \ne 0$, $c_\alpha$ is the plain average of the centres, which need not be
the minimizer of the mean loss; its excess loss is the squared norm of the covariance of the
curvatures and the centres, divided by twice the mean curvature.

Throughout, $E$ is a real Hilbert space, $n \ge 1$, and the example $k$ has the curvature $h_k$,
the centre $c_k \in E$ and the step $\alpha_k$ (real numbers). From $w_0 \in E$, the method draws
the indices $k_0, k_1, \dots$ uniformly and independently and sets
$w_{t+1} = w_t - \alpha_{k_t} \nabla f_{k_t}(w_t)$, which is
$w_{t+1} = (1 - a_{k_t}) w_t + a_{k_t} c_{k_t}$ with $a_k = \alpha_k h_k$. This is the stochastic
gradient method with the loss $\alpha_k f_k$ on the example $k$ and the step $1$; means are over
the indices. Write $\bar a = \frac1n \sum_k a_k$, $c_\alpha = \sum_k a_k c_k / \sum_k a_k$ when
$\sum_k a_k \ne 0$, $\bar q = \frac1n \sum_k (1 - a_k)^2$,
$B = \frac1n \sum_k a_k^2 \|c_k - c_\alpha\|^2$, $D = \frac1n \sum_k a_k^2 (c_k - c_\alpha)$,
$m_N$ for the mean of $\|w_N - c_\alpha\|^2$, and $\bar w_N = \frac1N \sum_{t=1}^N w_t$.

* `mean_of_iterates`: if $\sum_k a_k \ne 0$, the mean of $w_N$ is
  $c_\alpha + (1 - \bar a)^N (w_0 - c_\alpha)$ for every $N$; if $0 < \bar a < 2$, the mean of
  $w_N$ tends to $c_\alpha$.
* `second_moment_of_iterates`: if $\sum_k a_k \ne 0$,
  $m_{N+1} = \bar q m_N - 2 (1 - \bar a)^N \langle w_0 - c_\alpha, D \rangle + B$ for every $N$;
  if $\bar q < 1$, $m_N \to B / (1 - \bar q)$.
* `averaged_iterates`: if $\bar q < 1$, the mean of $\bar w_N$ tends to $c_\alpha$, and $N$ times
  the mean of $\|\bar w_N - c_\alpha\|^2$ tends to $B (2 - \bar a) / ((1 - \bar q) \bar a)$.
* `steps_inverse_to_curvature`: if every $h_k > 0$, with $f = \frac1n \sum_k f_k$,
  $\bar h = \frac1n \sum_k h_k$, $c^* = \sum_k h_k c_k / \sum_k h_k$ and
  $\bar c = \frac1n \sum_k c_k$: $f(w) = f(c^*) + \frac{\bar h}2 \|w - c^*\|^2$ for every $w$;
  the steps $\alpha_k = s$ with $s \ne 0$ give $c_\alpha = c^*$; the steps
  $\alpha_k = \theta / h_k$ with $\theta \ne 0$ give $c_\alpha = \bar c$; and
  $f(\bar c) - f(c^*) = \|\frac1n \sum_k (h_k - \bar h)(c_k - \bar c)\|^2 / (2 \bar h)$.
* `exact_line_search`: if every $h_k > 0$, then for every $k$ and every $w \ne c_k$ the function
  $s \mapsto f_k(w - s \nabla f_k(w))$ is smallest at $s = 1/h_k$ and only there; with the steps
  $\alpha_k = 1/h_k$, $w_{N+1} = c_{k_N}$ for every $N$ and every sequence of indices.

**Reading.** On the real line with $n = 2$, $h = (1, 9)$ and $c = (0, 1)$, the minimizer of $f$ is
$c^* = 9/10$. The steps $1/(2h_k)$ and the exact line search $1/h_k$ both give
$c_\alpha = \bar c = 1/2$, with $f(1/2) - f(9/10) = 2/5$. With the steps $1/(2h_k)$,
$m_N \to 1/12$, and $N$ times the mean of $|\bar w_N - 1/2|^2$ tends to $1/4$. The constant step
$1/10$ gives $c_\alpha = 9/10$ and $m_N \to 81/5900$. When every $a_k > 0$, $c_\alpha$ is the
minimizer of $\frac1n \sum_k \alpha_k f_k$, by the first item of `steps_inverse_to_curvature`
with the curvatures $a_k$.

## References

* H. Robbins and S. Monro, *A stochastic approximation method*, Annals of Mathematical
  Statistics 22 (1951).
* B. T. Polyak and A. B. Juditsky, *Acceleration of stochastic approximation by averaging*, SIAM
  Journal on Control and Optimization 30 (1992).
* D. Needell, N. Srebro and R. Ward, *Stochastic gradient descent, weighted sampling, and the
  randomized Kaczmarz algorithm*, Advances in Neural Information Processing Systems 27 (2014).
* N. Loizou, S. Vaswani, I. Laradji and S. Lacoste-Julien, *Stochastic Polyak step-size for SGD:
  an adaptive learning rate for fast convergence*, International Conference on Artificial
  Intelligence and Statistics (2021).
-/

@[expose] public section

namespace Cslib.MachineLearning.SampleDependentSteps

open Finset Filter Topology MeasureTheory
open CSLibExt.MachineLearning.GeneralizationBounds (sgmIterate sgmOutput indexMeasure)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {n : ℕ}

/-! ### The run -/

-- The gradient of `α (h/2) ‖w - c‖²` is `α h (w - c)`.
private lemma gradient_step (α h : ℝ) (c w : E) :
    gradient (fun w => α * (h / 2 * ‖w - c‖ ^ 2)) w = (α * h) • (w - c) := by
  apply HasGradientAt.gradient
  rw [hasGradientAt_iff_hasFDerivAt]
  have h1 := ((MathlibExt.Analysis.InnerProductSpace.NormDerivative.hasStrictFDerivAt_dist_sq
    (K := ℝ) (E := E) (x := w) (a := c)).hasFDerivAt).const_mul (α * (h / 2))
  have e : (fun y : E => α * (h / 2 * ‖y - c‖ ^ 2)) = fun y => α * (h / 2) * dist y c ^ 2 := by
    funext y
    rw [dist_eq_norm]
    ring
  rw [e]
  refine h1.congr_fderiv ?_
  ext y
  simp [InnerProductSpace.toDual_apply_apply, inner_sub_left]
  ring

-- The run of the method with the step `α k` on the drawn example `k`.
private noncomputable abbrev run (h α : Fin n → ℝ) (c : Fin n → E) (w₀ : E) (ι : ℕ → Fin n) :
    ℕ → E :=
  sgmIterate (fun w k => α k * (h k / 2 * ‖w - c k‖ ^ 2)) (fun _ => 1) w₀ id ι

-- One step of the run.
private lemma run_succ (h α : Fin n → ℝ) (c : Fin n → E) (w₀ : E) (ι : ℕ → Fin n) (t : ℕ) :
    run h α c w₀ ι (t + 1) =
      (1 - α (ι t) * h (ι t)) • run h α c w₀ ι t + (α (ι t) * h (ι t)) • c (ι t) := by
  simp only [run, sgmIterate, id, gradient_step, one_smul]
  module

-- The iterates depend only on the indices used so far.
private lemma run_congr (h α : Fin n → ℝ) (c : Fin n → E) (w₀ : E) {ι ι' : ℕ → Fin n} :
    ∀ t : ℕ, (∀ s < t, ι s = ι' s) → run h α c w₀ ι t = run h α c w₀ ι' t
  | 0, _ => rfl
  | t + 1, hι => by
    rw [run_succ, run_succ, run_congr h α c w₀ t (fun s hs => hι s (by omega)), hι t (by omega)]

-- The extension of a finite index sequence used by the output.
private abbrev ext [NeZero n] {N : ℕ} (κ : Fin N → Fin n) : ℕ → Fin n :=
  fun s => if h : s < N then κ ⟨s, h⟩ else 0

-- The extension of `snoc κ k` agrees with that of `κ` below `N`, and is `k` at `N`.
private lemma ext_snoc_lt [NeZero n] {N : ℕ} (κ : Fin N → Fin n) (k : Fin n) {s : ℕ}
    (hs : s < N) : ext (Fin.snoc (α := fun _ => Fin n) κ k) s = ext κ s := by
  simp only [ext, show s < N + 1 by omega, hs, ↓reduceDIte]
  exact Fin.snoc_castSucc (α := fun _ => Fin n) (p := κ) (x := k) (i := ⟨s, hs⟩)

private lemma ext_snoc_last [NeZero n] {N : ℕ} (κ : Fin N → Fin n) (k : Fin n) :
    ext (Fin.snoc (α := fun _ => Fin n) κ k) N = k := by
  simp only [ext, Nat.lt_succ_self, ↓reduceDIte]
  exact Fin.snoc_last (α := fun _ => Fin n) (p := κ) (x := k)

-- One more index adds one step to the output.
private lemma output_snoc [NeZero n] (h α : Fin n → ℝ) (c : Fin n → E) (w₀ : E) (N : ℕ)
    (κ : Fin N → Fin n) (k : Fin n) :
    run h α c w₀ (ext (Fin.snoc (α := fun _ => Fin n) κ k)) (N + 1) =
      (1 - α k * h k) • run h α c w₀ (ext κ) N + (α k * h k) • c k := by
  rw [run_succ, ext_snoc_last, run_congr h α c w₀ N (fun s hs => ext_snoc_lt κ k hs)]

-- Iterates of earlier times are those of the shorter sequence.
private lemma run_snoc_le [NeZero n] (h α : Fin n → ℝ) (c : Fin n → E) (w₀ : E) {N : ℕ}
    (κ : Fin N → Fin n) (k : Fin n) {t : ℕ} (ht : t ≤ N) :
    run h α c w₀ (ext (Fin.snoc (α := fun _ => Fin n) κ k)) t = run h α c w₀ (ext κ) t :=
  run_congr h α c w₀ t (fun s hs => ext_snoc_lt κ k (by omega))

/-! ### Means over the indices -/

-- The mean of a function of one uniform index.
private lemma integral_uniformOn {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [CompleteSpace G] (g : Fin n → G) :
    ∫ k, g k ∂(ProbabilityTheory.uniformOn (Set.univ : Set (Fin n))) =
      (n : ℝ)⁻¹ • ∑ k, g k := by
  rw [integral_fintype Integrable.of_finite, Finset.smul_sum]
  refine sum_congr rfl fun k _ => ?_
  simp [measureReal_def, ProbabilityTheory.uniformOn_univ]

-- The mean over `N + 1` indices, by the last index first.
private lemma integral_snoc {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [CompleteSpace G] [NeZero n] (N : ℕ) (F : (Fin (N + 1) → Fin n) → G) :
    ∫ κ, F κ ∂(indexMeasure n (N + 1)) =
      ∫ κ, (n : ℝ)⁻¹ • ∑ k, F (Fin.snoc (α := fun _ => Fin n) κ k) ∂(indexMeasure n N) := by
  have hmp := measurePreserving_piFinSuccAbove
    (fun _ : Fin (N + 1) => ProbabilityTheory.uniformOn (Set.univ : Set (Fin n))) (Fin.last N)
  have h1 := hmp.integral_comp' (fun p => F
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) => Fin n) (Fin.last N)).symm p))
  simp only [MeasurableEquiv.symm_apply_apply] at h1
  rw [indexMeasure, h1, integral_prod_symm _ Integrable.of_finite]
  refine integral_congr_ae (ae_of_all _ fun κ => ?_)
  dsimp only
  rw [← integral_uniformOn]
  refine integral_congr_ae (ae_of_all _ fun k => ?_)
  exact congrArg F (Fin.insertNth_last' k κ)

-- The mean over no index.
private lemma integral_zero_steps {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [CompleteSpace G] [NeZero n] (F : (Fin 0 → Fin n) → G) :
    ∫ κ, F κ ∂(indexMeasure n 0) = F Fin.elim0 := by
  have : ∀ κ, F κ = F Fin.elim0 := fun κ => congrArg F (Subsingleton.elim _ _)
  simp only [this, integral_const, probReal_univ, one_smul]

/-! ### One step averaged over the drawn example -/

section Average

omit [CompleteSpace E]

variable (a : Fin n → ℝ) (c : Fin n → E) (cα : E)

-- The deviation after a step on example `k`.
private lemma step_dev (k : Fin n) (x : E) :
    (1 - a k) • x + a k • c k - cα = (1 - a k) • (x - cα) + a k • (c k - cα) := by
  module

-- The count of the examples.
private lemma sum_one_sub [NeZero n] :
    (n : ℝ)⁻¹ * ∑ k, (1 - a k) = 1 - (∑ k, a k) / n := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  field_simp

-- The mean step.
private lemma avg_mean [NeZero n] (hcα : ∑ k, a k • (c k - cα) = 0) (x : E) :
    (n : ℝ)⁻¹ • ∑ k, ((1 - a k) • x + a k • c k) - cα =
      (1 - (∑ k, a k) / n) • (x - cα) := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  have e : ∑ k, ((1 - a k) • x + a k • c k) =
      (n : ℝ) • cα + (∑ k, (1 - a k)) • (x - cα) := by
    have e1 : ∀ k, (1 - a k) • x + a k • c k =
        cα + ((1 - a k) • (x - cα) + a k • (c k - cα)) := fun k => by module
    simp only [e1, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, ← sum_smul, hcα,
      add_zero, Nat.cast_smul_eq_nsmul]
  rw [e, smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hn, one_smul, add_sub_cancel_left,
    sum_one_sub]

-- The mean squared deviation after one step.
private lemma avg_sq (hcα : ∑ k, a k • (c k - cα) = 0) (x : E) :
    (n : ℝ)⁻¹ * ∑ k, ‖(1 - a k) • x + a k • c k - cα‖ ^ 2 =
      (∑ k, (1 - a k) ^ 2) / n * ‖x - cα‖ ^ 2 -
        2 * inner ℝ (x - cα) ((n : ℝ)⁻¹ • ∑ k, a k ^ 2 • (c k - cα)) +
        (∑ k, a k ^ 2 * ‖c k - cα‖ ^ 2) / n := by
  have e : ∀ k, ‖(1 - a k) • x + a k • c k - cα‖ ^ 2 =
      (1 - a k) ^ 2 * ‖x - cα‖ ^ 2 + 2 * inner ℝ (x - cα) (a k • (c k - cα)) -
        2 * inner ℝ (x - cα) (a k ^ 2 • (c k - cα)) + a k ^ 2 * ‖c k - cα‖ ^ 2 := by
    intro k
    rw [step_dev, norm_add_sq_real, norm_smul, norm_smul]
    simp only [real_inner_smul_left, real_inner_smul_right, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have s1 : ∑ k, inner ℝ (x - cα) (a k • (c k - cα)) = 0 := by
    rw [← inner_sum, hcα, inner_zero_right]
  rw [sum_congr rfl fun k _ => e k, sum_add_distrib, sum_sub_distrib, sum_add_distrib, ← sum_mul,
    ← mul_sum, ← mul_sum, s1, ← inner_sum, real_inner_smul_right]
  ring

-- The mean inner product with a fixed vector after one step.
private lemma avg_inner [NeZero n] (hcα : ∑ k, a k • (c k - cα) = 0) (x y : E) :
    (n : ℝ)⁻¹ * ∑ k, inner ℝ y ((1 - a k) • x + a k • c k - cα) =
      (1 - (∑ k, a k) / n) * inner ℝ y (x - cα) := by
  have s : ∑ k, a k * inner ℝ y (c k - cα) = 0 := by
    have h0 := congrArg (inner ℝ y) hcα
    rw [inner_sum, inner_zero_right] at h0
    simpa only [real_inner_smul_right] using h0
  simp only [step_dev, inner_add_right, real_inner_smul_right, sum_add_distrib]
  rw [← sum_mul, s, add_zero, ← mul_assoc, sum_one_sub]

end Average

/-! ### Recursions of the moments -/

section Moments

variable [NeZero n] (h α : Fin n → ℝ) (c : Fin n → E) (w₀ cα : E)

-- The sum of the deviations of the first `N` iterates after the start.
private noncomputable abbrev psum (N : ℕ) (κ : Fin N → Fin n) : E :=
  ∑ t ∈ range N, (run h α c w₀ (ext κ) (t + 1) - cα)

private lemma psum_snoc (N : ℕ) (κ : Fin N → Fin n) (k : Fin n) :
    psum h α c w₀ cα (N + 1) (Fin.snoc (α := fun _ => Fin n) κ k) =
      psum h α c w₀ cα N κ +
        (run h α c w₀ (ext (Fin.snoc (α := fun _ => Fin n) κ k)) (N + 1) - cα) := by
  simp only [psum]
  rw [sum_range_succ]
  congr 1
  exact sum_congr rfl fun t ht => by
    rw [run_snoc_le h α c w₀ κ k (by simp at ht; omega)]

-- The mean of an inner product with a fixed vector.
private lemma integral_inner_const {N : ℕ} (f : (Fin N → Fin n) → E) (D : E) :
    ∫ κ, inner ℝ (f κ) D ∂(indexMeasure n N) = inner ℝ (∫ κ, f κ ∂(indexMeasure n N)) D := by
  have h1 := (innerSL ℝ D).integral_comp_comm (μ := indexMeasure n N) (φ := f)
    Integrable.of_finite
  simp only [innerSL_apply_apply] at h1
  rw [real_inner_comm, ← h1]
  exact integral_congr_ae (ae_of_all _ fun κ => real_inner_comm _ _)

-- The mean sum of deviations.
private lemma psum_mean_succ (N : ℕ) :
    ∫ κ, psum h α c w₀ cα (N + 1) κ ∂(indexMeasure n (N + 1)) =
      ∫ κ, psum h α c w₀ cα N κ ∂(indexMeasure n N) +
        (∫ κ, run h α c w₀ (ext κ) (N + 1) ∂(indexMeasure n (N + 1)) - cα) := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  have hpt : ∀ κ : Fin N → Fin n,
      (n : ℝ)⁻¹ • ∑ k, psum h α c w₀ cα (N + 1) (Fin.snoc (α := fun _ => Fin n) κ k) =
        psum h α c w₀ cα N κ + (n : ℝ)⁻¹ •
          ∑ k, (run h α c w₀ (ext (Fin.snoc (α := fun _ => Fin n) κ k)) (N + 1) - cα) := by
    intro κ
    simp only [psum_snoc, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_add,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hn, one_smul]
  calc ∫ κ, psum h α c w₀ cα (N + 1) κ ∂(indexMeasure n (N + 1))
      = ∫ κ, (n : ℝ)⁻¹ • ∑ k, psum h α c w₀ cα (N + 1) (Fin.snoc (α := fun _ => Fin n) κ k)
          ∂(indexMeasure n N) := integral_snoc N _
    _ = ∫ κ, psum h α c w₀ cα N κ ∂(indexMeasure n N) + ∫ κ, (n : ℝ)⁻¹ •
          ∑ k, (run h α c w₀ (ext (Fin.snoc (α := fun _ => Fin n) κ k)) (N + 1) - cα)
          ∂(indexMeasure n N) := by
        rw [integral_congr_ae (ae_of_all _ hpt), integral_add Integrable.of_finite
          Integrable.of_finite]
    _ = _ := by
        rw [← integral_snoc N (fun κ => run h α c w₀ (ext κ) (N + 1) - cα),
          integral_sub Integrable.of_finite (integrable_const _)]
        simp only [integral_const, probReal_univ, one_smul]

variable (hcα : ∑ k, (α k * h k) • (c k - cα) = 0)
include hcα

-- The mean iterate.
private lemma mean_succ (N : ℕ) :
    ∫ κ, run h α c w₀ (ext κ) (N + 1) ∂(indexMeasure n (N + 1)) - cα =
      (1 - (∑ k, α k * h k) / n) • (∫ κ, run h α c w₀ (ext κ) N ∂(indexMeasure n N) - cα) := by
  rw [integral_snoc]
  simp only [output_snoc]
  have e : ∀ κ : Fin N → Fin n, (n : ℝ)⁻¹ • ∑ k, ((1 - α k * h k) • run h α c w₀ (ext κ) N +
      (α k * h k) • c k) = (1 - (∑ k, α k * h k) / n) • (run h α c w₀ (ext κ) N - cα) + cα :=
    fun κ => by
      rw [← avg_mean (fun k => α k * h k) c cα hcα]
      abel
  simp only [e]
  rw [integral_add Integrable.of_finite (integrable_const _), integral_smul,
    integral_sub Integrable.of_finite (integrable_const _)]
  simp only [integral_const, probReal_univ, one_smul, add_sub_cancel_right]

-- The mean squared deviation.
private lemma sq_succ (N : ℕ) :
    ∫ κ, ‖run h α c w₀ (ext κ) (N + 1) - cα‖ ^ 2 ∂(indexMeasure n (N + 1)) =
      (∑ k, (1 - α k * h k) ^ 2) / n *
          ∫ κ, ‖run h α c w₀ (ext κ) N - cα‖ ^ 2 ∂(indexMeasure n N) -
        2 * inner ℝ (∫ κ, run h α c w₀ (ext κ) N ∂(indexMeasure n N) - cα)
          ((n : ℝ)⁻¹ • ∑ k, (α k * h k) ^ 2 • (c k - cα)) +
        (∑ k, (α k * h k) ^ 2 * ‖c k - cα‖ ^ 2) / n := by
  rw [integral_snoc]
  simp only [output_snoc, smul_eq_mul, avg_sq (fun k => α k * h k) c cα hcα]
  rw [integral_add (Integrable.of_finite) (integrable_const _),
    integral_sub Integrable.of_finite Integrable.of_finite, integral_const_mul,
    integral_const_mul, integral_const, probReal_univ, one_smul, integral_inner_const,
    integral_sub Integrable.of_finite (integrable_const _), integral_const, probReal_univ,
    one_smul]

-- The average over the last index of an inner product with the sum of deviations.
private lemma avg_cross (N : ℕ) (κ : Fin N → Fin n) :
    (n : ℝ)⁻¹ * ∑ k, inner ℝ (psum h α c w₀ cα N κ)
        (run h α c w₀ (ext (Fin.snoc (α := fun _ => Fin n) κ k)) (N + 1) - cα) =
      (1 - (∑ k, α k * h k) / n) *
        inner ℝ (psum h α c w₀ cα N κ) (run h α c w₀ (ext κ) N - cα) := by
  simp only [output_snoc]
  exact avg_inner (fun k => α k * h k) c cα hcα _ _

-- The mean inner product of the sum of deviations with the last deviation.
private lemma cross_succ (N : ℕ) :
    ∫ κ, inner ℝ (psum h α c w₀ cα (N + 1) κ) (run h α c w₀ (ext κ) (N + 1) - cα)
        ∂(indexMeasure n (N + 1)) =
      (1 - (∑ k, α k * h k) / n) *
          ∫ κ, inner ℝ (psum h α c w₀ cα N κ) (run h α c w₀ (ext κ) N - cα)
            ∂(indexMeasure n N) +
        ∫ κ, ‖run h α c w₀ (ext κ) (N + 1) - cα‖ ^ 2 ∂(indexMeasure n (N + 1)) := by
  have hpt : ∀ κ : Fin N → Fin n,
      (n : ℝ)⁻¹ • ∑ k, inner ℝ (psum h α c w₀ cα (N + 1) (Fin.snoc (α := fun _ => Fin n) κ k))
          (run h α c w₀ (ext (Fin.snoc (α := fun _ => Fin n) κ k)) (N + 1) - cα) =
        (1 - (∑ k, α k * h k) / n) *
            inner ℝ (psum h α c w₀ cα N κ) (run h α c w₀ (ext κ) N - cα) +
          (n : ℝ)⁻¹ • ∑ k,
            ‖run h α c w₀ (ext (Fin.snoc (α := fun _ => Fin n) κ k)) (N + 1) - cα‖ ^ 2 := by
    intro κ
    rw [← avg_cross h α c w₀ cα hcα N κ]
    simp only [psum_snoc, inner_add_left, real_inner_self_eq_norm_sq, sum_add_distrib,
      smul_eq_mul, mul_add]
  calc _ = ∫ κ, (n : ℝ)⁻¹ • ∑ k, inner ℝ
          (psum h α c w₀ cα (N + 1) (Fin.snoc (α := fun _ => Fin n) κ k))
          (run h α c w₀ (ext (Fin.snoc (α := fun _ => Fin n) κ k)) (N + 1) - cα)
          ∂(indexMeasure n N) := integral_snoc N _
    _ = _ := by
        rw [integral_congr_ae (ae_of_all _ hpt), integral_add Integrable.of_finite
          Integrable.of_finite, integral_const_mul,
          ← integral_snoc N (fun κ => ‖run h α c w₀ (ext κ) (N + 1) - cα‖ ^ 2)]

-- The mean squared sum of deviations.
private lemma ssq_succ (N : ℕ) :
    ∫ κ, ‖psum h α c w₀ cα (N + 1) κ‖ ^ 2 ∂(indexMeasure n (N + 1)) =
      ∫ κ, ‖psum h α c w₀ cα N κ‖ ^ 2 ∂(indexMeasure n N) +
        2 * (1 - (∑ k, α k * h k) / n) *
          ∫ κ, inner ℝ (psum h α c w₀ cα N κ) (run h α c w₀ (ext κ) N - cα)
            ∂(indexMeasure n N) +
        ∫ κ, ‖run h α c w₀ (ext κ) (N + 1) - cα‖ ^ 2 ∂(indexMeasure n (N + 1)) := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  have hpt : ∀ κ : Fin N → Fin n,
      (n : ℝ)⁻¹ • ∑ k, ‖psum h α c w₀ cα (N + 1) (Fin.snoc (α := fun _ => Fin n) κ k)‖ ^ 2 =
        ‖psum h α c w₀ cα N κ‖ ^ 2 + 2 * (1 - (∑ k, α k * h k) / n) *
            inner ℝ (psum h α c w₀ cα N κ) (run h α c w₀ (ext κ) N - cα) +
          (n : ℝ)⁻¹ • ∑ k,
            ‖run h α c w₀ (ext (Fin.snoc (α := fun _ => Fin n) κ k)) (N + 1) - cα‖ ^ 2 := by
    intro κ
    rw [mul_assoc, ← avg_cross h α c w₀ cα hcα N κ]
    simp only [psum_snoc, norm_add_sq_real, sum_add_distrib, smul_eq_mul, mul_add, sum_const,
      card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum]
    field_simp
  calc _ = ∫ κ, (n : ℝ)⁻¹ •
          ∑ k, ‖psum h α c w₀ cα (N + 1) (Fin.snoc (α := fun _ => Fin n) κ k)‖ ^ 2
          ∂(indexMeasure n N) := integral_snoc N _
    _ = _ := by
        rw [integral_congr_ae (ae_of_all _ hpt), integral_add Integrable.of_finite
          Integrable.of_finite, integral_add Integrable.of_finite Integrable.of_finite,
          integral_const_mul,
          ← integral_snoc N (fun κ => ‖run h α c w₀ (ext κ) (N + 1) - cα‖ ^ 2)]

end Moments

/-! ### Limits -/

-- The bound of the contraction below.
private def boundSeq (r b : ℝ) (z : ℕ → ℝ) : ℕ → ℝ
  | 0 => b
  | t + 1 => r * boundSeq r b z t + |z t|

-- A sequence with `|y_{t+1}| ≤ r |y_t| + |z_t|`, `0 ≤ r < 1` and `z_t → 0` tends to `0`.
private lemma tendsto_zero_of_contract {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) {y z : ℕ → ℝ}
    (hz : Tendsto z atTop (𝓝 0)) (hy : ∀ t, |y (t + 1)| ≤ r * |y t| + |z t|) :
    Tendsto y atTop (𝓝 0) := by
  have hle : ∀ t, |y t| ≤ boundSeq r |y 0| z t := by
    intro t
    induction t with
    | zero => exact le_rfl
    | succ t ih =>
      calc |y (t + 1)| ≤ r * |y t| + |z t| := hy t
        _ ≤ r * boundSeq r |y 0| z t + |z t| := by gcongr
        _ = boundSeq r |y 0| z (t + 1) := rfl
  have hr : 0 < 1 - r := by linarith
  have hlim : Tendsto (boundSeq r |y 0| z) atTop (𝓝 0) := by
    refine MetaMathlibExt.tendsto_zero_of_averaging (a := fun _ => 1 - r)
      (z := fun t => |z t| / (1 - r)) (fun _ => ⟨hr.le, by linarith⟩) ?_ ?_ fun t => ?_
    · simp only [sum_const, card_range, nsmul_eq_mul]
      exact tendsto_natCast_atTop_atTop.atTop_mul_const hr
    · have h1 := hz.abs.div_const (1 - r)
      simpa using h1
    · change r * boundSeq r |y 0| z t + |z t| = _
      field_simp
      ring
  exact squeeze_zero_norm (fun t => (Real.norm_eq_abs _).trans_le (hle t)) hlim

-- Weights with a nonzero sum make the deviations of the centres balance.
omit [CompleteSpace E] in
private lemma sum_smul_dev {a : Fin n → ℝ} (c : Fin n → E) (hsum : ∑ k, a k ≠ 0) :
    ∑ k, a k • (c k - (∑ k, a k)⁻¹ • ∑ k, a k • c k) = 0 := by
  simp only [smul_sub, sum_sub_distrib, ← sum_smul, smul_smul]
  rw [← sum_mul, mul_inv_cancel₀ hsum, one_smul, sub_self]

-- Jensen's inequality for the factors of the steps.
private lemma sq_one_sub_le [NeZero n] (a : Fin n → ℝ) :
    (1 - (∑ k, a k) / n) ^ 2 ≤ (∑ k, (1 - a k) ^ 2) / n := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne n))
  have h1 := sq_sum_le_card_mul_sum_sq (s := univ) (f := fun k => 1 - a k)
  simp only [card_univ, Fintype.card_fin] at h1
  rw [← sum_one_sub a, mul_pow, inv_pow, le_div_iff₀ hn]
  calc ((n : ℝ) ^ 2)⁻¹ * (∑ k, (1 - a k)) ^ 2 * (n : ℝ)
      = (∑ k, (1 - a k)) ^ 2 / (n : ℝ) := by field_simp
    _ ≤ ((n : ℝ) * ∑ k, (1 - a k) ^ 2) / (n : ℝ) := by gcongr
    _ = ∑ k, (1 - a k) ^ 2 := by field_simp

/-! ### The theorems -/

/-- **With the step $\alpha_k$ on the drawn example $k$, the mean iterate of the stochastic
gradient method on $\frac{h_k}2 \|w - c_k\|^2$ tends to $c_\alpha = \sum_k a_k c_k / \sum_k a_k$,
with $a_k = \alpha_k h_k$, when $0 < \frac1n \sum_k a_k < 2$.** Let $E$ be a real Hilbert space and
$n \ge 1$, and let the example $k$ have the curvature $h_k$, the centre $c_k \in E$ and the step
$\alpha_k$ (real numbers). From $w_0 \in E$, the method draws the indices $k_0, k_1, \dots$
uniformly and independently and sets $w_{t+1} = w_t - \alpha_{k_t} \nabla f_{k_t}(w_t)$ with
$f_k(w) = \frac{h_k}2 \|w - c_k\|^2$: the stochastic gradient method with the loss $\alpha_k f_k$ on
the example $k$ and the step $1$. Means are over the indices. Let $a_k = \alpha_k h_k$,
$\bar a = \frac1n \sum_k a_k$ and, when $\sum_k a_k \ne 0$,
$c_\alpha = \sum_k a_k c_k / \sum_k a_k$. Then:

1. if $\sum_k a_k \ne 0$, the mean of $w_N$ is $c_\alpha + (1 - \bar a)^N (w_0 - c_\alpha)$ for
   every $N$;
2. if $0 < \bar a < 2$, the mean of $w_N$ tends to $c_\alpha$ as $N \to \infty$.

Source: the stochastic gradient method of H. Robbins and S. Monro, *A stochastic approximation
method*, Annals of Mathematical Statistics 22 (1951). That positive sample-dependent steps reweight
the objective is, in substance, in D. Needell, N. Srebro and R. Ward, *Stochastic gradient descent,
weighted sampling, and the randomized Kaczmarz algorithm*, Advances in Neural Information Processing
Systems 27 (2014). The exact mean is derived here. -/
theorem mean_of_iterates [NeZero n] (h α : Fin n → ℝ) (c : Fin n → E) (w₀ : E) :
    let a : Fin n → ℝ := fun k => α k * h k
    let abar : ℝ := (∑ k, a k) / n
    let cα := (∑ k, a k)⁻¹ • ∑ k, a k • c k
    (∑ k, a k ≠ 0 → ∀ N, ∫ κ, sgmOutput (fun w k => α k * (h k / 2 * ‖w - c k‖ ^ 2))
        (fun _ => 1) w₀ id N κ ∂(indexMeasure n N) = cα + (1 - abar) ^ N • (w₀ - cα)) ∧
      (0 < abar → abar < 2 → Tendsto (fun N => ∫ κ, sgmOutput
        (fun w k => α k * (h k / 2 * ‖w - c k‖ ^ 2)) (fun _ => 1) w₀ id N κ
        ∂(indexMeasure n N)) atTop (𝓝 cα)) := by
  intro a abar cα
  have hexact : ∑ k, a k ≠ 0 → ∀ N, ∫ κ, run h α c w₀ (ext κ) N ∂(indexMeasure n N) =
      cα + (1 - abar) ^ N • (w₀ - cα) := by
    intro hsum N
    have hcα := sum_smul_dev c hsum
    induction N with
    | zero =>
      rw [integral_zero_steps, pow_zero, one_smul, add_sub_cancel]
      rfl
    | succ N ih =>
      have h1 := mean_succ h α c w₀ cα hcα N
      rw [ih, add_sub_cancel_left, smul_smul, ← pow_succ'] at h1
      rw [← h1]
      abel
  refine ⟨hexact, fun h0 h2 => ?_⟩
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne n))
  have hsum : ∑ k, a k ≠ 0 := by
    intro hz
    simp only [abar, hz, zero_div, lt_irrefl] at h0
  have habs : |1 - abar| < 1 := by rw [abs_lt]; constructor <;> linarith
  have hp := (tendsto_pow_atTop_nhds_zero_of_abs_lt_one habs).smul_const (w₀ - cα)
  rw [zero_smul] at hp
  have hq := hp.const_add cα
  rw [add_zero] at hq
  exact hq.congr fun N => (hexact hsum N).symm

/-- **With the step $\alpha_k$ on the drawn example $k$, the mean squared distance of the
iterates of the stochastic gradient method on $\frac{h_k}2 \|w - c_k\|^2$ to the weighted centre
$c_\alpha$ tends to $B / (1 - \bar q)$ when $\bar q < 1$.** Let $E$ be a real Hilbert space and
$n \ge 1$, and let the example $k$ have the curvature $h_k$, the centre $c_k \in E$ and the step
$\alpha_k$ (real numbers). From $w_0 \in E$, the method draws the indices $k_0, k_1, \dots$
uniformly and independently and sets $w_{t+1} = w_t - \alpha_{k_t} \nabla f_{k_t}(w_t)$ with
$f_k(w) = \frac{h_k}2 \|w - c_k\|^2$: the stochastic gradient method with the loss $\alpha_k f_k$ on
the example $k$ and the step $1$. Means are over the indices. Let $a_k = \alpha_k h_k$,
$\bar a = \frac1n \sum_k a_k$, $c_\alpha = \sum_k a_k c_k / \sum_k a_k$ when $\sum_k a_k \ne 0$,
$\bar q = \frac1n \sum_k (1 - a_k)^2$, $B = \frac1n \sum_k a_k^2 \|c_k - c_\alpha\|^2$,
$D = \frac1n \sum_k a_k^2 (c_k - c_\alpha)$, and let $m_N$ be the mean of $\|w_N - c_\alpha\|^2$.
Then:

1. if $\sum_k a_k \ne 0$,
   $m_{N+1} = \bar q m_N - 2 (1 - \bar a)^N \langle w_0 - c_\alpha, D \rangle + B$ for every $N$;
2. if $\bar q < 1$ (which gives $0 < \bar a < 2$), $m_N \to B / (1 - \bar q)$ as $N \to \infty$.

Source: derived here, for the stochastic gradient method of H. Robbins and S. Monro, *A
stochastic approximation method*, Annals of Mathematical Statistics 22 (1951), with a step that
depends on the drawn example. -/
theorem second_moment_of_iterates [NeZero n] (h α : Fin n → ℝ) (c : Fin n → E) (w₀ : E) :
    let a : Fin n → ℝ := fun k => α k * h k
    let abar : ℝ := (∑ k, a k) / n
    let cα := (∑ k, a k)⁻¹ • ∑ k, a k • c k
    let qbar : ℝ := (∑ k, (1 - a k) ^ 2) / n
    let B : ℝ := (∑ k, a k ^ 2 * ‖c k - cα‖ ^ 2) / n
    let D := (n : ℝ)⁻¹ • ∑ k, a k ^ 2 • (c k - cα)
    let m := fun N => ∫ κ, ‖sgmOutput (fun w k => α k * (h k / 2 * ‖w - c k‖ ^ 2))
      (fun _ => 1) w₀ id N κ - cα‖ ^ 2 ∂(indexMeasure n N)
    (∑ k, a k ≠ 0 → ∀ N, m (N + 1) =
        qbar * m N - 2 * (1 - abar) ^ N * inner ℝ (w₀ - cα) D + B) ∧
      (qbar < 1 → Tendsto m atTop (𝓝 (B / (1 - qbar)))) := by
  intro a abar cα qbar B D m
  have hrec : ∑ k, a k ≠ 0 → ∀ N, m (N + 1) =
      qbar * m N - 2 * (1 - abar) ^ N * inner ℝ (w₀ - cα) D + B := by
    intro hsum N
    have hcα := sum_smul_dev c hsum
    have h1 := sq_succ h α c w₀ cα hcα N
    have h2 := (mean_of_iterates h α c w₀).1 hsum N
    change ∫ κ, run h α c w₀ (ext κ) N ∂(indexMeasure n N) = _ at h2
    rw [h2, add_sub_cancel_left, real_inner_smul_left] at h1
    change ∫ κ, ‖run h α c w₀ (ext κ) (N + 1) - cα‖ ^ 2 ∂(indexMeasure n (N + 1)) =
      qbar * ∫ κ, ‖run h α c w₀ (ext κ) N - cα‖ ^ 2 ∂(indexMeasure n N) -
        2 * (1 - abar) ^ N * inner ℝ (w₀ - cα) D + B
    rw [h1]
    ring
  refine ⟨hrec, fun hq => ?_⟩
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne n))
  have hq0 : 0 ≤ qbar := div_nonneg (sum_nonneg fun k _ => sq_nonneg _) hn.le
  have hJ := sq_one_sub_le a
  have habs : |1 - abar| < 1 := by
    rw [← sq_lt_one_iff_abs_lt_one]
    exact hJ.trans_lt hq
  have hsum : ∑ k, a k ≠ 0 := by
    intro hz
    have : abar = 0 := by simp only [abar, hz, zero_div]
    rw [this, sub_zero, abs_one] at habs
    exact lt_irrefl _ habs
  have hq1 : 0 < 1 - qbar := by linarith
  set M := B / (1 - qbar) with hM
  have hz : Tendsto (fun t : ℕ => -2 * (1 - abar) ^ t * inner ℝ (w₀ - cα) D) atTop (𝓝 0) := by
    have := ((tendsto_pow_atTop_nhds_zero_of_abs_lt_one habs).const_mul (-2)).mul_const
      (inner ℝ (w₀ - cα) D)
    simpa using this
  have hy := tendsto_zero_of_contract hq0 hq hz (y := fun t => m t - M) fun t => by
    rw [hrec hsum t]
    have e : qbar * m t - 2 * (1 - abar) ^ t * inner ℝ (w₀ - cα) D + B - M =
        qbar * (m t - M) + -2 * (1 - abar) ^ t * inner ℝ (w₀ - cα) D := by
      rw [hM]
      field_simp
      ring
    rw [e]
    calc |qbar * (m t - M) + -2 * (1 - abar) ^ t * inner ℝ (w₀ - cα) D|
        ≤ |qbar * (m t - M)| + |-2 * (1 - abar) ^ t * inner ℝ (w₀ - cα) D| := abs_add_le _ _
      _ = qbar * |m t - M| + |-2 * (1 - abar) ^ t * inner ℝ (w₀ - cα) D| := by
          rw [abs_mul, abs_of_nonneg hq0]
  have := hy.add_const M
  simpa using this

/-- **With the step $\alpha_k$ on the drawn example $k$, the averaged iterates of the
stochastic gradient method on $\frac{h_k}2 \|w - c_k\|^2$ tend to the weighted centre $c_\alpha$ in
mean, and $N$ times their mean squared distance to $c_\alpha$ tends to
$B (2 - \bar a) / ((1 - \bar q) \bar a)$, when $\bar q < 1$.** Let $E$ be a real Hilbert space and
$n \ge 1$, and let the example $k$ have the curvature $h_k$, the centre $c_k \in E$ and the step
$\alpha_k$ (real numbers). From $w_0 \in E$, the method draws the indices $k_0, k_1, \dots$
uniformly and independently and sets $w_{t+1} = w_t - \alpha_{k_t} \nabla f_{k_t}(w_t)$ with
$f_k(w) = \frac{h_k}2 \|w - c_k\|^2$: the stochastic gradient method with the loss $\alpha_k f_k$ on
the example $k$ and the step $1$. Means are over the indices. Let $a_k = \alpha_k h_k$,
$\bar a = \frac1n \sum_k a_k$, $c_\alpha = \sum_k a_k c_k / \sum_k a_k$ when $\sum_k a_k \ne 0$,
$\bar q = \frac1n \sum_k (1 - a_k)^2$, $B = \frac1n \sum_k a_k^2 \|c_k - c_\alpha\|^2$, and
$\bar w_N = \frac1N \sum_{t=1}^N w_t$. If $\bar q < 1$ (which gives $0 < \bar a < 2$), then:

1. the mean of $\bar w_N$ tends to $c_\alpha$ as $N \to \infty$;
2. $N$ times the mean of $\|\bar w_N - c_\alpha\|^2$ tends to
   $B (2 - \bar a) / ((1 - \bar q) \bar a)$ as $N \to \infty$.

Source: averaging the iterates is the method of B. T. Polyak and A. B. Juditsky, *Acceleration of
stochastic approximation by averaging*, SIAM Journal on Control and Optimization 30 (1992); the
limits are derived here. -/
theorem averaged_iterates [NeZero n] (h α : Fin n → ℝ) (c : Fin n → E) (w₀ : E) :
    let a : Fin n → ℝ := fun k => α k * h k
    let abar : ℝ := (∑ k, a k) / n
    let cα := (∑ k, a k)⁻¹ • ∑ k, a k • c k
    let qbar : ℝ := (∑ k, (1 - a k) ^ 2) / n
    let B : ℝ := (∑ k, a k ^ 2 * ‖c k - cα‖ ^ 2) / n
    let wbar := fun (N : ℕ) (κ : Fin N → Fin n) => (N : ℝ)⁻¹ • ∑ t ∈ range N,
      sgmIterate (fun w k => α k * (h k / 2 * ‖w - c k‖ ^ 2)) (fun _ => 1) w₀ id
        (fun s => if hs : s < N then κ ⟨s, hs⟩ else 0) (t + 1)
    qbar < 1 →
      Tendsto (fun N => ∫ κ, wbar N κ ∂(indexMeasure n N)) atTop (𝓝 cα) ∧
      Tendsto (fun N : ℕ => (N : ℝ) * ∫ κ, ‖wbar N κ - cα‖ ^ 2 ∂(indexMeasure n N)) atTop
        (𝓝 (B * (2 - abar) / ((1 - qbar) * abar))) := by
  intro a abar cα qbar B wbar hq
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne n))
  have hq0 : 0 ≤ qbar := div_nonneg (sum_nonneg fun k _ => sq_nonneg _) hn.le
  have habs : |1 - abar| < 1 := by
    rw [← sq_lt_one_iff_abs_lt_one]
    exact (sq_one_sub_le a).trans_lt hq
  have habar : 0 < abar := by
    rw [abs_lt] at habs
    linarith
  have hsum : ∑ k, a k ≠ 0 := by
    intro hz
    simp only [abar, hz, zero_div, lt_irrefl] at habar
  have hcα := sum_smul_dev c hsum
  have hq1 : 0 < 1 - qbar := by linarith
  -- the averaged iterate from the sum of deviations
  have hwbar : ∀ N, 1 ≤ N → ∀ κ : Fin N → Fin n,
      wbar N κ = cα + (N : ℝ)⁻¹ • psum h α c w₀ cα N κ := by
    intro N hN κ
    have hN' : (N : ℝ) ≠ 0 := by positivity
    simp only [wbar, psum, sum_sub_distrib, sum_const, card_range, smul_sub,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hN', one_smul]
    abel
  -- the means
  have hmean := (mean_of_iterates h α c w₀).1 hsum
  have hvsum : ∀ N, ∫ κ, psum h α c w₀ cα N κ ∂(indexMeasure n N) =
      ∑ t ∈ range N, (1 - abar) ^ (t + 1) • (w₀ - cα) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [psum_mean_succ, ih, sum_range_succ]
      congr 1
      have := hmean (N + 1)
      change ∫ κ, run h α c w₀ (ext κ) (N + 1) ∂(indexMeasure n (N + 1)) = _ at this
      rw [this, add_sub_cancel_left]
  refine ⟨?_, ?_⟩
  · have hv : Tendsto (fun t : ℕ => (1 - abar) ^ (t + 1) • (w₀ - cα)) atTop (𝓝 0) := by
      have := ((tendsto_pow_atTop_nhds_zero_of_abs_lt_one habs).comp
        (tendsto_add_atTop_nat 1)).smul_const (w₀ - cα)
      simpa using this
    have hc := hv.cesaro_smul.const_add cα
    rw [add_zero] at hc
    refine hc.congr' (eventually_atTop.2 ⟨1, fun N hN => ?_⟩)
    beta_reduce
    rw [integral_congr_ae (ae_of_all _ (hwbar N hN)), integral_add (integrable_const _)
      Integrable.of_finite, integral_const, probReal_univ, one_smul, integral_smul, hvsum]
  · -- second moments, cross terms and squared sums
    set M := B / (1 - qbar) with hM
    have hm := (second_moment_of_iterates h α c w₀).2 hq
    change Tendsto (fun N => ∫ κ, ‖run h α c w₀ (ext κ) N - cα‖ ^ 2 ∂(indexMeasure n N)) atTop
      (𝓝 M) at hm
    set m := fun N => ∫ κ, ‖run h α c w₀ (ext κ) N - cα‖ ^ 2 ∂(indexMeasure n N) with hmdef
    set X := fun N => ∫ κ, inner ℝ (psum h α c w₀ cα N κ) (run h α c w₀ (ext κ) N - cα)
      ∂(indexMeasure n N) with hXdef
    set S := fun N => ∫ κ, ‖psum h α c w₀ cα N κ‖ ^ 2 ∂(indexMeasure n N) with hSdef
    have hX : Tendsto X atTop (𝓝 (M / abar)) := by
      have hz : Tendsto (fun t => m (t + 1) - M) atTop (𝓝 0) := by
        have := (hm.comp (tendsto_add_atTop_nat 1)).sub_const M
        simpa using this
      have hy := tendsto_zero_of_contract (abs_nonneg _) habs hz (y := fun t => X t - M / abar)
        fun t => by
          have h1 : X (t + 1) = (1 - abar) * X t + m (t + 1) := cross_succ h α c w₀ cα hcα t
          have e : X (t + 1) - M / abar = (1 - abar) * (X t - M / abar) + (m (t + 1) - M) := by
            rw [h1]
            field_simp
            ring
          rw [e]
          calc |(1 - abar) * (X t - M / abar) + (m (t + 1) - M)|
              ≤ |(1 - abar) * (X t - M / abar)| + |m (t + 1) - M| := abs_add_le _ _
            _ = |1 - abar| * |X t - M / abar| + |m (t + 1) - M| := by rw [abs_mul]
      have := hy.add_const (M / abar)
      simpa using this
    have hS : ∀ N, S N = ∑ t ∈ range N, (2 * (1 - abar) * X t + m (t + 1)) := by
      intro N
      induction N with
      | zero => simp [S, integral_zero_steps]
      | succ N ih =>
        rw [sum_range_succ, ← ih]
        have := ssq_succ h α c w₀ cα hcα N
        simp only [S, X, m] at this ⊢
        rw [this]
        ring
    have hu : Tendsto (fun t => 2 * (1 - abar) * X t + m (t + 1)) atTop
        (𝓝 (2 * (1 - abar) * (M / abar) + M)) :=
      (hX.const_mul _).add (hm.comp (tendsto_add_atTop_nat 1))
    have hlim : 2 * (1 - abar) * (M / abar) + M = B * (2 - abar) / ((1 - qbar) * abar) := by
      rw [hM]
      field_simp
      ring
    rw [← hlim]
    refine hu.cesaro.congr fun N => ?_
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    · have hN' : (N : ℝ) ≠ 0 := by positivity
      rw [← hS, integral_congr_ae (ae_of_all _ fun κ => by
        rw [hwbar N hN κ, add_sub_cancel_left, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]),
        integral_const_mul]
      simp only [S]
      field_simp

omit [CompleteSpace E] in
/-- **On $\frac{h_k}2 \|w - c_k\|^2$ with $h_k > 0$, the weighted centre
$\sum_k \alpha_k h_k c_k / \sum_k \alpha_k h_k$ is the minimizer $c^*$ of the mean loss for nonzero
constant steps, and the average $\bar c$ of the centres for nonzero steps $\theta / h_k$; the latter
has excess loss $\|\frac1n \sum_k (h_k - \bar h)(c_k - \bar c)\|^2 / (2 \bar h)$.** Let $E$ be a
real inner product space, $n \ge 1$, and let the example $k$ have the curvature $h_k > 0$ and the
centre $c_k \in E$. Let $f(w) = \frac1n \sum_k \frac{h_k}2 \|w - c_k\|^2$,
$\bar h = \frac1n \sum_k h_k$, $c^* = \sum_k h_k c_k / \sum_k h_k$ and
$\bar c = \frac1n \sum_k c_k$. Then:

1. $f(w) = f(c^*) + \frac{\bar h}2 \|w - c^*\|^2$ for every $w \in E$;
2. for every real $s \ne 0$, $\sum_k s h_k c_k / \sum_k s h_k = c^*$;
3. for every real $\theta \ne 0$, with $\alpha_k = \theta / h_k$,
   $\sum_k \alpha_k h_k c_k / \sum_k \alpha_k h_k = \bar c$;
4. $f(\bar c) - f(c^*) = \|\frac1n \sum_k (h_k - \bar h)(c_k - \bar c)\|^2 / (2 \bar h)$.

Source: the stochastic Polyak step, which is proportional to $1/h_k$ on these losses, and bounds on
its convergence to a neighbourhood of the minimizer when the examples do not share it are, in
substance, in N. Loizou, S. Vaswani, I. Laradji and S. Lacoste-Julien, *Stochastic Polyak step-size
for SGD: an adaptive learning rate for fast convergence*, International Conference on Artificial
Intelligence and Statistics (2021). Item 1 is the weighted-centroid decomposition; the weighted
centres and the excess loss are derived here. -/
theorem steps_inverse_to_curvature [NeZero n] (h : Fin n → ℝ) (hh : ∀ k, 0 < h k)
    (c : Fin n → E) :
    let f := fun w : E => (n : ℝ)⁻¹ * ∑ k, h k / 2 * ‖w - c k‖ ^ 2
    let hbar : ℝ := (∑ k, h k) / n
    let cstar := (∑ k, h k)⁻¹ • ∑ k, h k • c k
    let cbar := (n : ℝ)⁻¹ • ∑ k, c k
    (∀ w, f w = f cstar + hbar / 2 * ‖w - cstar‖ ^ 2) ∧
      (∀ s : ℝ, s ≠ 0 → (∑ k, s * h k)⁻¹ • ∑ k, (s * h k) • c k = cstar) ∧
      (∀ θ : ℝ, θ ≠ 0 → (∑ k, θ / h k * h k)⁻¹ • ∑ k, (θ / h k * h k) • c k = cbar) ∧
      f cbar - f cstar = ‖(n : ℝ)⁻¹ • ∑ k, (h k - hbar) • (c k - cbar)‖ ^ 2 / (2 * hbar) := by
  intro f hbar cstar cbar
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne n))
  have hH : 0 < ∑ k, h k := sum_pos (fun k _ => hh k) univ_nonempty
  have hbar0 : 0 < hbar := div_pos hH hn
  have h1 : ∀ w, f w = f cstar + hbar / 2 * ‖w - cstar‖ ^ 2 := by
    intro w
    have hf : ∀ v : E, f v = (n : ℝ)⁻¹ / 2 * ∑ k, h k * ‖c k - v‖ ^ 2 := by
      intro v
      simp only [f, mul_sum]
      exact sum_congr rfl fun k _ => by rw [norm_sub_rev]; ring
    rw [hf w, hf cstar, LatentVariable.GaussianMixture.sum_mul_norm_sub_sq univ h c hH.ne' w,
      norm_sub_rev w cstar]
    simp only [hbar, cstar]
    ring
  refine ⟨h1, fun s hs => ?_, fun θ hθ => ?_, ?_⟩
  · have e1 : ∑ k, (s * h k) • c k = s • ∑ k, h k • c k := by
      rw [smul_sum]
      exact sum_congr rfl fun k _ => mul_smul _ _ _
    rw [← mul_sum, e1, smul_smul, mul_inv_rev, mul_assoc, inv_mul_cancel₀ hs, mul_one]
  · have e : ∀ k, θ / h k * h k = θ := fun k => by field_simp [(hh k).ne']
    simp only [cbar, e, sum_const, card_univ, Fintype.card_fin, ← smul_sum, smul_smul,
      nsmul_eq_mul]
    congr 1
    field_simp
  · rw [h1 cbar, add_sub_cancel_left]
    have e : (n : ℝ)⁻¹ • ∑ k, (h k - hbar) • (c k - cbar) = hbar • (cstar - cbar) := by
      have hz : ∑ k, (c k - cbar) = 0 := by
        rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ]
        simp only [cbar, smul_smul, mul_inv_cancel₀ hn.ne', one_smul, sub_self]
      have e1 : ∑ k, (h k - hbar) • (c k - cbar) = ∑ k, h k • (c k - cbar) := by
        simp only [sub_smul, sum_sub_distrib, ← smul_sum, hz, smul_zero, sub_zero]
      rw [e1]
      simp only [cstar, hbar, smul_sub, sum_sub_distrib, ← sum_smul, smul_smul]
      field_simp
    rw [e, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, norm_sub_rev]
    field_simp

/-- **On $\frac{h_k}2 \|w - c_k\|^2$ with $h_k > 0$, the exact line search on the drawn example
is the step $1/h_k$, and with these steps the stochastic gradient method moves to the centre of
the drawn example.** Let $E$ be a real Hilbert space, $n \ge 1$, and let the example $k$ have the
curvature $h_k > 0$ and the centre $c_k \in E$, with $f_k(w) = \frac{h_k}2 \|w - c_k\|^2$. Then:

1. for every $k$, every $w \ne c_k$ and every real $s \ne 1/h_k$,
   $f_k(w - \frac1{h_k} \nabla f_k(w)) < f_k(w - s \nabla f_k(w))$;
2. from every $w_0 \in E$, the stochastic gradient method with the loss $\frac1{h_k} f_k$ on the
   example $k$ and the step $1$ satisfies $w_{N+1} = c_{k_N}$ for every $N$ and every sequence of
   indices $k_0, k_1, \dots$.

Source: derived here. -/
theorem exact_line_search [NeZero n] (h : Fin n → ℝ) (hh : ∀ k, 0 < h k) (c : Fin n → E)
    (w₀ : E) :
    (∀ k (w : E), w ≠ c k → ∀ s : ℝ, s ≠ 1 / h k →
      h k / 2 * ‖w - (1 / h k) • gradient (fun v => h k / 2 * ‖v - c k‖ ^ 2) w - c k‖ ^ 2 <
        h k / 2 * ‖w - s • gradient (fun v => h k / 2 * ‖v - c k‖ ^ 2) w - c k‖ ^ 2) ∧
      ∀ (N : ℕ) (κ : Fin (N + 1) → Fin n),
        sgmOutput (fun w k => 1 / h k * (h k / 2 * ‖w - c k‖ ^ 2)) (fun _ => 1) w₀ id (N + 1) κ =
          c (κ (Fin.last N)) := by
  refine ⟨fun k w hw s hs => ?_, fun N κ => ?_⟩
  · have hg : gradient (fun v => h k / 2 * ‖v - c k‖ ^ 2) w = h k • (w - c k) := by
      have := gradient_step 1 (h k) (c k) w
      simp only [one_mul] at this
      exact this
    have hk := (hh k).ne'
    have e : ∀ s : ℝ, w - s • (h k • (w - c k)) - c k = (1 - s * h k) • (w - c k) := fun s => by
      module
    rw [hg, e, e]
    have h0 : 1 - 1 / h k * h k = 0 := by field_simp; ring
    have h1 : 1 - s * h k ≠ 0 := by
      intro h1
      apply hs
      field_simp
      linarith
    rw [h0, zero_smul, norm_zero, zero_pow two_ne_zero, mul_zero]
    have hp : 0 < ‖(1 - s * h k) • (w - c k)‖ :=
      norm_pos_iff.2 (smul_ne_zero h1 (sub_ne_zero.2 hw))
    exact mul_pos (by linarith [hh k]) (pow_pos hp 2)
  · change run h (fun k => 1 / h k) c w₀ (ext κ) (N + 1) = _
    rw [run_succ]
    have hk := (hh (ext κ N)).ne'
    rw [show 1 / h (ext κ N) * h (ext κ N) = 1 by field_simp, sub_self, zero_smul, zero_add,
      one_smul]
    simp only [ext, Nat.lt_succ_self, ↓reduceDIte]
    rfl

end Cslib.MachineLearning.SampleDependentSteps
