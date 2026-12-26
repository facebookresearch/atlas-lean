/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Lazy training and the linearization bound under large output scaling

Rescaling a smooth model `h` by a large factor `α` around an initialization `w₀` with `h(w₀) = 0`
keeps the gradient flow of `w ↦ R(α h(w)) / α²` within `O(1/α)` of `w₀` and `O(1/α²)` of the
gradient flow of the linearized model, and its predictions within `O(1/α)` of the linearized
predictions: the lazy-training regime of Chizat, Oyallon and Bach.

Source: L. Chizat, E. Oyallon and F. Bach, "On lazy training in differentiable programming",
Advances in Neural Information Processing Systems 32 (NeurIPS 2019),
https://proceedings.neurips.cc/paper/2019/hash/ae614c557843b1df326cb29c57225459-Abstract.html;
numbering as in arXiv:1812.07956v5, https://arxiv.org/abs/1812.07956v5: Section 2.1 (the setting,
Assumption 2.1 and the two gradient flows), Theorem 2.2 and Theorem 2.4.
-/

@[expose] public section

namespace Cslib.MachineLearning.LazyTraining

open Set Filter
open scoped NNReal

/-- **Lazy training and the linearization bound under large output scaling** (Chizat, Oyallon and
Bach, Theorems 2.2 and 2.4). Let `p ≥ 1`, let `F` be a real Hilbert space, let `R : F → [0, ∞)` be
differentiable with Lipschitz gradient `∇R`, and let `h : ℝ^p → F` be differentiable with
derivative `Dh` Lipschitz on a ball around `w₀ ∈ ℝ^p`. For a scaling parameter `α > 0`, the
rescaled model is `h_α(w) = α h(w)`, and its scaled-time gradient flow is a path `w_α` with
`w_α(0) = w₀` and `ẇ_α(t) = -(1/α²) ∇(R ∘ h_α)(w_α(t))` for `t ≥ 0` (one-sided at `t = 0`).
The linearized model is `h̄_α(w) = α Dh(w₀)(w - w₀)`, and `w̄_α` is the corresponding gradient
flow, `w̄_α(0) = w₀` and `(w̄_α)'(t) = -(1/α²) ∇(R ∘ h̄_α)(w̄_α(t))`. The statement is about every
family of such flows `(w_α, w̄_α)_{α > 0}`.

1. *(Finite-horizon lazy regime, Theorem 2.2.)* If `h(w₀) = 0`, then for every finite horizon
   `T > 0` there are `C` and `α₀` such that for every `α ≥ α₀` and every `t ∈ [0, T]`:
   `‖w_α(t) - w₀‖ ≤ C / α`, `‖w_α(t) - w̄_α(t)‖ ≤ C / α²` and
   `‖h_α(w_α(t)) - h̄_α(w̄_α(t))‖ ≤ C / α`.
2. *(Uniform-in-time extension, Theorem 2.4.)* Suppose moreover that `R` is `M`-smooth (`∇R` is
   `M`-Lipschitz) and `m`-strongly convex (`m > 0`) with minimizer `y*` and condition number
   `κ = M / m`, that `Dh` is `L`-Lipschitz on all of `ℝ^p` with `L > 0`, and that
   `σ > 0` bounds the smallest singular value of the adjoint `Dh(w₀)*` from below,
   `σ ‖y‖ ≤ ‖Dh(w₀)* y‖` for every `y ∈ F` (so `Dh(w₀)` is onto `F`). Let
   `C₀ = σ³ / (32 κ^{3/2} ‖Dh(w₀)‖ L)`, with `‖Dh(w₀)‖` the operator norm.
   * Without the condition `h(w₀) = 0`: if `‖h(w₀)‖ ≤ C₀` and `α > ‖y*‖ / C₀`, then for every
     `t ≥ 0`, `‖α h(w_α(t)) - y*‖ ≤ √κ ‖α h(w₀) - y*‖ exp(-m σ² t / 4)`.
   * If moreover `h(w₀) = 0`, there are `C` and `α₀` such that for every `α ≥ α₀` and every
     `t ≥ 0`: `‖w_α(t) - w₀‖ ≤ C / α`, `‖h_α(w_α(t)) - h̄_α(w̄_α(t))‖ ≤ C / α` and
     `‖w_α(t) - w̄_α(t)‖ ≤ C log α / α²`.

The source takes `σ` to be the smallest singular value `σ_min` itself; the statement for every
lower bound `σ ≤ σ_min` is equivalent, since `C₀` increases and the rate `exp(-m σ² t / 4)`
decreases with `σ`. The source's `Dh` is locally Lipschitz everywhere; the finite-horizon item
assumes it only on a ball around `w₀`, as the page does.

Source: L. Chizat, E. Oyallon and F. Bach, NeurIPS 2019,
https://proceedings.neurips.cc/paper/2019/hash/ae614c557843b1df326cb29c57225459-Abstract.html;
numbering as in arXiv:1812.07956v5: Assumption 2.1 and the two gradient flows of Section 2.1,
Theorem 2.2 (general lazy training) and Theorem 2.4 (over-parameterized lazy training). -/
theorem_wanted lazy_training_linearization {p : ℕ} (hp : 1 ≤ p) {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (R : F → ℝ) (hR0 : ∀ y, 0 ≤ R y) (hRdiff : Differentiable ℝ R)
    (KR : ℝ≥0) (hRlip : LipschitzWith KR (gradient R))
    (h : EuclideanSpace ℝ (Fin p) → F) (hdiff : Differentiable ℝ h)
    (w₀ : EuclideanSpace ℝ (Fin p)) (r : ℝ) (hr : 0 < r) (Kh : ℝ≥0)
    (hDh : LipschitzOnWith Kh (fderiv ℝ h) (Metric.ball w₀ r))
    (w wbar : ℝ → ℝ → EuclideanSpace ℝ (Fin p))
    (hw : ∀ α > 0, w α 0 = w₀ ∧ ∀ t ≥ 0, HasDerivWithinAt (w α)
      (-(α ^ 2)⁻¹ • gradient (fun v => R (α • h v)) (w α t)) (Ici 0) t)
    (hwbar : ∀ α > 0, wbar α 0 = w₀ ∧ ∀ t ≥ 0, HasDerivWithinAt (wbar α)
      (-(α ^ 2)⁻¹ • gradient (fun v => R (α • fderiv ℝ h w₀ (v - w₀))) (wbar α t)) (Ici 0) t) :
    (h w₀ = 0 → ∀ T > 0, ∃ C α₀ : ℝ, ∀ α ≥ α₀, 0 < α → ∀ t ∈ Icc 0 T,
      ‖w α t - w₀‖ ≤ C / α ∧ ‖w α t - wbar α t‖ ≤ C / α ^ 2 ∧
      ‖α • h (w α t) - α • fderiv ℝ h w₀ (wbar α t - w₀)‖ ≤ C / α) ∧
    ∀ (M m : ℝ≥0) (ystar : F) (L : ℝ≥0) (σ : ℝ),
      LipschitzWith M (gradient R) → 0 < m → StrongConvexOn univ m R → (∀ y, R ystar ≤ R y) →
      0 < L → LipschitzWith L (fderiv ℝ h) → 0 < σ →
      (∀ y : F, σ * ‖y‖ ≤ ‖ContinuousLinearMap.adjoint (fderiv ℝ h w₀) y‖) →
      let κ : ℝ := M / m
      let C₀ : ℝ := σ ^ 3 / (32 * κ ^ (3 / 2 : ℝ) * ‖fderiv ℝ h w₀‖ * L)
      (‖h w₀‖ ≤ C₀ → ∀ α > ‖ystar‖ / C₀, ∀ t ≥ 0,
        ‖α • h (w α t) - ystar‖ ≤
          Real.sqrt κ * ‖α • h w₀ - ystar‖ * Real.exp (-(m * σ ^ 2 * t / 4))) ∧
      (h w₀ = 0 → ∃ C α₀ : ℝ, ∀ α ≥ α₀, 0 < α → ∀ t ≥ 0,
        ‖w α t - w₀‖ ≤ C / α ∧
        ‖α • h (w α t) - α • fderiv ℝ h w₀ (wbar α t - w₀)‖ ≤ C / α ∧
        ‖w α t - wbar α t‖ ≤ C * Real.log α / α ^ 2)

end Cslib.MachineLearning.LazyTraining
