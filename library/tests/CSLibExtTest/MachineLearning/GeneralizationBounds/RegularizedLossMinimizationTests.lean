/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.GeneralizationBounds.RegularizedLossMinimization

/-!
# Tests for the stability of regularized loss minimization

For the absolute loss $\ell(w, z) = |w - z|$ on the real line, which is convex and $1$-Lipschitz in
$w$ (both proved in the file), and $\lambda > 0$:

* every minimizer of the regularized empirical risk lies in $[-1/\lambda, 1/\lambda]$;
* a rule that returns such a minimizer on every sample of $m \ge 1$ examples is on-average
  replace-one stable with rate $2/(\lambda m)$.

The examples assume $\lambda > 0$, $m \ge 1$ and that the point, or the value of the rule on every
sample, is such a minimizer.
-/

namespace CSLibExtTest.MachineLearning.GeneralizationBounds.RegularizedLossMinimization

open MeasureTheory CSLibExt.MachineLearning.GeneralizationBounds

-- the absolute loss is convex in the hypothesis
private theorem convex_abs (z : ℝ) : ConvexOn ℝ Set.univ fun w : ℝ ↦ |w - z| := by
  convert (convexOn_univ_norm (E := ℝ)).translate_right (-z) using 1
  · simp
  · funext w
    simp [Real.norm_eq_abs, neg_add_eq_sub]

-- the absolute loss is `1`-Lipschitz in the hypothesis
private theorem lip_abs (z w w' : ℝ) : abs (|w - z| - |w' - z|) ≤ 1 * ‖w - w'‖ := by
  rw [one_mul, Real.norm_eq_abs]
  calc abs (|w - z| - |w' - z|) ≤ |(w - z) - (w' - z)| := abs_abs_sub_abs_le_abs_sub _ _
    _ = |w - w'| := by ring_nf

/-- Every minimizer for the absolute loss lies in $[-1/\lambda, 1/\lambda]$. -/
example {m : ℕ} [NeZero m] {lam : ℝ} (hlam : 0 < lam) {S : Fin m → ℝ} {u : ℝ}
    (hu : IsMinOn (fun w ↦ empiricalRisk (fun w z ↦ |w - z|) S w + lam * ‖w‖ ^ 2) Set.univ u) :
    |u| ≤ 1 / lam := by
  simpa [Real.norm_eq_abs] using norm_le_of_isMinOn_regularized zero_le_one lip_abs hlam hu

/-- Regularized minimization of the absolute loss is stable with rate $2/(\lambda m)$. -/
example {m : ℕ} [NeZero m] {lam : ℝ} (hlam : 0 < lam) {A : (Fin m → ℝ) → ℝ}
    (hA : ∀ S, IsMinOn (fun w ↦ empiricalRisk (fun w z ↦ |w - z|) S w + lam * ‖w‖ ^ 2)
      Set.univ (A S)) :
    IsOnAverageReplaceOneStable (fun w z : ℝ ↦ |w - z|) (fun S (_ : Unit) ↦ A S)
      (Measure.dirac ()) (2 / (lam * m)) := by
  simpa using isOnAverageReplaceOneStable_regularized convex_abs zero_le_one lip_abs hlam hA

end CSLibExtTest.MachineLearning.GeneralizationBounds.RegularizedLossMinimization
