/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Sign disagreement probability for a one-sparse Gaussian signal

For a centered Gaussian feature vector with independent coordinates of variances
$\lambda_1, \dots, \lambda_d > 0$ and a weight vector $w$ whose residual variance
$\sum_{j \ne t} \lambda_j w_j^2$ off the $t$-th coordinate is positive, this module states, as a
wanted theorem, the formula for the probability that the sign of $\langle w, Z\rangle$ differs
from the sign of the $t$-th standardized coordinate, given by Muthukumar, Narang, Subramanian,
Belkin, Hsu and Sahai (Proposition 17, equation (18)) (not read; unverified).

## References

* [V. Muthukumar, A. Narang, V. Subramanian, M. Belkin, D. Hsu and A. Sahai, *Classification vs
  regression in overparameterized regimes: Does the loss function matter?* (Section 5.2,
  Proposition 17, equation (18), with notation in equations
  (14)–(16))][muthukumar2021classification] (not read; unverified)
-/

namespace Cslib.MachineLearning.OneSparseGaussian

open MeasureTheory ProbabilityTheory

/-- **Sign disagreement probability for a one-sparse Gaussian signal.** Let $d \ge 2$ be an
integer, let $\lambda_1, \dots, \lambda_d > 0$, and let the test feature vector $Z$ have law
$\mathcal N(0, \operatorname{diag}(\lambda_1, \dots, \lambda_d))$. Fix an index $t$ and
$w \in \mathbb R^d$, put $S = \sqrt{\lambda_t}\, w_t$ and
$N = \bigl(\sum_{j \ne t} \lambda_j w_j^2\bigr)^{1/2}$, and assume $N > 0$. Write
$\operatorname{sgn}(u) = 1$ for $u \ge 0$ and $\operatorname{sgn}(u) = -1$ otherwise. Muthukumar,
Narang, Subramanian, Belkin, Hsu and Sahai (Proposition 17, equation (18)) (not read; unverified)
state that the probability over $Z$ that $\operatorname{sgn}(\langle w, Z\rangle)$ differs from
$\operatorname{sgn}(Z_t / \sqrt{\lambda_t})$ is $\tfrac12 - \tfrac1\pi \arctan(S / N)$, with
$\arctan$ taking values in $(-\pi/2, \pi/2)$.

Main's `MathlibExt.Probability.Distributions.SheppardArcsine.sheppard_quadrant_probability_arcsine`
is the expected route to a proof.

Conventions: indices run over `Fin d`, from $0$; the law
$\mathcal N(0, \operatorname{diag}(\lambda_1, \dots, \lambda_d))$ is the product of the
one-dimensional laws $\mathcal N(0, \lambda_j)$ (`gaussianReal`), and the probability is its
`Measure.real`.

Source: as stated on the repository page
`graph/roadmap/ComputerScience/machine-learning/supervised-learning/`
`effective-ranks-and-benign-overfitting/double-descent-and-overparameterized-regression/`
`one-sparse-gaussian-classification-risk.md`, which credits [V. Muthukumar, A. Narang,
V. Subramanian, M. Belkin, D. Hsu and A. Sahai, *Classification vs regression in
overparameterized regimes: Does the loss function matter?* (Section 5.2, Proposition 17,
equation (18), with notation in equations (14)–(16))][muthukumar2021classification]
(not read; unverified). -/
public theorem_wanted prob_sign_ne_eq_half_sub_arctan (d : ℕ) (hd : 2 ≤ d) (lam : Fin d → ℝ)
    (hlam : ∀ j, 0 < lam j) (t : Fin d) (w : Fin d → ℝ)
    (hN : 0 < Real.sqrt (∑ j ∈ Finset.univ.erase t, lam j * w j ^ 2)) :
    (Measure.pi fun j => gaussianReal 0 (lam j).toNNReal).real
        {z : Fin d → ℝ | (if 0 ≤ ∑ j, w j * z j then (1 : ℝ) else -1) ≠
          (if 0 ≤ z t / Real.sqrt (lam t) then (1 : ℝ) else -1)} =
      1 / 2 - Real.arctan (Real.sqrt (lam t) * w t /
        Real.sqrt (∑ j ∈ Finset.univ.erase t, lam j * w j ^ 2)) / Real.pi

end Cslib.MachineLearning.OneSparseGaussian
