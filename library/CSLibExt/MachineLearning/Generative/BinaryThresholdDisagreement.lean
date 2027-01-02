/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.PACLearning.NearestNeighbor
import Mathlib.Algebra.Order.Group.Pointwise.Interval

/-!
# Disagreement at the binary classification threshold

The binary Bayes threshold rule `binaryBayesClassifier` predicts label $1$ for a probability above
$1/2$ and label $0$ otherwise. If it gives different labels to two probabilities $p$ and $q$, then
$1/2$ lies between them, so $p$ is at least as close to the threshold as to $q$:
$|p - 1/2| \le |p - q|$
(`Cslib.MachineLearning.PACLearning.abs_sub_half_le_abs_sub_of_binaryBayesClassifier_ne`). This is
the case $c = 1/2$ of Mathlib's `Set.abs_sub_right_of_mem_uIcc`.

## References

* [J.-Y. Audibert and A. B. Tsybakov, *Fast learning rates for plug-in
  classifiers*][audibert2007fast] (electronic reprint, proof of Lemma 3.1, pp. 8–9 (pointwise
  implication, with labels interchanged here so that ties go to $0$)) (not read; unverified).
* [W. Kotłowski and K. Dembczyński, *Surrogate regret bounds for generalized classification
  performance metrics*][kotlowski2015surrogate] (§4, p. 310, proof of (10) (threshold $1/2$, with
  labels interchanged)) (not read; unverified).
-/

public section

namespace Cslib.MachineLearning.PACLearning

/-- **Disagreement at the binary classification threshold.** For $p, q \in [0, 1]$, let $b(t)$ be
$1$ if $t > 1/2$ and $0$ otherwise. If $b(p) \ne b(q)$, then

$$\left|p - \tfrac12\right| \le |p - q|.$$

Here $b$ is the binary Bayes threshold `binaryBayesClassifier` of the identity of $[0, 1]$, whose
labels are the Booleans, `true` for $1$ and `false` for $0$. The bound is derived from Mathlib's
`Set.abs_sub_right_of_mem_uIcc`, since disagreement puts $1/2$ between $q$ and $p$.

Source: [J.-Y. Audibert and A. B. Tsybakov, *Fast learning rates for plug-in
classifiers*][audibert2007fast] (electronic reprint, proof of Lemma 3.1, pp. 8–9 (pointwise
implication, with labels interchanged here so that ties go to $0$)) (not read; unverified);
[W. Kotłowski and K. Dembczyński, *Surrogate regret bounds for generalized classification
performance metrics*][kotlowski2015surrogate] (§4, p. 310, proof of (10) (threshold $1/2$, with
labels interchanged)) (not read; unverified). -/
theorem abs_sub_half_le_abs_sub_of_binaryBayesClassifier_ne {p q : unitInterval}
    (h : binaryBayesClassifier id p ≠ binaryBayesClassifier id q) :
    |(p : ℝ) - 1 / 2| ≤ |(p : ℝ) - q| := by
  -- the labels differ exactly when `p` and `q` lie on different sides of `1/2`
  have h' : ¬((1 / 2 : ℝ) < p ↔ (1 / 2 : ℝ) < q) := fun hiff =>
    h (by simp only [binaryBayesClassifier, id_eq, hiff])
  -- so `1/2` lies between `q` and `p`
  refine Set.abs_sub_right_of_mem_uIcc (Set.mem_uIcc.2 ?_)
  rcases lt_or_ge (1 / 2 : ℝ) p with hp | hp <;> rcases lt_or_ge (1 / 2 : ℝ) q with hq | hq
  · exact absurd (iff_of_true hp hq) h'
  · exact Or.inl ⟨hq, hp.le⟩
  · exact Or.inr ⟨hp, hq.le⟩
  · exact absurd (iff_of_false hp.not_gt hq.not_gt) h'

end Cslib.MachineLearning.PACLearning
