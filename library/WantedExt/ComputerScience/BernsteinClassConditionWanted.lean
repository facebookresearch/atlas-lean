/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.MachineLearning.GeneralizationBounds.BernsteinClass
public import CSLibExt.MachineLearning.PACLearning.BayesOptimal
public import CSLibExt.MachineLearning.PACLearning.RiskBridge

/-! # Tsybakov low noise implies the Bernstein condition for 0–1 loss -/

@[expose] public section

open MeasureTheory
open Cslib.MachineLearning.PACLearning

namespace CSLibExt.MachineLearning.GeneralizationBounds

/-- **Bernstein condition under a binary low-noise margin.** Let `D` be the joint law of a feature
and its binary label, and let `η(x)` be the conditional probability of the label `true` given the
feature `x`, in the version given by `D.condKernel`. Suppose `α > 0` and, for every `t > 0`, the
feature marginal gives mass at most `C t^α` to `{x : |2η(x) - 1| ≤ t}`. Then, for some `B`, the
class of measurable binary classifiers with the 0–1 loss satisfies `BernsteinClassCondition` with
exponent `α / (α + 1)` relative to the Bayes classifier, which predicts `true` exactly when
`η(x) > 1/2`. One `B` serves every classifier, and the conclusion includes, as
`BernsteinClassCondition` does, that `B > 0`, that the losses are measurable and integrable, and
that the Bayes classifier minimizes the risk.

Source: S. Boucheron, O. Bousquet and G. Lugosi, *Theory of classification: a survey of some
recent advances*, ESAIM: Probability and Statistics 9 (2005), 323–375,
https://doi.org/10.1051/ps:2005018, as reporting the margin condition of A. B. Tsybakov,
*Optimal aggregation of classifiers in statistical learning*, The Annals of Statistics 32 (2004),
135–166, https://doi.org/10.1214/aos/1079120131. On p. 324 the source defines the Bayes
classifier, sending ties to the negative label, and states that it minimizes the risk. In §5.2,
p. 341, for an exponent `a ∈ [0, 1)` (here `a = α / (α + 1)`, so `a / (1 - a) = α`), it states
that the existence of `B > 0` with `P{|2η(X) - 1| ≤ t} ≤ B t^{a/(1-a)}` for all `t ≥ 0` is
equivalent to the existence of `β > 0` with `P{g(X) ≠ g*(X)} ≤ β (L(g) - L*)^a` for every
classifier `g`, and that this bounds the second moment of `1{g(X) ≠ Y} - 1{g*(X) ≠ Y}` by
`c (L(g) - L*)^a`; it omits the proof. The source does not
prove the case where the margin bound is assumed only for `t > 0`, or the measurability and
integrability conjuncts of `BernsteinClassCondition`. -/
public theorem_wanted bernsteinClassCondition_zeroOneLoss_of_tsybakovMargin
    {X : Type*} [MeasurableSpace X] (D : Measure (X × Bool)) [IsProbabilityMeasure D]
    (C α : ℝ) :
    let η := kernelTrueProb D.condKernel
    let H := {h : X → Bool // Measurable h}
    let hstar : H := ⟨binaryBayesClassifier η,
      measurable_binaryBayesClassifier (measurable_kernelTrueProb D.condKernel)⟩
    0 < α →
      (∀ t : ℝ, 0 < t → D.fst.real {x | |2 * (η x : ℝ) - 1| ≤ t} ≤ C * Real.rpow t α) →
      ∃ B, BernsteinClassCondition D (fun h : H => zeroOneLoss h.val) hstar B (α / (α + 1))

end CSLibExt.MachineLearning.GeneralizationBounds
