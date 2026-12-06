/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.EReal.Operations
public import Mathlib.Order.Monotone.Defs

namespace Cslib.Algorithms.Networking.NetworkCalculus

open scoped NNReal ENNReal

/-- **Continuous-time min-plus convolution and deconvolution.** Curves are nondecreasing
maps from real times to extended nonnegative reals, vanishing at strictly negative times.
The convolution of `f` and `g` at `t` is zero for `t < 0` and the infimum of `f (t - s) + g s`
over `0 ≤ s ≤ t` otherwise; it is again a curve.
Deconvolution is the supremum of signed extended-real differences over nonnegative shifts,
restricted to times at which no shift requires subtracting two infinities. It can be
strictly positive before time zero, so this curve class is not closed under deconvolution.

Le Boudec and Thiran, *Network Calculus: A Theory of Deterministic Queuing Systems for the
Internet*, LNCS 2050, Springer (2001), online edition (2022), §3.1.3, §3.1.6,
Definition 3.1.10, and §3.1.9, Definition 3.1.13. As in the continuous-time convention
stated here, no continuity, finiteness, or normalization at time zero is imposed. -/
public theorem_wanted exists_minPlusOperators :
    let Curve := {f : ℝ → ℝ≥0∞ // Monotone f ∧ ∀ t : ℝ, t < 0 → f t = 0}
    ∃ (conv : Curve → Curve → Curve)
      (deconv : (f g : Curve) →
        {t : ℝ // ∀ u : ℝ≥0, ¬ (f.val (t + u) = ⊤ ∧ g.val u = ⊤)} → EReal),
      (∀ (f g : Curve) (t : ℝ), 0 ≤ t →
        (conv f g).val t = ⨅ s : Set.Icc 0 t, f.val (t - s) + g.val s) ∧
      (∀ (f g : Curve) (t : ℝ), t < 0 → (conv f g).val t = 0) ∧
      (∀ (f g : Curve)
        (t : {t : ℝ // ∀ u : ℝ≥0, ¬ (f.val (t + u) = ⊤ ∧ g.val u = ⊤)}),
        deconv f g t = ⨆ u : ℝ≥0, (f.val (t.val + u) : EReal) - (g.val u : EReal)) ∧
      (∃ (f g : Curve)
        (t : {t : ℝ // ∀ u : ℝ≥0, ¬ (f.val (t + u) = ⊤ ∧ g.val u = ⊤)}),
        t.val < 0 ∧ 0 < deconv f g t)

end Cslib.Algorithms.Networking.NetworkCalculus
