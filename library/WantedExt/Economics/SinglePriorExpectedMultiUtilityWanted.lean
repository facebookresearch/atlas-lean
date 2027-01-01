/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Topology.MetricSpace.Basic

open MeasureTheory
open scoped BigOperators

namespace WantedExt.Economics.SinglePriorExpectedMultiUtility

private noncomputable def mix {X : Type*} [MeasurableSpace X]
    (t : ℝ) (h₀ : 0 ≤ t) (h₁ : t ≤ 1) (p q : ProbabilityMeasure X) :
    ProbabilityMeasure X :=
  ⟨ENNReal.ofReal t • (p : Measure X) + ENNReal.ofReal (1 - t) • (q : Measure X), ⟨by
    simp only [add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add h₀ (sub_nonneg.mpr h₁)]
    simp⟩⟩

private noncomputable def reduceLottery {Ω X : Type*} [Fintype Ω] [MeasurableSpace X]
    (α : Convexity.StdSimplex ℝ Ω) (f : Ω → ProbabilityMeasure X) : ProbabilityMeasure X :=
  ⟨∑ ω, ENNReal.ofReal (α.weights ω) • (f ω : Measure X), ⟨by
    simp only [sum_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun ω _ => α.weights_nonneg ω)]
    simp⟩⟩

/-- A reflexive and transitive, possibly incomplete preference relation on acts over a finite
nonempty state space and a compact metric prize space satisfies independence, closed-graph
continuity, and reduction if and only if it has a single-prior expected multi-utility
representation. Lotteries are Borel probability measures with their weak topology, acts have
the product topology, and utilities are continuous real functions. Reduction allows its
probability vector to depend on the act; the representing prior is shared by all acts and all
utilities in a nonempty family.

Source: E. A. Ok, P. Ortoleva and G. Riella, "Incomplete preferences under uncertainty:
indecisiveness in beliefs versus tastes", *Econometrica* 80(4) (2012), 1791–1808,
Sections 2 and 3.2, Theorem 1, https://doi.org/10.3982/ECTA8040. -/
public theorem_wanted singlePriorExpectedMultiUtility {Ω X : Type*} [Fintype Ω] [Nonempty Ω]
    [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (R : (Ω → ProbabilityMeasure X) → (Ω → ProbabilityMeasure X) → Prop)
    (h_refl : ∀ f, R f f) (h_trans : ∀ f g h, R f g → R g h → R f h) :
    ((∀ (f g h : Ω → ProbabilityMeasure X) (t : ℝ) (h₀ : 0 < t) (h₁ : t ≤ 1),
        R f g → R (fun ω => mix t h₀.le h₁ (f ω) (h ω))
          (fun ω => mix t h₀.le h₁ (g ω) (h ω))) ∧
      IsClosed {fg : (Ω → ProbabilityMeasure X) × (Ω → ProbabilityMeasure X) |
        R fg.1 fg.2} ∧
      (∀ f : Ω → ProbabilityMeasure X, ∃ α : Convexity.StdSimplex ℝ Ω,
        R (fun _ => reduceLottery α f) f ∧ R f (fun _ => reduceLottery α f))) ↔
    ∃ μ : Convexity.StdSimplex ℝ Ω, ∃ U : Set C(X, ℝ),
      U.Nonempty ∧ ∀ f g : Ω → ProbabilityMeasure X,
        R f g ↔ ∀ u ∈ U,
          (∑ ω, μ.weights ω * ∫ x, u x ∂(g ω : Measure X)) ≤
            ∑ ω, μ.weights ω * ∫ x, u x ∂(f ω : Measure X)

end WantedExt.Economics.SinglePriorExpectedMultiUtility
