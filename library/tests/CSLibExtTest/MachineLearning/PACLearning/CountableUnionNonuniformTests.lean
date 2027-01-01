/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.PACLearning.CountableUnionNonuniform

/-!
# Tests for the nonuniform learnability of countable unions and countable classes

The threshold classifiers $f_n(x) = [x < n]$ on $\mathbb{N}$ with labels in `Bool` and the 0-1
loss:

* the class $\{f_3\}$ has the Hoeffding rate $\sqrt{\log(2/\delta)/(2m)}$ over all laws;
* on every sample, an approximate structural risk minimizer over the singletons $\{f_n\}$ with the
  Hoeffding penalties exists for every slack $\eta > 0$;
* the threshold classifiers are nonuniformly learnable over all laws, by one learner whose events of
  success are measurable;
* some countable class of binary classifiers on $\mathbb{N}$ has infinite VC dimension.

The second example assumes $\eta > 0$; the hypotheses of the theorems used are proved.
-/

namespace CSLibExtTest.MachineLearning.CountableUnionNonuniformTests

open MeasureTheory Real Cslib.MachineLearning.PACLearning
open CSLibExt.MachineLearning.GeneralizationBounds (empiricalRisk risk)
open scoped ENNReal

-- The threshold classifier at `n`.
private def threshold (n : ℕ) (x : ℕ) : Bool := decide (x < n)

-- The 0-1 loss takes values in `[0, 1]`.
private theorem zeroOneLoss_mem (g : ℕ → Bool) (p : ℕ × Bool) : zeroOneLoss g p ∈ Set.Icc 0 1 := by
  simp only [zeroOneLoss, Set.indicator]
  split_ifs <;> norm_num

/-- The singleton of a threshold classifier has the Hoeffding rate over all laws. -/
example : HasUniformConvergenceRate
    (fun h : ({threshold 3} : Set (ℕ → Bool)) ↦ zeroOneLoss (h : ℕ → Bool)) Set.univ
    (fun m δ ↦ √(Real.log (2 / δ) / (2 * m))) :=
  hasUniformConvergenceRate_singleton zeroOneLoss (threshold 3) (measurable_of_countable _)
    (zeroOneLoss_mem _)

/-- On every sample of size $m \ge 1$ and for every slack $\eta > 0$, an approximate structural risk
minimizer over the threshold classifiers with the Hoeffding penalties at confidence $1$ exists. -/
example (m : ℕ) [NeZero m] (S : Fin m → ℕ × Bool) {η : ℝ} (hη : 0 < η) :
    ∃ p : ℕ × (ℕ → Bool), p.2 ∈ ({threshold p.1} : Set (ℕ → Bool)) ∧ ∀ n,
      ∀ h ∈ ({threshold n} : Set (ℕ → Bool)),
        empiricalRisk zeroOneLoss S p.2 + √(Real.log (2 / ((1 / 2) ^ (p.1 + 1) * 1)) / (2 * m)) ≤
          empiricalRisk zeroOneLoss S h + √(Real.log (2 / ((1 / 2) ^ (n + 1) * 1)) / (2 * m)) +
            η :=
  exists_isApproxSRM zeroOneLoss (fun n ↦ {threshold n}) (fun _ m δ ↦ √(Real.log (2 / δ) / (2 * m)))
    (fun j ↦ (1 / 2) ^ (j + 1)) (fun g p ↦ (zeroOneLoss_mem g p).1) (fun _ _ _ ↦ sqrt_nonneg _)
    ⟨0, threshold 0, rfl⟩ 1 hη S

/-- The threshold classifiers are nonuniformly learnable over all laws, by one learner whose events
of success are measurable. -/
example : ∃ J : (m : ℕ) → (Fin m → ℕ × Bool) → ℕ, (∀ m, Measurable (J m)) ∧
    ∀ n, ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ → ∃ M : ℕ, ∀ (m : ℕ) [NeZero m], M ≤ m →
      ∀ (D : Measure (ℕ × Bool)) [IsProbabilityMeasure D],
        MeasurableSet {S | risk zeroOneLoss D (threshold (J m S)) ≤
          risk zeroOneLoss D (threshold n) + ε} ∧
        1 - δ ≤ (Measure.pi fun _ : Fin m ↦ D).real
          {S | risk zeroOneLoss D (threshold (J m S)) ≤ risk zeroOneLoss D (threshold n) + ε} :=
  exists_nonuniform_learner_of_seq threshold fun _ ↦ MeasurableSet.of_discrete

/-- Some countable class of binary classifiers on the natural numbers has infinite VC dimension. -/
example : ∃ f : ℕ → ℕ → Bool, ¬ HasFiniteVCDim (Set.range f) :=
  exists_seq_not_hasFiniteVCDim.imp fun _ h ↦ h.1

end CSLibExtTest.MachineLearning.CountableUnionNonuniformTests
