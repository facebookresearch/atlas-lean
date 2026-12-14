/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.MultiaccuratePredictors
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Multiaccuracy Boost

Kim, Ghorbani and Zou aim to achieve multiaccuracy by post-processing an initial predictor
`f₀ : X → [0, 1]` with black-box access to it; convergence requires additional hypotheses, in
particular initial predictions in the open interval `(0, 1)`. Their Algorithm 1 partitions `X` into
`X₀ = {f₀ ≤ 1/2}` and `X₁ = {f₀ > 1/2}` and, in each round, audits the current predictor on `X`,
`X₀` and `X₁`: if a test correlates with the residual `f_t - y` on one of these sets, the predictor
is updated there by a multiplicative step in log-odds, `f_{t+1}(x) ∝ e^{-η h(x)} f_t(x)`. This file
defines the one-sided multiaccuracy of the source, the expected cross-entropy loss, the update,
rounding, the classification error on a subpopulation, and runs of the algorithm in the
statistical-query form that the source's convergence proof uses. It proves that a stopped run
returns a one-sided multiaccurate predictor and that one-sided multiaccuracy for `C ∪ (-C)` is
main's two-sided `multiaccuracyPredicate` for `C`.

Labels `y : Bool` are read as `0` and `1` through `Bool.toNat`, as in
`Cslib.MachineLearning.multiaccuracyPredicate`. The source's deterministic labels `y : X → {0, 1}`
are taken here as a joint law `D` on `X × Bool`; the source's arguments go through for random
labels.

## References

[M. P. Kim, A. Ghorbani and J. Zou, *Multiaccuracy: Black-Box Post-Processing for Fairness in
Classification* (§2, §3, Algorithm 1 and Appendix B)][kim2018multiaccuracy]
-/

@[expose] public section

open MeasureTheory

namespace Cslib.MachineLearning.MultiaccuracyBoost

variable {X : Type*} [MeasurableSpace X]

/-- **One-sided multiaccuracy.** Let `D` be a distribution on `X × Bool`, `C` a class of functions
`X → ℝ`, `α` a real number and `p : X → ℝ` a predictor. The predictor is `(C, α)`-multiaccurate
in the one-sided sense if `E_{(x,y)∼D}[c(x) (p(x) - y)] ≤ α` for every `c ∈ C`. Main's
`multiaccuracyPredicate` is the two-sided notion `|E[c(x) (y - p(x))]| ≤ α`. As there, Lean's
integral is `0` for a non-integrable integrand.

Source: [M. P. Kim, A. Ghorbani and J. Zou, *Multiaccuracy: Black-Box Post-Processing for
Fairness in Classification* (§2.1, Definition (Multiaccuracy), equation (1))][kim2018multiaccuracy],
which takes `C ⊆ [-1, 1]^X`, `α ≥ 0` and `p : X → [0, 1]`. -/
def IsOneSidedMultiaccurate (D : Measure (X × Bool)) (C : Set (X → ℝ)) (α : ℝ) (p : X → ℝ) :
    Prop :=
  ∀ c ∈ C, ∫ z, c z.1 * (p z.1 - (z.2.toNat : ℝ)) ∂D ≤ α

/-- **Expected cross-entropy loss.** For a distribution `D` on `X × Bool` and a predictor
`p : X → ℝ`, `ℓ_D(p) = E_{(x,y)∼D}[-y log p(x) - (1 - y) log (1 - p(x))]`, with Mathlib's
`Real.log`. This is the totalized formula: `Real.log 0 = 0`, so a prediction of `0` or `1` never
gives an infinite loss, and Lean's integral is `0` for a non-integrable integrand, as in main's
`multiaccuracyPredicate`. It is the source's loss when `0 < p < 1` and the integrand is integrable.

Source: [M. P. Kim, A. Ghorbani and J. Zou, *Multiaccuracy: Black-Box Post-Processing for
Fairness in Classification* (§2, notation)][kim2018multiaccuracy]. -/
noncomputable def crossEntropy (D : Measure (X × Bool)) (p : X → ℝ) : ℝ :=
  ∫ z, -((z.2.toNat : ℝ) * Real.log (p z.1) + (1 - (z.2.toNat : ℝ)) * Real.log (1 - p z.1)) ∂D

open scoped Classical in
/-- **Multiplicative update on a set.** For a step size `η`, a test `h : X → ℝ`, a set `S ⊆ X` and
a predictor `p`, the updated predictor is
`p(x) e^{-η h(x)} / (p(x) e^{-η h(x)} + 1 - p(x))` for `x ∈ S` and `p(x)` otherwise: where
`x ∈ S` and `0 < p(x) < 1`, the odds `p / (1 - p)` are multiplied by `e^{-η h}`, which is the update
`p_{t+1}(x) ∝ e^{-η h(x)} p_t(x)` of the source, normalized so that the two label probabilities
add up to one.

Source: [M. P. Kim, A. Ghorbani and J. Zou, *Multiaccuracy: Black-Box Post-Processing for
Fairness in Classification* (Algorithm 1, last line, and Appendix B.2, proof of Lemma 6, the
update of the odds)][kim2018multiaccuracy]. -/
noncomputable def logOddsUpdate (η : ℝ) (h : X → ℝ) (S : Set X) (p : X → ℝ) : X → ℝ :=
  fun x => if x ∈ S then p x * Real.exp (-(η * h x)) / (p x * Real.exp (-(η * h x)) + (1 - p x))
    else p x

/-- **Rounded prediction.** A predictor `p` predicts the label `true` at `x` exactly when
`p(x) > 1/2`. The source rounds `p(x)` to `{0, 1}` without fixing the tie at `1/2`; predicting
`false` there matches its partition `X₀ = {p₀ ≤ 1/2}`, `X₁ = {p₀ > 1/2}`.

Source: [M. P. Kim, A. Ghorbani and J. Zou, *Multiaccuracy: Black-Box Post-Processing for
Fairness in Classification* (§2, notation, and Algorithm 1)][kim2018multiaccuracy]. -/
noncomputable def roundPrediction (p : X → ℝ) (x : X) : Bool :=
  decide (1 / 2 < p x)

/-- **Classification error on a subpopulation.** For a distribution `D` on `X × Bool`, a
measurable set `S ⊆ X` and a measurable predictor `p`, `er_S(p) = Pr_{(x,y)∼D}[p̄(x) ≠ y | x ∈ S]`,
the probability of a wrong rounded prediction given `x ∈ S`, computed as a ratio of `D`-measures (it
is `0` when `Pr[x ∈ S] = 0`). Without measurability the value is just that ratio.

Source: [M. P. Kim, A. Ghorbani and J. Zou, *Multiaccuracy: Black-Box Post-Processing for
Fairness in Classification* (§2, notation for the classification error)][kim2018multiaccuracy]. -/
noncomputable def classificationError (D : Measure (X × Bool)) (S : Set X) (p : X → ℝ) : ℝ :=
  (D {z | z.1 ∈ S ∧ roundPrediction p z.1 ≠ z.2}).toReal / (D {z | z.1 ∈ S}).toReal

/-- **Audited sets of Multiaccuracy Boost.** For an initial predictor `f₀`, the algorithm audits on
`X` and on the two parts `X₀ = {f₀ ≤ 1/2}` and `X₁ = {f₀ > 1/2}` of the partition by `f₀`.

Source: [M. P. Kim, A. Ghorbani and J. Zou, *Multiaccuracy: Black-Box Post-Processing for
Fairness in Classification* (Algorithm 1, "Let")][kim2018multiaccuracy]. -/
def auditSets (f₀ : X → ℝ) : Set (Set X) :=
  {Set.univ, {x | f₀ x ≤ 1 / 2}, {x | 1 / 2 < f₀ x}}

/-- **A run of Multiaccuracy Boost with statistical queries.** Let `D` be a distribution on
`X × Bool`, `C` a class of tests, `α` the accuracy parameter and `f₀` the initial predictor. A run
with `T` updates consists of predictors `f t`, estimates `est t` of the correlations, and for each
`t < T` an audited set `set t` and a test `test t`, such that:

* `f 0 = f₀`;
* for every `t ≤ T`, every audited set `S` and every `c ∈ C`, the estimate of the correlation of
  the restricted test `c_S` (equal to `c` on `S` and `0` elsewhere) with the residual is
  `α/4`-accurate: `|est t c_S - E[c_S(x) (f_t(x) - y)]| ≤ α/4`;
* for every `t < T`, `test t = c_S` for an audited set `S = set t` and some `c ∈ C`, its estimate is
  at least `3α/4`, and `f (t + 1)` is the update of `f t` on `S` by `test t` with step `η = α/4`.

The run has stopped at `T` (`BoostRun.Stopped`) when every restricted test `c_S` has estimate below
`3α/4`. The source's Algorithm 1 takes the test of largest estimated correlation among the
auditor's outputs on `X`, `X₀` and `X₁`; with an auditor that iterates over `C`, as the source
allows, its runs with the simultaneous query accuracy and the threshold stated here are runs in this
sense. Exhaustive search over `C` does not by itself make empirical estimates that accurate.
Estimates from fresh samples are not modelled; the accuracy condition is the one its convergence
proof assumes.

Source: [M. P. Kim, A. Ghorbani and J. Zou, *Multiaccuracy: Black-Box Post-Processing for
Fairness in Classification* (Algorithm 1; Appendix B.2, the paragraph before Lemma 6 and the
proof of Lemma 6, with step α/4)][kim2018multiaccuracy]. -/
structure BoostRun (D : Measure (X × Bool)) (C : Set (X → ℝ)) (α : ℝ) (f₀ : X → ℝ) (T : ℕ) where
  /-- The predictor after `t` updates. -/
  f : ℕ → X → ℝ
  /-- The estimate of the correlation of a test with the residual of `f t`. -/
  est : ℕ → (X → ℝ) → ℝ
  /-- The audited set updated at step `t`. -/
  set : ℕ → Set X
  /-- The test used at step `t`. -/
  test : ℕ → X → ℝ
  f_zero : f 0 = f₀
  est_accurate : ∀ t ≤ T, ∀ S ∈ auditSets f₀, ∀ c ∈ C,
    |est t (S.indicator c) - ∫ z, S.indicator c z.1 * (f t z.1 - (z.2.toNat : ℝ)) ∂D| ≤ α / 4
  set_mem : ∀ t < T, set t ∈ auditSets f₀
  test_eq : ∀ t < T, ∃ c ∈ C, test t = (set t).indicator c
  est_test : ∀ t < T, 3 * α / 4 ≤ est t (test t)
  f_succ : ∀ t < T, f (t + 1) = logOddsUpdate (α / 4) (test t) (set t) (f t)

/-- **Stopping condition of a run.** A run with `T` updates has stopped when every test `c ∈ C`
restricted to every audited set has estimated correlation with the residual of `f T` below
`3α/4`.

Source: [M. P. Kim, A. Ghorbani and J. Zou, *Multiaccuracy: Black-Box Post-Processing for
Fairness in Classification* (Algorithm 1, the return condition, with the threshold 3α/4 of
Appendix B.2)][kim2018multiaccuracy]. -/
def BoostRun.Stopped {D : Measure (X × Bool)} {C : Set (X → ℝ)} {α : ℝ} {f₀ : X → ℝ} {T : ℕ}
    (R : BoostRun D C α f₀ T) : Prop :=
  ∀ S ∈ auditSets f₀, ∀ c ∈ C, R.est T (S.indicator c) < 3 * α / 4

/-- **A stopped run returns a one-sided multiaccurate predictor.** If a run of Multiaccuracy Boost
with `T` updates has stopped, then its predictor `f T` is `(C, α)`-multiaccurate in the one-sided
sense.

Source: [M. P. Kim, A. Ghorbani and J. Zou, *Multiaccuracy: Black-Box Post-Processing for
Fairness in Classification* (Appendix B.2, the paragraph before Lemma 6)][kim2018multiaccuracy];
the proof here uses the audit on `X` and the `α/4`-accuracy of its estimates. -/
theorem BoostRun.isOneSidedMultiaccurate {D : Measure (X × Bool)} {C : Set (X → ℝ)} {α : ℝ}
    {f₀ : X → ℝ} {T : ℕ} (R : BoostRun D C α f₀ T) (hR : R.Stopped) :
    IsOneSidedMultiaccurate D C α (R.f T) := by
  intro c hc
  have huniv : (Set.univ : Set X) ∈ auditSets f₀ := Or.inl rfl
  have hacc := R.est_accurate T le_rfl Set.univ huniv c hc
  have hstop := hR Set.univ huniv c hc
  simp only [Set.indicator_univ] at hacc hstop
  have := (abs_le.1 hacc).1
  linarith

/-- **Two-sided multiaccuracy from auditing `C ∪ (-C)`.** Let `D` be a distribution on `X × Bool`,
`C` a class of tests, `α` a real number and `p` a predictor. If `p` is one-sided
`(C ∪ (-C), α)`-multiaccurate, then it is `α`-multiaccurate with respect to `C` in the two-sided
sense of `Cslib.MachineLearning.multiaccuracyPredicate`: `|E[c(x) (y - p(x))]| ≤ α` for every
`c ∈ C`.

Source: [M. P. Kim, A. Ghorbani and J. Zou, *Multiaccuracy: Black-Box Post-Processing for
Fairness in Classification* (§2.1, the remark after Definition (Multiaccuracy) on taking each
test and its negation)][kim2018multiaccuracy]; the statement is derived here. -/
theorem multiaccuracyPredicate_of_isOneSidedMultiaccurate (D : Measure (X × Bool))
    [IsProbabilityMeasure D] {C : Set (X → ℝ)} {α : ℝ} {p : X → ℝ}
    (h : IsOneSidedMultiaccurate D (C ∪ (fun c => -c) '' C) α p) :
    (multiaccuracyPredicate D).1 p C α := by
  intro c hc
  have h₁ := h c (Or.inl hc)
  have h₂ := h (-c) (Or.inr ⟨c, hc, rfl⟩)
  have e₁ : ∫ z, c z.1 * ((z.2.toNat : ℝ) - p z.1) ∂D =
      -∫ z, c z.1 * (p z.1 - (z.2.toNat : ℝ)) ∂D := by
    rw [← integral_neg]
    congr 1
    funext z
    ring
  have e₂ : ∫ z, (-c) z.1 * (p z.1 - (z.2.toNat : ℝ)) ∂D =
      ∫ z, c z.1 * ((z.2.toNat : ℝ) - p z.1) ∂D := by
    congr 1
    funext z
    simp only [Pi.neg_apply]
    ring
  rw [e₂] at h₂
  rw [abs_le]
  constructor <;> linarith

end Cslib.MachineLearning.MultiaccuracyBoost
