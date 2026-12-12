/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.GeneralizationBounds.FiniteClass
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

@[expose] public section

open MeasureTheory Filter

universe u

namespace CSLibExt.MachineLearning.UniversalLearning

/-- Binary misclassification loss. -/
def zeroOneLoss {X : Type*} (f : X → Bool) (z : X × Bool) : ℝ :=
  if f z.1 = z.2 then 0 else 1

/-- Prediction error, using the expected-risk definition with binary loss. -/
noncomputable def predictionError {X : Type*} [MeasurableSpace X]
    (P : ProbabilityMeasure (X × Bool)) (f : X → Bool) : ℝ :=
  GeneralizationBounds.risk zeroOneLoss (P : Measure (X × Bool)) f

/-- Realizability is zero infimum error, with the empty infimum equal to infinity. -/
def IsRealizable {X : Type*} [MeasurableSpace X] (H : Set (X → Bool))
    (P : ProbabilityMeasure (X × Bool)) : Prop :=
  (⨅ f : H, ENNReal.ofReal (predictionError P f.val)) = 0

/-- Measurability for the completion of every finite measure on the domain. -/
def UniversallyMeasurable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (f : A → B) : Prop :=
  ∀ μ : Measure A, IsFiniteMeasure μ → NullMeasurable f μ

/-- A sequence of deterministic binary prediction maps. -/
abbrev LearningRule (X : Type*) :=
  (n : ℕ) → ((Fin n → X × Bool) × X) → Bool

/-- A learner has a universally measurable joint sample-and-test prediction map at each size. -/
def IsLearner {X : Type*} [MeasurableSpace X] (A : LearningRule X) : Prop :=
  ∀ n, UniversallyMeasurable (A n)

/-- Expected prediction error under the finite product law of an i.i.d. training sample. -/
noncomputable def learningCurve {X : Type*} [MeasurableSpace X]
    (A : LearningRule X) (P : ProbabilityMeasure (X × Bool)) (n : ℕ) : ℝ :=
  GeneralizationBounds.risk
    (fun B s => predictionError P (fun x => B n (s, x)))
    (Measure.pi (fun _ : Fin n => (P : Measure (X × Bool)))) A

/-- A natural-indexed rate taking values in `[0,1]` and tending to zero. -/
abbrev Rate :=
  {R : ℕ → ℝ // (∀ n, R n ∈ Set.Icc 0 1) ∧ Tendsto R atTop (nhds 0)}

/-- Real rescaling uses `R(max 1 ⌈cn⌉₊)`, so rate index zero is never read. -/
noncomputable def scaledRate (R : Rate) (c : ℝ) (n : ℕ) : ℝ :=
  R.val (max 1 ⌈c * n⌉₊)

-- The four notions of universal learning rates for a concept class: learnability at a rate, the
-- matching lower bound, the optimal universal rate and arbitrarily slow rates. The record
-- constrains nothing; `universalRates` defines its entries. It is left without a docstring on
-- purpose, so that `universalRates` is the one documented definition of the notions.
@[nolint docBlame]
structure UniversalRateNotions where
  /-- `learnableAtRate R`: the class is learnable at the rate `R`. -/
  learnableAtRate : Rate → Prop
  /-- `notLearnableFasterThan R`: the class is not learnable faster than the rate `R`. -/
  notLearnableFasterThan : Rate → Prop
  /-- `optimalUniversalRate R`: the rate `R` is the optimal universal rate of the class. -/
  optimalUniversalRate : Rate → Prop
  /-- `requiresArbitrarilySlowRates`: the class requires arbitrarily slow rates. -/
  requiresArbitrarilySlowRates : Prop

/-- **Realizable distributions, learning curves and universal rates.** Let $X$ be a Polish space
with its Borel $\sigma$-algebra and $H$ a set of maps $X \to \{0, 1\}$ that is measurable: there
are a Polish space $\Theta$ and a Borel map $h \colon \Theta \times X \to \{0, 1\}$ with
$H = \{h(\theta, \cdot) : \theta \in \Theta\}$. For a probability distribution $P$ on
$X \times \{0, 1\}$ and a map $f \colon X \to \{0, 1\}$, let
$\mathrm{er}_P(f) = P\{(x, y) : f(x) \ne y\}$; the distribution $P$ is realizable by $H$ when
$\inf_{f \in H} \mathrm{er}_P(f) = 0$, an infimum over no map being $+\infty$. A learner is a
sequence of universally measurable maps $H_n \colon (X \times \{0, 1\})^n \times X \to \{0, 1\}$.
On an i.i.d. sample $(X_1, Y_1), \dots, (X_n, Y_n)$ from $P$ it outputs the map
$\hat h_n(x) = H_n((X_1, Y_1), \dots, (X_n, Y_n), x)$, and its learning curve on $P$ is
$n \mapsto \mathbb{E}[\mathrm{er}_P(\hat h_n)]$, the expectation being over the sample. A rate
function is a map $R \colon \mathbb{N} \to [0, 1]$ with $R(n) \to 0$, and for real $c > 0$ and an
integer $n \ge 1$, $R(cn)$ stands for $R(\max(1, \lceil cn \rceil))$. Then:

- $H$ is learnable at rate $R$ when some learner has, for every realizable $P$, constants
  $C, c > 0$ with $\mathbb{E}[\mathrm{er}_P(\hat h_n)] \le C R(cn)$ for every $n \ge 1$;
- $H$ is not learnable faster than $R$ when for every learner there are a realizable $P$ and
  constants $C, c > 0$ with $\mathbb{E}[\mathrm{er}_P(\hat h_n)] \ge C R(cn)$ for infinitely many
  $n$;
- $R$ is the optimal universal rate of $H$ when $H$ is learnable at rate $R$ and not learnable
  faster than $R$;
- $H$ requires arbitrarily slow rates when $H$ is not learnable faster than any rate function.

The constants may depend on $P$. Learners are deterministic, and their outputs need not lie in
$H$. The four notions do not use that $X$ is Polish or that $H$ is measurable, which belong to the
setting of the definition. As $H$ is measurable, each $f \in H$ is Borel, so the set
$\{(x, y) : f(x) \ne y\}$ is measurable and $\mathrm{er}_P(f)$ is its probability.

Source: introduced here, for the universal rates of O. Bousquet, S. Hanneke, S. Moran,
R. van Handel and A. Yehudayoff, *A theory of universal learning*, arXiv:2011.04483v1 (2020)
(the version read), Definition 1.4 (pp. 4–5), with realizable distributions and learning
algorithms on p. 4 and measurable classes in Definition 3.3 (p. 17), which are stated there with
$R(cn)$ for a real $c > 0$, with the upper bound for all $n$, and with the third notion called
learnability with optimal rate $R$. -/
noncomputable def universalRates {X : Type u} [TopologicalSpace X] [MeasurableSpace X]
    [_hX : PolishSpace X] [_hXB : BorelSpace X] (H : Set (X → Bool))
    (_hH : ∃ (Θ : Type u) (_ : TopologicalSpace Θ) (_ : PolishSpace Θ) (_ : MeasurableSpace Θ)
      (_ : BorelSpace Θ) (h : Θ × X → Bool), Measurable h ∧
        H = Set.range fun θ x => h (θ, x)) :
    UniversalRateNotions :=
  let learnable (R : Rate) : Prop :=
    ∃ A : LearningRule X, IsLearner A ∧ ∀ P : ProbabilityMeasure (X × Bool), IsRealizable H P →
      ∃ C : ℝ, 0 < C ∧ ∃ c : ℝ, 0 < c ∧
        ∀ n : ℕ, 0 < n → learningCurve A P n ≤ C * scaledRate R c n
  let notFaster (R : Rate) : Prop :=
    ∀ A : LearningRule X, IsLearner A → ∃ P : ProbabilityMeasure (X × Bool), IsRealizable H P ∧
      ∃ C : ℝ, 0 < C ∧ ∃ c : ℝ, 0 < c ∧
        ∃ᶠ n in atTop, C * scaledRate R c n ≤ learningCurve A P n
  { learnableAtRate := learnable
    notLearnableFasterThan := notFaster
    optimalUniversalRate := fun R => learnable R ∧ notFaster R
    requiresArbitrarilySlowRates := ∀ R, notFaster R }

end CSLibExt.MachineLearning.UniversalLearning
