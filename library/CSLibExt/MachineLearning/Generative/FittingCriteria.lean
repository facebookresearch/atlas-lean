/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Classification.LogisticSVM
public import CSLibExt.MachineLearning.Discriminative.LogisticRegression
public import CSLibExt.MachineLearning.Generative.NaiveBayes
public import CSLibExt.MachineLearning.PACLearning.HalfspaceVCDim
public import CSLibExt.MachineLearning.PACLearning.NearestNeighbor
public import CSLibExt.MachineLearning.PACLearning.RiskERMBridge
public import MathlibExt.Probability.Statistics.Likelihood
public import Mathlib.Data.PNat.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Probability.Kernel.Disintegration.Basic
import CSLibExt.MachineLearning.PACLearning.UniformConvergenceERM

/-!
# Generative and discriminative fitting criteria

`IsGenerativeDiscriminativePair` compares joint and conditional fits on a labelled sample.
It uses normalized joint densities on measurable input and label spaces, measurable label
singletons, conditional probability kernels and a fixed threshold convention. Bernoulli naive
Bayes gives a joint likelihood example with Boolean labels and a positive number of bits.
For binary labels on the Boolean or closed unit cube of positive dimension, `IsDiscriminativeFit`
uses empirical 0-1 risk on a nonempty sample. A single negative example separates this
criterion from minimizing the logistic negative log-likelihood.

Source: ATLAS, *Generative and discriminative fitting criteria*, paragraphs 1–3. The page cites
A. Y. Ng and M. I. Jordan, *On Discriminative vs. Generative classifiers: A comparison of
logistic regression and naive Bayes*, Advances in Neural Information Processing Systems 14
(2001), §1, PDF pp. 1–2, and §2, PDF pp. 2–3, (3) and the two objectives (not read; unverified).
-/

@[expose] public section

namespace Cslib.MachineLearning

open MeasureTheory ProbabilityTheory PACLearning
open scoped InnerProductSpace

open scoped Classical in
/-- **Generative and discriminative fits.** For measurable input and label spaces, take a family
of joint densities or masses normalized against a common measure, label kernels indexed by the
same parameters, and a labelled sample. Require measurable label singletons and require each
kernel to be a probability kernel disintegrating the corresponding joint law. At inputs of zero
marginal mass the supplied kernel still gives the values used in the objectives.

The generative parameter maximizes the product of the joint densities. The discriminative
parameter either maximizes the product of the conditional masses of the observed labels or
minimizes the number of mistakes. For the latter, `decode` maps the set of labels whose
conditional probabilities strictly exceed their given real cutoffs to one label. For example,
cutoffs $1/2$ and decoding by membership of true give the strict binary half threshold.
Both optimizations range over the whole parameter type and allow ties. An empty sample gives
products one and mistake counts zero.

Source: ATLAS, *Generative and discriminative fitting criteria*, paragraph 1. -/
def IsGenerativeDiscriminativePair {X Y Θ : Type*} [mX : MeasurableSpace X]
    [mY : MeasurableSpace Y] {μ : Measure (X × Y)} (P : NormalizedDensityFamily (X × Y) Θ μ)
    (K : Θ → Kernel X Y) (cut : Y → ℝ) (decode : Set Y → Y) {m : ℕ}
    (S : LabeledSample X Y m) (gen dis : Θ) : Prop :=
  let predict := fun θ x => decode {y | cut y < (K θ x {y}).toReal}
  MeasurableSingletonClass Y ∧
    (∀ θ, IsMarkovKernel (K θ) ∧ (P.law θ).IsCondKernel (K θ)) ∧
    IsMaxOn (fun θ => P.iidLikelihood m θ S) Set.univ gen ∧
    (IsMaxOn (fun θ => ∏ i, K θ (S i).1 {(S i).2}) Set.univ dis ∨
      IsMinOn (fun θ => empiricalMiscount (predict θ) S) Set.univ dis)

namespace NaiveBayes.Params

/-- The joint family for Bernoulli naive Bayes with a positive number `n` of Boolean features
and Boolean labels. With respect to counting measure on feature-label pairs, each mass is the
class prior times the product of the class-conditional feature masses. -/
noncomputable def bernoulliJointFamily (n : ℕ+) :
    NormalizedDensityFamily ((Fin n → Bool) × Bool) (Params Bool (Fin n) fun _ => Bool)
      Measure.count where
  dens p z := ENNReal.ofReal (p.joint z.2 z.1)
  measurable _ := (measurable_of_countable _).aemeasurable
  normalized p := by
    rw [lintegral_count, tsum_fintype,
      ← ENNReal.ofReal_sum_of_nonneg (fun z _ => p.joint_nonneg z.2 z.1),
      Fintype.sum_prod_type_right, p.sum_joint, ENNReal.ofReal_one]

/-- For a sample of Boolean labels and a positive number `n` of Boolean features, the naive
Bayes frequency estimates maximize the joint likelihood over `bernoulliJointFamily`. They use
uniform feature distributions for absent classes and a uniform prior for an empty sample.
Derived here from `likelihood_le_mle`. -/
theorem isMaxOn_bernoulliJointFamily {n : ℕ+} {m : ℕ} (S : LabeledSample (Fin n → Bool) Bool m) :
    IsMaxOn (fun p => (bernoulliJointFamily n).iidLikelihood m p S) Set.univ
      (mle (fun i => (S i).2) (fun i => (S i).1)) := by
  have heq (p : Params Bool (Fin n) fun _ => Bool) :
      (bernoulliJointFamily n).iidLikelihood m p S =
        ENNReal.ofReal (likelihood (fun i => (S i).2) (fun i => (S i).1) p) :=
    (ENNReal.ofReal_prod_of_nonneg fun i _ => p.joint_nonneg (S i).2 (S i).1).symm
  rw [isMaxOn_univ_iff]
  intro p
  rw [heq, heq]
  exact ENNReal.ofReal_le_ofReal (likelihood_le_mle _ _ p)

end NaiveBayes.Params

namespace AffineClassification

/-- In positive dimension `n`, the Boolean cube if `binary` is true and the closed unit cube
otherwise, both as subsets of real Euclidean space.

Source: ATLAS, *Generative and discriminative fitting criteria*, paragraph 2. -/
def cube (binary : Bool) (n : ℕ+) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i, x i ∈ if binary then ({0, 1} : Set ℝ) else unitInterval}

/-- The restrictions of all strict affine halfspaces to the Boolean (`binary = true`) or
closed unit (`binary = false`) cube of positive dimension `n`. With arbitrary real weights and
intercept, a rule returns true exactly for positive scores, hence false at zero.

Source: ATLAS, *Generative and discriminative fitting criteria*, paragraph 2. -/
noncomputable def discriminativeClass (binary : Bool) (n : ℕ+) :
    ConceptClass (cube binary n) Bool :=
  (fun h => fun x : cube binary n => h x.val) '' halfspaceClass n

variable {binary : Bool} {n : ℕ+} {m : ℕ}

/-- The logistic probability of true at a point of the Boolean or closed unit cube in positive
dimension `n`. The first of the `n + 1` real coefficients is the intercept: the probability is
$1/(1+\exp(-w_0-\sum_i w_{i+1} x_i))$.

Source: ATLAS, *Generative and discriminative fitting criteria*, paragraph 2. -/
noncomputable def logisticProb (w : Fin (n.val + 1) → ℝ) (x : cube binary n) : unitInterval :=
  unitInterval.sigmoid (w ⬝ᵥ Matrix.vecCons 1 x.val.ofLp)

/-- At any point on the Boolean or closed unit cube of positive dimension, thresholding the
logistic probability of true strictly above one half tests whether the affine score is positive,
for any real coefficients `w` with intercept first. Derived here. -/
theorem threshold_logisticProb (w : Fin (n.val + 1) → ℝ) (x : cube binary n) :
    binaryBayesClassifier (logisticProb w) x =
      decide (0 < ⟪WithLp.toLp 2 (Matrix.vecTail w), x.val⟫_ℝ + w 0) := by
  simp only [binaryBayesClassifier, logisticProb, unitInterval.coe_sigmoid, one_div,
    ← Real.sigmoid_zero, Real.sigmoid_lt_iff, Matrix.dotProduct_cons, mul_one,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  rw [dotProduct_comm, add_comm]
  split <;> simp_all [Matrix.vecHead]

/-- A Boolean rule on the Boolean or closed unit cube of positive dimension is in the
discriminative class iff, for some real weights and intercept, it predicts true exactly when
the logistic probability of true exceeds one half. Derived here. -/
theorem mem_discriminativeClass_iff (h : cube binary n → Bool) :
    h ∈ discriminativeClass binary n ↔ ∃ w, h = binaryBayesClassifier (logisticProb w) := by
  constructor
  · rintro ⟨_, ⟨β, θ, rfl⟩, rfl⟩
    refine ⟨Matrix.vecCons θ β.ofLp, ?_⟩
    funext x
    rw [threshold_logisticProb]
    rfl
  · rintro ⟨w, rfl⟩
    exact ⟨_, ⟨WithLp.toLp 2 (Matrix.vecTail w), w 0, rfl⟩,
      funext fun x => (threshold_logisticProb w x).symm⟩

/-- For a nonempty Boolean-labelled sample on the Boolean or closed unit cube of positive
dimension, a **discriminative fit for the error comparison** is a strict affine halfspace rule
with minimum average 0-1 loss among all such rules on the sample. Ties are allowed.

Source: ATLAS, *Generative and discriminative fitting criteria*, paragraphs 2–3. -/
def IsDiscriminativeFit [hm : NeZero m] (S : LabeledSample (cube binary n) Bool m)
    (h : cube binary n → Bool) : Prop :=
  IsERM zeroOneLoss (discriminativeClass binary n) S h

/-- Every nonempty Boolean-labelled sample on the Boolean or closed unit cube of positive
dimension admits an affine empirical 0-1 risk minimizer. Derived from `exists_isERM_zeroOneLoss`. -/
theorem exists_isDiscriminativeFit [hm : NeZero m] (S : LabeledSample (cube binary n) Bool m) :
    ∃ h, IsDiscriminativeFit S h := by
  refine exists_isERM_zeroOneLoss (C := discriminativeClass binary n) ?_ S
  exact ⟨_, (mem_discriminativeClass_iff _).mpr ⟨0, rfl⟩⟩

/-- For a nonempty Boolean-labelled sample on the Boolean or closed unit cube of positive
dimension, the strict half threshold of the logistic model with real coefficients `w` (intercept
first) is a discriminative fit iff `w` minimizes the training mistake count after thresholding
over all real weights and intercepts. Derived here. -/
theorem isDiscriminativeFit_iff [hm : NeZero m] (S : LabeledSample (cube binary n) Bool m)
    (w : Fin (n.val + 1) → ℝ) :
    IsDiscriminativeFit S (binaryBayesClassifier (logisticProb w)) ↔
      IsMinOn (fun v => empiricalMiscount (binaryBayesClassifier (logisticProb v)) S)
        Set.univ w := by
  have hmem (v : Fin (n.val + 1) → ℝ) :
      binaryBayesClassifier (logisticProb v) ∈ discriminativeClass binary n :=
    (mem_discriminativeClass_iff _).mpr ⟨v, rfl⟩
  rw [IsDiscriminativeFit, IsERM, and_iff_right (hmem w), isMinOn_univ_iff]
  simp only [empiricalRisk_zeroOneLoss_eq_miscount_div,
    div_le_div_iff_of_pos_right (Nat.cast_pos.mpr (NeZero.pos m) : (0 : ℝ) < m), Nat.cast_le]
  constructor
  · exact fun h v => h _ (hmem v)
  · intro h f hf
    obtain ⟨v, rfl⟩ := (mem_discriminativeClass_iff _).mp hf
    exact h v

/-- The real design matrix of a Boolean-labelled sample on the Boolean or closed unit cube
of positive dimension. Row `i` is a one for the intercept followed by the coordinates of input
`i`. The sample may be empty. -/
noncomputable def design (S : LabeledSample (cube binary n) Bool m) :
    Matrix (Fin m) (Fin (n.val + 1)) ℝ :=
  Matrix.of fun i => Matrix.vecCons 1 (S i).1.val.ofLp

/-- For any Boolean-labelled sample on the Boolean or closed unit cube of positive dimension,
the real coefficients `w` (intercept first) maximize conditional logistic likelihood iff they
minimize logistic negative log-likelihood, both over all coefficients. For the empty sample every
vector qualifies. Derived here. -/
theorem isMaxOn_likelihood_iff (S : LabeledSample (cube binary n) Bool m)
    (w : Fin (n.val + 1) → ℝ) :
    IsMaxOn (LogisticRegression.likelihood (fun i => design S i) (fun i => (S i).2)) Set.univ w ↔
      IsMinOn (LogisticSVM.logisticNLL (design S) (fun i => LogisticRegression.ind (S i).2))
        Set.univ w := by
  have hpos (v : Fin (n.val + 1) → ℝ) :
      0 < LogisticRegression.likelihood (fun i => design S i) (fun i => (S i).2) v :=
    Finset.prod_pos fun i _ => LogisticRegression.bernoulliDist_sigmoid_pos _ _
  have heq (v : Fin (n.val + 1) → ℝ) :
      LogisticSVM.logisticNLL (design S) (fun i => LogisticRegression.ind (S i).2) v =
        -Real.log (LogisticRegression.likelihood (fun i => design S i) (fun i => (S i).2) v) := by
    rw [← LogisticRegression.risk_eq_neg_log_likelihood]
    unfold LogisticSVM.logisticNLL LogisticRegression.risk LogisticRegression.logLoss Matrix.mulVec
    exact Finset.sum_congr rfl fun i _ => by rw [dotProduct_comm]; rfl
  rw [isMaxOn_univ_iff, isMinOn_univ_iff]
  exact forall_congr' fun v => by
    rw [heq, heq, neg_le_neg_iff, Real.log_le_log_iff (hpos v) (hpos w)]

/-- **Error minimization need not minimize logistic loss.** At any point `x` of the Boolean or
closed unit cube of positive dimension, take the one-example sample labelled false. The all-zero
coefficients give a discriminative fit after strict half thresholding but do not minimize logistic
negative log-likelihood over the real coefficients, including the intercept. Derived here. -/
theorem zero_fit_not_logisticMin (x : cube binary n) :
    let S : LabeledSample (cube binary n) Bool 1 := fun _ => (x, false)
    IsDiscriminativeFit S (binaryBayesClassifier (logisticProb 0)) ∧
      ¬ IsMinOn (LogisticSVM.logisticNLL (design S) (fun i => LogisticRegression.ind (S i).2))
        Set.univ 0 := by
  intro S
  constructor
  · rw [isDiscriminativeFit_iff, isMinOn_univ_iff]
    intro v
    have hz : binaryBayesClassifier (logisticProb 0) x = false := by
      simp [binaryBayesClassifier, logisticProb, unitInterval.coe_sigmoid, Real.sigmoid_zero,
        one_div]
    simp [empiricalMiscount, S, hz]
  · rw [← isMaxOn_likelihood_iff, isMaxOn_univ_iff]
    intro h
    have hle := h (Matrix.vecCons (-1) 0)
    simp only [LogisticRegression.likelihood, Fin.prod_univ_one, S,
      LogisticRegression.bernoulliDist_weights, Bool.false_eq_true, ↓reduceIte,
      unitInterval.coe_sigmoid, sub_le_sub_iff_left, Real.sigmoid_le_iff] at hle
    norm_num [design, Matrix.vecHead] at hle

end AffineClassification

end Cslib.MachineLearning
