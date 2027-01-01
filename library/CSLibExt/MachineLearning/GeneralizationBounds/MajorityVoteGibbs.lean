/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.FiniteProbability
import Mathlib.Tactic

/-!
# The majority vote errs at most twice as often as the Gibbs classifier

For laws on finitely many Boolean-labeled inputs and finitely many Boolean classifiers, the weighted
majority vote, with ties counted as errors, errs at most twice as often as the Gibbs classifier,
which draws one classifier by the weights; the factor $2$ is attained. When the Gibbs risk $R_G$ is
below $1/2$, the risk of the vote is also at most $1 - (1 - 2R_G)^2/(1 - 2d)$, the C-bound, where
$d$ is the expected disagreement of two independent classifiers. With the margin $M$ of the vote,
$R_G = (1 - E M)/2$ and $d = (1 - E M^2)/2$. So a bound on the Gibbs risk, such as a PAC-Bayes
bound, gives a bound on the risk of the majority vote.

* `margin`, `gibbsRisk`, `mvRisk`, `disagreement`: the margin, the Gibbs risk, the risk of the vote
  and the disagreement.
* `gibbsRisk_eq_and_disagreement_eq`: the Gibbs risk and the disagreement through the margin, for
  real weights of sum $1$.
* `mvRisk_le_two_mul_gibbsRisk`, `mvRisk_eq_two_mul_gibbsRisk`: the factor $2$, and an example
  where it is attained.
* `mvRisk_le_cBound`: the C-bound, for a law on the inputs and real weights of sum $1$ on the
  classifiers.

**Reading.** With one input and three classifiers of weight $1/3$, two of them right, the Gibbs risk
is $1/3$ and the disagreement $4/9$, so the C-bound is $0$, the risk of the vote, while twice the
Gibbs risk is $2/3$; with two classifiers of weight $1/2$ that disagree, the vote has the risk $1$,
twice the Gibbs risk $1/2$ (tests).

## References

* J. Langford and J. Shawe-Taylor, *PAC-Bayes & margins*, Advances in Neural Information Processing
  Systems 15 (2003).
* A. Lacasse, F. Laviolette, M. Marchand, P. Germain and N. Usunier, *PAC-Bayes bounds for the risk
  of the majority vote and the variance of the Gibbs classifier*, Advances in Neural Information
  Processing Systems 19 (2007).
* P. Germain, A. Lacasse, F. Laviolette, M. Marchand and J.-F. Roy, *Risk bounds for the majority
  vote: from a PAC-Bayesian analysis to a learning algorithm*, Journal of Machine Learning Research
  16 (2015), 787–860.
-/

@[expose] public section

namespace Cslib.MachineLearning.MajorityVoteGibbs

open MathlibExt.Probability.FiniteProbability

variable {X H : Type*} [Fintype X] [Fintype H]

/-- **Margin of a weighted vote.** For a finite set of inputs with labels $y(x)$, finitely many
classifiers $c_h$ with weights $\rho(h)$, all with values in the Booleans, the margin at the input
$x$ is $M(x) = \sum_h \rho(h) s_h(x)$, where $s_h(x)$ is $1$ when $c_h(x) = y(x)$ and $-1$
otherwise.

Source: in substance, the margin of A. Lacasse, F. Laviolette, M. Marchand, P. Germain and N.
Usunier, *PAC-Bayes bounds for the risk of the majority vote and the variance of the Gibbs
classifier*, Advances in Neural Information Processing Systems 19 (2007). -/
noncomputable def margin (ρ : H → ℝ) (y : X → Bool) (c : H → X → Bool) (x : X) : ℝ :=
  ∑ h, ρ h * if c h x = y x then 1 else -1

/-- **Gibbs risk.** For a finite set of inputs with weights $P(x)$ and labels $y(x)$, and finitely
many classifiers $c_h$ with weights $\rho(h)$, all with values in the Booleans, the sum
$R_G = \sum_x P(x) \sum_h \rho(h) [c_h(x) \ne y(x)]$: for laws $P$ and $\rho$, the error of a
classifier drawn by $\rho$ on an input drawn by $P$.

Source: in substance, the Gibbs risk of A. Lacasse, F. Laviolette, M. Marchand, P. Germain and N.
Usunier, *PAC-Bayes bounds for the risk of the majority vote and the variance of the Gibbs
classifier*, Advances in Neural Information Processing Systems 19 (2007). -/
noncomputable def gibbsRisk (P : X → ℝ) (ρ : H → ℝ) (y : X → Bool) (c : H → X → Bool) : ℝ :=
  expectation P fun x => ∑ h, ρ h * if c h x = y x then 0 else 1

/-- **Risk of the weighted majority vote, ties counted as errors.** For a finite set of inputs with
weights $P(x)$ and labels $y(x)$, and finitely many classifiers $c_h$ with weights $\rho(h)$, all
with values in the Booleans, the sum $R_{MV} = \sum_x P(x) [M(x) \le 0]$, with $M$ the margin: the
vote decides the label of larger weight and errs where the margin is at most $0$, so ties count as
errors.

Source: in substance, the risk of the majority vote of A. Lacasse, F. Laviolette, M. Marchand, P.
Germain and N. Usunier, *PAC-Bayes bounds for the risk of the majority vote and the variance of the
Gibbs classifier*, Advances in Neural Information Processing Systems 19 (2007). -/
noncomputable def mvRisk (P : X → ℝ) (ρ : H → ℝ) (y : X → Bool) (c : H → X → Bool) : ℝ :=
  expectation P fun x => if margin ρ y c x ≤ 0 then 1 else 0

/-- **Expected disagreement of two classifiers.** For a finite set of inputs with weights $P(x)$ and
finitely many classifiers $c_h$ with weights $\rho(h)$, with values in the Booleans, the sum
$d = \sum_x P(x) \sum_{h, h'} \rho(h) \rho(h') [c_h(x) \ne c_{h'}(x)]$: for laws $P$ and $\rho$, the
probability that two independent classifiers drawn by $\rho$ disagree on an input drawn by $P$.

Source: in substance, the disagreement of A. Lacasse, F. Laviolette, M. Marchand, P. Germain and N.
Usunier, *PAC-Bayes bounds for the risk of the majority vote and the variance of the Gibbs
classifier*, Advances in Neural Information Processing Systems 19 (2007). -/
noncomputable def disagreement (P : X → ℝ) (ρ : H → ℝ) (c : H → X → Bool) : ℝ :=
  expectation P fun x => ∑ h, ∑ h', ρ h * ρ h' * if c h x = c h' x then 0 else 1

-- The error indicator is half of one minus the unweighted correctness sign.
private lemma ite_err (b b' : Bool) :
    (if b = b' then (0 : ℝ) else 1) = (1 - if b = b' then 1 else -1) / 2 := by
  split_ifs <;> norm_num

-- Two Boolean classifiers disagree exactly when their correctness signs differ.
private lemma ite_dis (a b y : Bool) :
    (if a = b then (0 : ℝ) else 1) =
      (1 - (if a = y then 1 else -1) * (if b = y then 1 else -1)) / 2 := by
  cases a <;> cases b <;> cases y <;> norm_num

omit [Fintype X] in
-- The Gibbs error at `x` is `(1 - M(x))/2`.
private lemma gibbs_point {ρ : H → ℝ} (hρ1 : ∑ h, ρ h = 1) (y : X → Bool) (c : H → X → Bool)
    (x : X) : ∑ h, ρ h * (if c h x = y x then 0 else 1) = (1 - margin ρ y c x) / 2 := by
  simp only [ite_err, mul_div_assoc', mul_sub, mul_one, ← Finset.sum_div]
  rw [Finset.sum_sub_distrib, hρ1, margin]

omit [Fintype X] in
-- The disagreement at `x` is `(1 - M(x)²)/2`.
private lemma dis_point {ρ : H → ℝ} (hρ1 : ∑ h, ρ h = 1) (y : X → Bool) (c : H → X → Bool)
    (x : X) : ∑ h, ∑ h', ρ h * ρ h' * (if c h x = c h' x then 0 else 1) =
      (1 - margin ρ y c x ^ 2) / 2 := by
  have hsq : margin ρ y c x ^ 2 = ∑ h, ∑ h', ρ h * ρ h' *
      ((if c h x = y x then 1 else -1) * (if c h' x = y x then 1 else -1)) := by
    rw [margin, sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun h' _ => by ring
  have h1 : ∑ h, ∑ h', ρ h * ρ h' = 1 := by
    simp [← Finset.mul_sum, hρ1]
  simp only [ite_dis _ _ (y x)]
  rw [hsq]
  have : ∀ h h', ρ h * ρ h' * ((1 - (if c h x = y x then (1 : ℝ) else -1) *
      (if c h' x = y x then 1 else -1)) / 2) = (ρ h * ρ h' - ρ h * ρ h' *
      ((if c h x = y x then 1 else -1) * (if c h' x = y x then 1 else -1))) / 2 :=
    fun h h' => by ring
  simp only [this, ← Finset.sum_div, Finset.sum_sub_distrib, h1]

-- The expectation of `(1 - f)/2` under a law is `(1 - E f)/2`.
private lemma expectation_half {P : X → ℝ} (hP1 : ∑ x, P x = 1) (f : X → ℝ) :
    expectation P (fun x => (1 - f x) / 2) = (1 - expectation P f) / 2 := by
  simp only [expectation, mul_div_assoc', mul_sub, mul_one, ← Finset.sum_div,
    Finset.sum_sub_distrib, hP1]

/-- **The weighted error and the weighted disagreement of the classifiers through the margin.** For
real weights $P$ of sum $1$ on a finite set of labeled inputs and real weights $\rho$ of sum $1$ on
finitely many classifiers with values in the Booleans, $R_G = (1 - E M)/2$ and
$d = (1 - E M^2)/2$, where $M$ is the margin and $E$ the sum weighted by $P$. When $P$ and $\rho$
are laws, $R_G$ is the Gibbs risk, $d$ the expected disagreement of two independent classifiers and
$E$ the expectation.

Source: in substance, A. Lacasse, F. Laviolette, M. Marchand, P. Germain and N. Usunier, *PAC-Bayes
bounds for the risk of the majority vote and the variance of the Gibbs classifier*, Advances in
Neural Information Processing Systems 19 (2007). -/
theorem gibbsRisk_eq_and_disagreement_eq {P : X → ℝ} (hP1 : ∑ x, P x = 1) {ρ : H → ℝ}
    (hρ1 : ∑ h, ρ h = 1) (y : X → Bool) (c : H → X → Bool) :
    gibbsRisk P ρ y c = (1 - expectation P (margin ρ y c)) / 2 ∧
      disagreement P ρ c = (1 - expectation P fun x => margin ρ y c x ^ 2) / 2 := by
  constructor
  · rw [gibbsRisk, ← expectation_half hP1]
    simp only [gibbs_point hρ1]
  · rw [disagreement, ← expectation_half hP1]
    simp only [dis_point hρ1 y]

omit [Fintype X] in
-- The margin is at most `1`.
private lemma margin_le_one {ρ : H → ℝ} (hρ : ∀ h, 0 ≤ ρ h) (hρ1 : ∑ h, ρ h = 1)
    (y : X → Bool) (c : H → X → Bool) (x : X) : margin ρ y c x ≤ 1 := by
  rw [margin, ← hρ1]
  refine Finset.sum_le_sum fun h _ => ?_
  have := hρ h
  split_ifs <;> nlinarith

/-- **For nonnegative weights on the inputs and a law on the classifiers, the weighted error of the
majority vote is at most twice that of the Gibbs classifier.** For nonnegative weights $P$ on a
finite set of labeled inputs and a law $\rho$ on finitely many classifiers with values in the
Booleans, the weighted error of the majority vote, ties counted as errors, satisfies
$R_{MV} \le 2 R_G$. When $P$ is a law, $R_{MV}$ is the risk of the vote and $R_G$ the Gibbs risk.

Source: in substance, J. Langford and J. Shawe-Taylor, *PAC-Bayes & margins*, Advances in Neural
Information Processing Systems 15 (2003). -/
theorem mvRisk_le_two_mul_gibbsRisk {P : X → ℝ} (hP : ∀ x, 0 ≤ P x) {ρ : H → ℝ}
    (hρ : ∀ h, 0 ≤ ρ h) (hρ1 : ∑ h, ρ h = 1) (y : X → Bool) (c : H → X → Bool) :
    mvRisk P ρ y c ≤ 2 * gibbsRisk P ρ y c := by
  rw [mvRisk, gibbsRisk, expectation, expectation, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [gibbs_point hρ1]
  have := margin_le_one hρ hρ1 y c x
  have := hP x
  split_ifs <;> nlinarith

/-- **The C-bound, for a law on the inputs and real weights of sum $1$ on the classifiers whose
weighted error is below $1/2$.** For a law $P$ on a finite set of labeled inputs and real weights
$\rho$ of sum $1$ on finitely many classifiers with values in the Booleans, if their weighted error
$R_G$ is below $1/2$, then the risk of the weighted majority vote, ties counted as errors, satisfies

$$R_{MV} \le 1 - \frac{(1 - 2 R_G)^2}{1 - 2 d},$$

where $d$ is the weighted disagreement of the classifiers. When $\rho$ is a law, $R_G$ is the Gibbs
risk and $d$ the expected disagreement of two independent classifiers.

Source: in substance, A. Lacasse, F. Laviolette, M. Marchand, P. Germain and N. Usunier, *PAC-Bayes
bounds for the risk of the majority vote and the variance of the Gibbs classifier*, Advances in
Neural Information Processing Systems 19 (2007), and P. Germain, A. Lacasse, F. Laviolette, M.
Marchand and J.-F. Roy, *Risk bounds for the majority vote: from a PAC-Bayesian analysis to a
learning algorithm*, Journal of Machine Learning Research 16 (2015), 787–860, for the form with the
disagreement. -/
theorem mvRisk_le_cBound {P : X → ℝ} (hP : ∀ x, 0 ≤ P x) (hP1 : ∑ x, P x = 1) {ρ : H → ℝ}
    (hρ1 : ∑ h, ρ h = 1) (y : X → Bool) (c : H → X → Bool)
    (hG : gibbsRisk P ρ y c < 1 / 2) :
    mvRisk P ρ y c ≤
      1 - (1 - 2 * gibbsRisk P ρ y c) ^ 2 / (1 - 2 * disagreement P ρ c) := by
  obtain ⟨hg, hd⟩ := gibbsRisk_eq_and_disagreement_eq hP1 hρ1 y c
  set M := margin ρ y c with hM
  set μ := expectation P M with hμ
  set ν := expectation P (fun x => M x ^ 2) with hν
  have hμ0 : 0 < μ := by linarith
  have hμν : μ ^ 2 ≤ ν := by
    -- the variance of the margin is nonnegative
    have h0 : 0 ≤ ∑ x, P x * (M x - μ) ^ 2 :=
      Finset.sum_nonneg fun x _ => mul_nonneg (hP x) (sq_nonneg _)
    have hx : ∀ x, P x * (M x - μ) ^ 2 = P x * M x ^ 2 - 2 * μ * (P x * M x) + μ ^ 2 * P x :=
      fun x => by ring
    have : ∑ x, P x * (M x - μ) ^ 2 = ν - 2 * μ * μ + μ ^ 2 * ∑ x, P x := by
      simp only [hx, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rfl
    rw [this, hP1] at h0
    linarith
  have hν0 : 0 < ν := lt_of_lt_of_le (by positivity) hμν
  have h1 : 1 - 2 * gibbsRisk P ρ y c = μ := by rw [hg]; ring
  have h2 : 1 - 2 * disagreement P ρ c = ν := by rw [hd]; ring
  rw [h1, h2]
  -- the indicator of `M ≤ 0` is at most `(t - M)²/t²` for `t = ν/μ`
  set t := ν / μ with ht
  have ht0 : 0 < t := div_pos hν0 hμ0
  have hpt : ∀ x, (if M x ≤ 0 then (1 : ℝ) else 0) ≤ (t - M x) ^ 2 / t ^ 2 := by
    intro x
    split_ifs with hx
    · rw [le_div_iff₀ (by positivity), one_mul]
      nlinarith
    · positivity
  have hsum : expectation P (fun x => (t - M x) ^ 2 / t ^ 2) =
      (t ^ 2 - 2 * t * μ + ν) / t ^ 2 := by
    simp only [expectation, hν, hμ, mul_div_assoc', ← Finset.sum_div]
    congr 1
    have : ∀ x, P x * (t - M x) ^ 2 = t ^ 2 * P x - 2 * t * (P x * M x) + P x * M x ^ 2 :=
      fun x => by ring
    simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hP1]
    ring
  calc mvRisk P ρ y c ≤ expectation P (fun x => (t - M x) ^ 2 / t ^ 2) :=
        Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hpt x) (hP x)
    _ = 1 - μ ^ 2 / ν := by
        rw [hsum, ht]
        field_simp
        ring

/-- **The factor 2 is attained.** With one input of weight $1$ and label true, and two classifiers
of weight $1/2$, one answering true and one false, the Gibbs risk is $1/2$ and the majority vote,
whose tie counts as an error, has the risk $1$, twice the Gibbs risk.

Source: derived here. -/
theorem mvRisk_eq_two_mul_gibbsRisk :
    mvRisk (fun _ : Unit => 1) (fun _ : Bool => 1 / 2) (fun _ => true) (fun h _ => h) =
        2 * gibbsRisk (fun _ : Unit => 1) (fun _ : Bool => 1 / 2) (fun _ => true)
          (fun h _ => h) ∧
      gibbsRisk (fun _ : Unit => 1) (fun _ : Bool => 1 / 2) (fun _ => true) (fun h _ => h) =
        1 / 2 := by
  constructor <;> norm_num [mvRisk, gibbsRisk, margin, expectation]

end Cslib.MachineLearning.MajorityVoteGibbs
