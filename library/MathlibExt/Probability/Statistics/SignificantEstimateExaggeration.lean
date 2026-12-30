/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.CDF
public import Mathlib.Probability.HasLaw
import MathlibExt.Probability.Causality.MissingData.GaussianSelection
import MathlibExt.Probability.Distributions.GaussianCdf
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # On average a significant estimate overstates the effect

When an A/B test reports a significant difference, how large is the true difference? For a true
effect $\delta > 0$, standard error $s > 0$ and level $z > 0$, let the estimate be
$\hat d = \delta + s U$ with $U$ standard normal, and call the result significant when
$|\hat d| \ge z s$, the two-sided $z$-test. Write $\lambda = \delta / s$, $\Phi$ for the standard
normal distribution function and $\varphi$ for its density. Given significance, the estimate has the
wrong sign with probability below $1/2$, and its absolute value has a mean larger than $\delta$ and
at least $z s$.

* `measureReal_significant`: for $s > 0$ and $z > 0$, the result is significant with probability
  $\Phi(\lambda - z) + \Phi(-\lambda - z)$, and significant with a negative estimate with
  probability $\Phi(-\lambda - z)$.
* `two_mul_measureReal_wrongSign_lt`: for $\delta > 0$, $s > 0$ and $z > 0$, twice the probability
  of a significant negative estimate is smaller than the probability of significance.
* `setIntegral_abs_significant`: for $s > 0$ and $z > 0$, the integral of $|\hat d|$ over the
  significant results is $s(\lambda(A - B) + \varphi(z - \lambda) + \varphi(z + \lambda))$, with
  $A = \Phi(\lambda - z)$ and $B = \Phi(-\lambda - z)$.
* `exaggeration`: for $\delta > 0$, $s > 0$ and $z > 0$, this integral is larger than $\delta$ times
  the probability of significance and at least $z s$ times it.

**Reading.** The ratio $R$ of the mean of $|\hat d|$ given significance to the true effect
$\delta > 0$, for standard error $s > 0$ and level $z > 0$, is larger than $1$ and at least
$z/\lambda$: on average a significant estimate overstates the effect, and the factor is large when
the true effect is small compared with the standard error.

## References

* A. Gelman and J. Carlin, *Beyond power calculations: assessing Type S (sign) and Type M
  (magnitude) errors*, Perspectives on Psychological Science 9 (2014).
* J. P. A. Ioannidis, *Why most discovered true associations are inflated*, Epidemiology 19 (2008).
* R. D. Gordon, *Values of Mills' ratio of area to bounding ordinate and of the normal probability
  integral for large values of the argument*, Annals of Mathematical Statistics 12 (1941).
-/

@[expose] public section

namespace MathlibExt.Probability.SignificantEstimate

open MeasureTheory ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {U : Ω → ℝ}

section Proofs

-- the standard normal law of `-V`
omit [IsProbabilityMeasure P] in
private lemma hasLaw_neg {V : Ω → ℝ} (hV : HasLaw V (gaussianReal 0 1) P) :
    HasLaw (fun ω => -V ω) (gaussianReal 0 1) P := by
  have h : HasLaw (fun x : ℝ => -x) (gaussianReal 0 1) (gaussianReal 0 1) :=
    ⟨measurable_neg.aemeasurable, by rw [gaussianReal_map_neg, neg_zero]⟩
  exact h.fun_comp hV

-- a standard normal variable is integrable
private lemma integrable_of_hasLaw {V : Ω → ℝ} (hV : HasLaw V (gaussianReal 0 1) P) :
    Integrable V P :=
  (hV.memLp (memLp_id_gaussianReal 1)).integrable le_rfl

-- the chance that a standard normal variable is at least `a`
private lemma measureReal_ge {V : Ω → ℝ} (hV : HasLaw V (gaussianReal 0 1) P) (a : ℝ) :
    P.real {ω | a ≤ V ω} = cdf (gaussianReal 0 1) (-a) := by
  have h := MathlibExt.Probability.Causality.MissingData.measureReal_selection_eq_cdf
    (c := -a) hV
  simpa only [neg_neg] using h

-- the standard normal density is even
private lemma pdf_neg (a : ℝ) : gaussianPDFReal 0 1 (-a) = gaussianPDFReal 0 1 a := by
  simp [gaussianPDFReal]

-- the first moment of a standard normal variable over the event that it is at least `a`
private lemma setIntegral_ge {V : Ω → ℝ} (hV : HasLaw V (gaussianReal 0 1) P)
    (hVm : Measurable V) (a : ℝ) :
    ∫ ω in {ω | a ≤ V ω}, V ω ∂P = gaussianPDFReal 0 1 a := by
  have h := MathlibExt.Probability.Causality.MissingData.integral_cond_selectionError_eq
    (c := -a) hV hVm
  simp only [neg_neg] at h
  have hpos : 0 < cdf (gaussianReal 0 1) (-a) := by
    have h1 := ProbabilityTheory.strictMono_cdf_gaussianReal 0 one_ne_zero
      (show -a - 1 < -a by linarith)
    have h2 := cdf_nonneg (gaussianReal 0 1) (-a - 1)
    linarith
  rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, ← measureReal_def,
    measureReal_ge hV, smul_eq_mul,
    MathlibExt.Probability.Causality.MissingData.inverseMillsRatio, pdf_neg] at h
  field_simp at h
  linarith

-- Mills' bound, from the first moment: `x P(V ≥ x) ≤ φ(x)`
private lemma mul_measureReal_ge_le {V : Ω → ℝ} (hV : HasLaw V (gaussianReal 0 1) P)
    (hVm : Measurable V) (x : ℝ) :
    x * P.real {ω | x ≤ V ω} ≤ gaussianPDFReal 0 1 x := by
  rw [← setIntegral_ge hV hVm x, mul_comm, ← smul_eq_mul, ← setIntegral_const]
  exact setIntegral_mono_on (integrableOn_const) (integrable_of_hasLaw hV).integrableOn
    (measurableSet_le measurable_const hVm) fun ω hω => hω

-- positivity of the standard normal distribution function
private lemma cdf_pos (x : ℝ) : 0 < cdf (gaussianReal 0 1) x := by
  have h1 := ProbabilityTheory.strictMono_cdf_gaussianReal 0 one_ne_zero
    (show x - 1 < x by linarith)
  have h2 := cdf_nonneg (gaussianReal 0 1) (x - 1)
  linarith

-- the density is larger closer to the origin
private lemma pdf_le_pdf {a b : ℝ} (h : a ^ 2 ≤ b ^ 2) :
    gaussianPDFReal 0 1 b ≤ gaussianPDFReal 0 1 a := by
  simp only [gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one]
  gcongr

-- the significant event splits into an upper and a lower part
omit [MeasurableSpace Ω] in
private lemma upper_iff {δ s z u : ℝ} (hs : 0 < s) : z - δ / s ≤ u ↔ z * s ≤ δ + s * u := by
  have key : (z - δ / s) * s = z * s - δ := by field_simp
  rw [← mul_le_mul_iff_of_pos_right hs, key]
  constructor <;> intro h <;> linarith

omit [MeasurableSpace Ω] in
private lemma lower_iff {δ s z u : ℝ} (hs : 0 < s) : z + δ / s ≤ -u ↔ z * s ≤ -(δ + s * u) := by
  have key : (z + δ / s) * s = z * s + δ := by field_simp
  rw [← mul_le_mul_iff_of_pos_right hs, key]
  constructor <;> intro h <;> linarith

omit [MeasurableSpace Ω] in
private lemma sig_eq {δ s z : ℝ} (hs : 0 < s) :
    {ω | z * s ≤ |δ + s * U ω|} = {ω | z - δ / s ≤ U ω} ∪ {ω | z + δ / s ≤ -U ω} := by
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_union, le_abs, upper_iff hs, lower_iff hs]

omit [MeasurableSpace Ω] in
private lemma wrong_eq {δ s z : ℝ} (hs : 0 < s) (hz : 0 < z) :
    {ω | z * s ≤ |δ + s * U ω| ∧ δ + s * U ω < 0} = {ω | z + δ / s ≤ -U ω} := by
  ext ω
  simp only [Set.mem_ofPred_eq, lower_iff hs]
  have hzs : 0 < z * s := mul_pos hz hs
  constructor
  · rintro ⟨h1, h2⟩
    rwa [abs_of_neg h2] at h1
  · intro h
    have h2 : δ + s * U ω < 0 := by linarith
    exact ⟨by rwa [abs_of_neg h2], h2⟩

omit [MeasurableSpace Ω] in
private lemma disjoint_parts {δ s z : ℝ} (hz : 0 < z) :
    Disjoint {ω | z - δ / s ≤ U ω} {ω | z + δ / s ≤ -U ω} := by
  rw [Set.disjoint_left]
  intro ω h1 h2
  simp only [Set.mem_ofPred_eq] at h1 h2
  linarith

end Proofs

/-- **For standard error $s > 0$ and level $z > 0$, a two-sided $z$-test on the estimate
$\delta + s U$ with $U$ standard normal is significant with probability
$\Phi(\lambda - z) + \Phi(-\lambda - z)$, and significant with a negative estimate with probability
$\Phi(-\lambda - z)$, where $\lambda = \delta / s$.** Let $U$ be a measurable random variable with
the standard normal law under a probability measure $P$, let $\delta$ be a real number, $s > 0$ and
$z > 0$, and let $\Phi$ be the standard normal distribution function. Then:

1. the probability that $z s \le |\delta + s U|$ is $\Phi(\delta/s - z) + \Phi(-\delta/s - z)$;
2. the probability that $z s \le |\delta + s U|$ and $\delta + s U < 0$ is $\Phi(-\delta/s - z)$.

Source: for $\delta > 0$, when a negative estimate has the wrong sign, the probabilities of
significance and of a significant estimate of the wrong sign are those of A. Gelman and J. Carlin,
*Beyond power calculations: assessing Type S (sign) and Type M (magnitude) errors*, Perspectives on
Psychological Science 9 (2014). Derived here: this form, for every real $\delta$, and its proof. -/
theorem measureReal_significant (hU : HasLaw U (gaussianReal 0 1) P) (hUm : Measurable U)
    {δ s z : ℝ} (hs : 0 < s) (hz : 0 < z) :
    P.real {ω | z * s ≤ |δ + s * U ω|} =
        cdf (gaussianReal 0 1) (δ / s - z) + cdf (gaussianReal 0 1) (-(δ / s) - z) ∧
      P.real {ω | z * s ≤ |δ + s * U ω| ∧ δ + s * U ω < 0} =
        cdf (gaussianReal 0 1) (-(δ / s) - z) := by
  have hA : MeasurableSet {ω | z - δ / s ≤ U ω} := measurableSet_le measurable_const hUm
  have hB : MeasurableSet {ω | z + δ / s ≤ -U ω} :=
    measurableSet_le measurable_const hUm.neg
  refine ⟨?_, ?_⟩
  · rw [sig_eq hs, measureReal_union (disjoint_parts hz) hB, measureReal_ge hU,
      measureReal_ge (hasLaw_neg hU)]
    congr 2 <;> ring
  · rw [wrong_eq hs hz, measureReal_ge (hasLaw_neg hU)]
    congr 1
    ring

/-- **For a true effect $\delta > 0$, standard error $s > 0$ and level $z > 0$, given significance
the estimate has the wrong sign with probability below $1/2$.** Let $U$ be a measurable random
variable with the standard normal law under a probability measure $P$, $\delta > 0$, $s > 0$ and
$z > 0$. Then twice the probability that $z s \le |\delta + s U|$ and $\delta + s U < 0$ is smaller
than the probability that $z s \le |\delta + s U|$.

Source: the probability of the wrong sign given significance is the Type S error of A. Gelman and J.
Carlin, *Beyond power calculations: assessing Type S (sign) and Type M (magnitude) errors*,
Perspectives on Psychological Science 9 (2014). Derived here: this bound and its proof. -/
theorem two_mul_measureReal_wrongSign_lt (hU : HasLaw U (gaussianReal 0 1) P)
    (hUm : Measurable U) {δ s z : ℝ} (hδ : 0 < δ) (hs : 0 < s) (hz : 0 < z) :
    2 * P.real {ω | z * s ≤ |δ + s * U ω| ∧ δ + s * U ω < 0} <
      P.real {ω | z * s ≤ |δ + s * U ω|} := by
  obtain ⟨h1, h2⟩ := measureReal_significant hU hUm (δ := δ) hs hz
  rw [h1, h2]
  have hlt := ProbabilityTheory.strictMono_cdf_gaussianReal 0 one_ne_zero
    (show -(δ / s) - z < δ / s - z by have := div_pos hδ hs; linarith)
  linarith

/-- **For standard error $s > 0$ and level $z > 0$, the integral of the absolute estimate
$|\delta + s U|$ over the significant results is
$s(\lambda(\Phi(\lambda - z) - \Phi(-\lambda - z)) + \varphi(z - \lambda) + \varphi(z + \lambda))$,
where $\lambda = \delta / s$.** Let $U$ be a measurable random variable with the standard normal law
under a probability measure $P$, let $\delta$ be a real number, $s > 0$ and $z > 0$, and let $\Phi$
and $\varphi$ be the standard normal distribution function and density. Then, with
$\lambda = \delta/s$, $A = \Phi(\lambda - z)$ and $B = \Phi(-\lambda - z)$, the integral of
$|\delta + s U|$ over the event $z s \le |\delta + s U|$ is
$s(\lambda(A - B) + \varphi(z - \lambda) + \varphi(z + \lambda))$. It is not yet a mean given
significance: that is this integral divided by the probability $A + B$ of the event.

Source: for $\delta \ne 0$, the mean of the absolute estimate given significance, divided by
$|\delta|$, is the ratio of the Type M error of A. Gelman and J. Carlin, *Beyond power calculations:
assessing Type S (sign) and Type M (magnitude) errors*, Perspectives on Psychological Science 9
(2014). The integral $\varphi(a)$ of a standard normal variable over the half-line $[a, \infty)$ is
the numerator of the inverse Mills ratio $\varphi(a)/\Phi(-a)$, the mean given that half-line, in
J. J. Heckman, *Sample selection bias as a specification error*, Econometrica 47 (1979). Derived
here: this form and its proof. -/
theorem setIntegral_abs_significant (hU : HasLaw U (gaussianReal 0 1) P) (hUm : Measurable U)
    {δ s z : ℝ} (hs : 0 < s) (hz : 0 < z) :
    ∫ ω in {ω | z * s ≤ |δ + s * U ω|}, |δ + s * U ω| ∂P =
      s * (δ / s * (cdf (gaussianReal 0 1) (δ / s - z) - cdf (gaussianReal 0 1) (-(δ / s) - z)) +
        gaussianPDFReal 0 1 (z - δ / s) + gaussianPDFReal 0 1 (z + δ / s)) := by
  have hA : MeasurableSet {ω | z - δ / s ≤ U ω} := measurableSet_le measurable_const hUm
  have hB : MeasurableSet {ω | z + δ / s ≤ -U ω} :=
    measurableSet_le measurable_const hUm.neg
  have hint : Integrable (fun ω => |δ + s * U ω|) P :=
    ((integrable_const δ).add ((integrable_of_hasLaw hU).const_mul s)).abs
  have hUi := integrable_of_hasLaw hU
  rw [sig_eq hs, setIntegral_union (disjoint_parts hz) hB hint.integrableOn hint.integrableOn]
  have e1 : ∫ ω in {ω | z - δ / s ≤ U ω}, |δ + s * U ω| ∂P =
      δ * cdf (gaussianReal 0 1) (δ / s - z) + s * gaussianPDFReal 0 1 (z - δ / s) := by
    rw [setIntegral_congr_fun hA (g := fun ω => δ + s * U ω) fun ω hω => by
      have := (upper_iff hs).1 hω
      exact abs_of_pos (by have := mul_pos hz hs; linarith)]
    rw [integral_add (integrableOn_const) (hUi.const_mul s).integrableOn, setIntegral_const,
      integral_const_mul, setIntegral_ge hU hUm, measureReal_ge hU, smul_eq_mul]
    rw [show -(z - δ / s) = δ / s - z by ring]
    ring
  have e2 : ∫ ω in {ω | z + δ / s ≤ -U ω}, |δ + s * U ω| ∂P =
      -(δ * cdf (gaussianReal 0 1) (-(δ / s) - z)) + s * gaussianPDFReal 0 1 (z + δ / s) := by
    rw [setIntegral_congr_fun hB (g := fun ω => -δ + s * (-U ω)) fun ω hω => by
      have := (lower_iff hs).1 hω
      rw [abs_of_neg (by have := mul_pos hz hs; linarith)]
      ring]
    have hni : Integrable (fun ω => s * -U ω) P := hUi.neg.const_mul s
    rw [integral_add (integrableOn_const) hni.integrableOn, setIntegral_const,
      integral_const_mul, setIntegral_ge (hasLaw_neg hU) hUm.neg,
      measureReal_ge (hasLaw_neg hU), smul_eq_mul]
    rw [show -(z + δ / s) = -(δ / s) - z by ring]
    ring
  rw [e1, e2]
  field_simp
  ring

/-- **For a true effect $\delta > 0$, standard error $s > 0$ and level $z > 0$, the mean of the
absolute estimate given significance is larger than $\delta$ and at least $z s$.** Both are stated
as inequalities between the integral of $|\delta + s U|$ over the significant results and $\delta$,
respectively $z s$, times the probability of significance. Let $U$ be a measurable random variable
with the standard normal law under a probability measure $P$, $\delta > 0$, $s > 0$ and $z > 0$, and
let $S$ be the event $z s \le |\delta + s U|$. Then:

1. $\delta$ times the probability of $S$ is smaller than the integral of $|\delta + s U|$ over $S$;
2. $z s$ times the probability of $S$ is at most the integral of $|\delta + s U|$ over $S$.

Source: the exaggeration ratio of significant estimates is the Type M error of A. Gelman and J.
Carlin, *Beyond power calculations: assessing Type S (sign) and Type M (magnitude) errors*,
Perspectives on Psychological Science 9 (2014); the phenomenon is the subject of J. P. A. Ioannidis,
*Why most discovered true associations are inflated*, Epidemiology 19 (2008). The first bound uses
Mills' bound $\Phi(-x) \le \varphi(x)/x$ for $x > 0$, which is in R. D. Gordon, *Values of Mills'
ratio of area to bounding ordinate and of the normal probability integral for large values of the
argument*, Annals of Mathematical Statistics 12 (1941). Derived here: these two bounds for all
positive $\delta$, $s$ and $z$, and their proofs. -/
theorem exaggeration (hU : HasLaw U (gaussianReal 0 1) P) (hUm : Measurable U)
    {δ s z : ℝ} (hδ : 0 < δ) (hs : 0 < s) (hz : 0 < z) :
    δ * P.real {ω | z * s ≤ |δ + s * U ω|} <
        ∫ ω in {ω | z * s ≤ |δ + s * U ω|}, |δ + s * U ω| ∂P ∧
      z * s * P.real {ω | z * s ≤ |δ + s * U ω|} ≤
        ∫ ω in {ω | z * s ≤ |δ + s * U ω|}, |δ + s * U ω| ∂P := by
  have hm : Measurable fun ω => |δ + s * U ω| := by fun_prop
  have hsig : MeasurableSet {ω | z * s ≤ |δ + s * U ω|} := measurableSet_le measurable_const hm
  have hint : Integrable (fun ω => |δ + s * U ω|) P :=
    ((integrable_const δ).add ((integrable_of_hasLaw hU).const_mul s)).abs
  refine ⟨?_, ?_⟩
  · rw [setIntegral_abs_significant hU hUm hs hz, (measureReal_significant hU hUm hs hz).1]
    have hM := mul_measureReal_ge_le (hasLaw_neg hU) hUm.neg (z + δ / s)
    rw [measureReal_ge (hasLaw_neg hU), show -(z + δ / s) = -(δ / s) - z by ring] at hM
    have hl : 0 < δ / s := div_pos hδ hs
    have hB := cdf_pos (-(δ / s) - z)
    have hφ2 := gaussianPDFReal_pos 0 1 (z + δ / s) one_ne_zero
    have hφ12 : gaussianPDFReal 0 1 (z + δ / s) ≤ gaussianPDFReal 0 1 (z - δ / s) :=
      pdf_le_pdf (by nlinarith)
    have hδs : δ = s * (δ / s) := by field_simp
    generalize δ / s = l at hM hl hB hφ2 hφ12 hδs ⊢
    subst hδs
    nlinarith [mul_le_mul_of_nonneg_left hM hs.le, mul_pos hs (mul_pos hz hB),
      mul_le_mul_of_nonneg_left hφ12 hs.le]
  · rw [mul_comm (z * s), ← smul_eq_mul, ← setIntegral_const]
    exact setIntegral_mono_on integrableOn_const hint.integrableOn hsig fun ω hω => hω

end MathlibExt.Probability.SignificantEstimate
