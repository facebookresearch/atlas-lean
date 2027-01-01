/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Process.PoissonPointProcess
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Likelihood on finite Poisson point configurations

The observation is a counting measure, not a point count or an ordered list. Multiplicity
matters, and a point where the new intensity has zero density gives likelihood zero.
We work on arbitrary measurable spaces with finite intensities, including zero intensity.
-/

noncomputable section

namespace MathlibExt.Probability.PoissonPointProcess

open MeasureTheory Set Real Finset
open scoped ENNReal NNReal Nat

variable {E : Type*} [MeasurableSpace E]

private abbrev posLog (f : E → ℝ≥0) (x : E) := ENNReal.ofReal (log (f x))
private abbrev negLog (f : E → ℝ≥0) (x : E) := ENNReal.ofReal (-log (f x))
private def logSum (f : E → ℝ≥0) (η : Measure E) : ℝ :=
  (∫⁻ x, posLog f x ∂η).toReal - (∫⁻ x, negLog f x ∂η).toReal

/-- **Likelihood of an unordered finite configuration.** For finite intensities $\lambda=f\mu$ and
measurable finite-valued $f\ge0$, the likelihood is zero if the observed counting measure
charges $\{f=0\}$. Otherwise it is $\exp(\mu(E)-\lambda(E)+\int\log f\,d\eta)$. On finite
counting measures the two log parts are finite (with the real logarithm set to zero at zero).
The formula on other measures is a measurable extension, not a claim about observations.

Source: L. Leskelä, *Information divergences and likelihood ratios of Poisson processes and
point patterns*,
[§4.1, Theorem 4.1, (4.1)–(4.2), pp. 10–11](https://arxiv.org/pdf/2404.00294v2#page=10).
Classical sources cited there include A. F. Karr, *Point Processes and Their Statistical
Inference*, 2nd ed., 1991, and R.-D. Reiss, *A Course on Point Processes*, 1993. -/
@[expose] public def likelihood (μ ν : Measure E) (f : E → ℝ≥0) (η : Measure E) : ℝ≥0∞ :=
  if η {x | f x = 0} = 0 then ENNReal.ofReal (exp (μ.real univ - ν.real univ +
    ((∫⁻ x, ENNReal.ofReal (log (f x)) ∂η).toReal -
      (∫⁻ x, ENNReal.ofReal (-log (f x)) ∂η).toReal))) else 0

private lemma zeroMeas {f : E → ℝ≥0} (hf : Measurable f) : MeasurableSet {x | f x = 0} :=
  hf (measurableSet_singleton 0)

private lemma measurable_logSum {f : E → ℝ≥0} (hf : Measurable f) : Measurable (logSum f) := by
  have hh := Real.measurable_log.comp hf.coe_nnreal_real
  exact (Measure.measurable_lintegral hh.ennreal_ofReal).ennreal_toReal.sub
    (Measure.measurable_lintegral hh.neg.ennreal_ofReal).ennreal_toReal

private lemma mLik (μ ν : Measure E) {f : E → ℝ≥0} (hf : Measurable f) :
    Measurable (likelihood μ ν f) := by
  unfold likelihood
  refine Measurable.ite ((Measure.measurable_coe (zeroMeas hf)) (measurableSet_singleton 0))
    ?_ measurable_const
  exact (Real.measurable_exp.comp (measurable_const.add (measurable_logSum hf))).ennreal_ofReal

private lemma tuple_log {n : ℕ} {f : E → ℝ≥0} (hf : Measurable f) (x : Fin n → E) :
    logSum f (countingMeasure x) = ∑ i, log (f (x i)) := by
  have hh := Real.measurable_log.comp hf.coe_nnreal_real
  rw [logSum, lintegral_countingMeasure x (f := posLog f) hh.ennreal_ofReal,
    lintegral_countingMeasure x (f := negLog f) hh.neg.ennreal_ofReal,
    ENNReal.toReal_sum (fun _ _ ↦ ENNReal.ofReal_ne_top),
    ENNReal.toReal_sum (fun _ _ ↦ ENNReal.ofReal_ne_top), ← sum_sub_distrib]
  apply sum_congr rfl; intro i _; simp only [ENNReal.toReal_ofReal']; grind

/-- **Product of pointwise factors, counting repeats.** For measurable $f\ge0$, the likelihood on
a finite tuple's counting measure is the total-mass factor times the product of $f$ over
all entries. This includes the empty tuple and counts repeated points with multiplicity.

Source: Leskelä,
[§4.1, (4.1)–(4.2) and proof in §7.3, pp. 10, 23](https://arxiv.org/pdf/2404.00294v2#page=23). -/
public theorem likelihood_counting (μ ν : Measure E) {f : E → ℝ≥0} (hf : Measurable f)
    {n : ℕ} (x : Fin n → E) :
    likelihood μ ν f (countingMeasure x) =
      ENNReal.ofReal (exp (μ.real univ - ν.real univ)) * ∏ i, (f (x i) : ℝ≥0∞) := by
  classical
  have z : countingMeasure x {y | f y = 0} = 0 ↔ ∀ i, f (x i) ≠ 0 := by
    rw [countingMeasure_apply x (zeroMeas hf)]; simp [Set.indicator_apply]
  by_cases non : ∀ i, f (x i) ≠ 0
  · rw [likelihood, ite_eq_left (z.mpr non)]
    change ENNReal.ofReal (exp (_ + logSum f (countingMeasure x))) = _
    rw [tuple_log hf x, exp_add, Real.exp_sum, ENNReal.ofReal_mul (exp_pos _).le,
      ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ (exp_pos _).le)]; congr 1; apply prod_congr rfl
    intro i _; rw [exp_log (by exact_mod_cast (pos_iff_ne_zero.mpr (non i) : 0 < f (x i)))]; simp
  · obtain ⟨i, hi⟩ := not_forall.mp non
    have v := not_not.mp hi
    rw [likelihood, ite_eq_right (fun h ↦ z.mp h i v),
      Finset.prod_eq_zero (mem_univ i) (by simp [v]), mul_zero]

private lemma tuple_tilt {μ ν : Measure E} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {f : E → ℝ≥0} (hf : Measurable f) (density : μ.withDensity (fun x ↦ (f x : ℝ≥0∞)) = ν) (n : ℕ) :
    Measure.pi (fun _ : Fin n ↦ ν) =
      (Measure.pi (fun _ : Fin n ↦ μ)).withDensity (fun x ↦ ∏ i, (f (x i) : ℝ≥0∞)) := by
  have it : Integrable (fun x ↦ (f x : ℝ)) μ := by
    apply integrable_toReal_of_lintegral_ne_top (f := fun x ↦ (f x : ℝ≥0∞))
      hf.coe_nnreal_ennreal.aemeasurable
    rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, density]
    exact measure_ne_top _ _
  apply Measure.pi_eq; intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), Measure.restrict_pi_pi]
  have prodid (x : Fin n → E) : (∏ i, (f (x i) : ℝ≥0∞)) = ENNReal.ofReal (∏ i, (f (x i) : ℝ)) := by
    rw [ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ NNReal.coe_nonneg _)]; simp
  simp_rw [prodid]
  have int := Integrable.fintype_prod (fun i ↦ it.restrict (s := s i))
  rw [← ofReal_integral_eq_lintegral_ofReal int
    (ae_of_all _ (fun x ↦ prod_nonneg fun i _ ↦ NNReal.coe_nonneg _)),
    integral_fintype_prod_eq_prod (fun _ : Fin n ↦ fun x : E ↦ (f x : ℝ)),
    ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ integral_nonneg fun x ↦ (f x).coe_nonneg)]
  apply prod_congr rfl; intro i _
  rw [ofReal_integral_eq_lintegral_ofReal it.restrict (ae_of_all _ (fun x ↦ (f x).coe_nonneg)),
    ← density, withDensity_apply _ (hs i)]; simp

private lemma push_density {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (m : Measure α)
    {T : α → β} (hT : Measurable T) {g : β → ℝ≥0∞} (hg : Measurable g) :
    (m.map T).withDensity g = (m.withDensity (fun x ↦ g (T x))).map T := by
  ext1 s hs
  rw [withDensity_apply _ hs, setLIntegral_map hs hg hT, Measure.map_apply hT hs,
    withDensity_apply _ (hT hs)]

/-- **Poisson change of finite intensity.** Suppose $\mu$ and $\nu=f\mu$ are finite intensities,
with $f$ measurable, nonnegative and finite-valued. Tilting the Poisson law of $\mu$ by the
configuration likelihood gives the Poisson law of $\nu$. No topology, diffuseness, positive
lower bound or uniform upper bound on $f$ is required.

Source: Leskelä,
[§4.1, Theorem 4.1, pp. 10–11; §7.3, pp. 22–24](https://arxiv.org/pdf/2404.00294v2#page=10).
Leskelä cites Karr, *Point Processes and Their Statistical Inference* (2nd ed., 1991), and
Reiss, *A Course on Point Processes* (1993), as classical references. -/
public theorem withDensity_likelihood (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {f : E → ℝ≥0} (hf : Measurable f) (density : μ.withDensity (fun x ↦ (f x : ℝ≥0∞)) = ν) :
    (poissonPointProcess μ).withDensity (likelihood μ ν f) = poissonPointProcess ν := by
  unfold poissonPointProcess; rw [withDensity_sum]; congr 1; funext n
  rw [withDensity_smul_measure, push_density _ (measurable_countingMeasure n) (mLik μ ν hf)]
  simp_rw [likelihood_counting μ ν hf]; rw [tuple_tilt hf density n]
  let C := ENNReal.ofReal (exp (μ.real univ - ν.real univ))
  let P := Measure.pi (fun _ : Fin n ↦ μ)
  let G (x : Fin n → E) := ∏ i, (f (x i) : ℝ≥0∞)
  have E1 : P.withDensity (fun x ↦ C * G x) = C • P.withDensity G :=
    withDensity_smul' C G ENNReal.ofReal_ne_top
  rw [E1, Measure.map_smul _ (measurable_countingMeasure n).aemeasurable, smul_smul]; congr 1
  rw [← ENNReal.ofReal_mul (by positivity), div_mul_eq_mul_div, ← exp_add,
    show -μ.real univ + (μ.real univ - ν.real univ) = -ν.real univ by ring]

private abbrev finiteRN (ν μ : Measure E) (x : E) := (ν.rnDeriv μ x).toNNReal
private lemma rn_meas (ν μ : Measure E) : Measurable (finiteRN ν μ) :=
  (Measure.measurable_rnDeriv _ _).ennreal_toNNReal
private lemma rn_density {μ ν : Measure E} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (ac : ν ≪ μ) :
    μ.withDensity (fun x ↦ (finiteRN ν μ x : ℝ≥0∞)) = ν := by
  refine Eq.trans (withDensity_congr_ae ?_) (Measure.withDensity_rnDeriv_eq ν μ ac)
  filter_upwards [Measure.rnDeriv_lt_top ν μ] with x hx; exact ENNReal.coe_toNNReal hx.ne

/-- **Radon–Nikodym derivative of finite Poisson laws.** Suppose $\nu\ll\mu$. The intensity
derivative is finite $\mu$-almost everywhere. With its finite-valued version the likelihood
agrees with the process derivative $P_\mu$-almost everywhere.

Source: Leskelä,
[§4.1, Theorem 4.1, (4.1)–(4.2), p. 10](https://arxiv.org/pdf/2404.00294v2#page=10). -/
public theorem rnDeriv_process (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (ac : ν ≪ μ) :
    (poissonPointProcess ν).rnDeriv (poissonPointProcess μ) =ᵐ[poissonPointProcess μ]
      likelihood μ ν (fun x ↦ (ν.rnDeriv μ x).toNNReal) := by
  have w := withDensity_likelihood μ ν (rn_meas ν μ) (rn_density ac)
  exact w ▸ Measure.rnDeriv_withDensity (poissonPointProcess μ) (mLik μ ν (rn_meas ν μ))

private lemma count_mean (μ : Measure E) [IsFiniteMeasure μ] {s : Set E} (hs : MeasurableSet s) :
    ∫⁻ η, η s ∂poissonPointProcess μ = μ s := by
  simpa [lintegral_indicator hs, Pi.one_def] using
    lintegral_lintegral μ (measurable_one.indicator hs :
      Measurable (s.indicator (fun _ ↦ (1 : ℝ≥0∞))))

/-- **Absolute continuity is equivalent at both levels.** For finite intensities on any
measurable space, the Poisson law of $\nu$ is absolutely continuous with respect to that
of $\mu$ exactly when $\nu\ll\mu$. In the reverse direction an intensity-null set has
zero count almost surely; Campbell's formula transfers that fact back to the target intensity.

Source: Leskelä,
[§7.5, Lemma 7.4, p. 28 and §1, p. 3](https://arxiv.org/pdf/2404.00294v2#page=28),
which credits Karr (1991) and Reiss (1993) for the finite case. -/
public theorem absolutelyContinuous_process_iff (μ ν : Measure E)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    poissonPointProcess ν ≪ poissonPointProcess μ ↔ ν ≪ μ := by
  constructor
  · intro h; apply Measure.AbsolutelyContinuous.mk; intro s hs zero
    have hz := (lintegral_eq_zero_iff (Measure.measurable_coe hs)).mp ((count_mean μ hs).trans zero)
    exact (count_mean ν hs).symm.trans
      ((lintegral_eq_zero_iff (Measure.measurable_coe hs)).mpr (h.ae_eq hz))
  · intro ac; rw [← withDensity_likelihood μ ν (rn_meas ν μ) (rn_density ac)]
    exact withDensity_absolutelyContinuous _ _

/-- **Law restricted to avoiding a set.** For finite intensity $\mu$ and measurable $B$, restrict
the Poisson law to configurations with no points in $B$. The resulting measure is
$e^{-\mu(B)}$ times the Poisson law of the intensity restricted to $B^c$.

Source: zero-density specialization of Leskelä,
[§4.1, Theorem 4.1, (4.1)–(4.2), p. 10](https://arxiv.org/pdf/2404.00294v2#page=10). -/
public theorem restrict_avoid (μ : Measure E) [IsFiniteMeasure μ] {B : Set E}
    (hB : MeasurableSet B) :
    (poissonPointProcess μ).restrict {η | η B = 0} =
      ENNReal.ofReal (exp (-μ.real B)) • poissonPointProcess (μ.restrict Bᶜ) := by
  classical
  let f (x : E) : ℝ≥0 := if x ∈ B then 0 else 1
  have mf : Measurable f := Measurable.ite hB measurable_const measurable_const
  have base : μ.withDensity (fun x ↦ (f x : ℝ≥0∞)) = μ.restrict Bᶜ := by
    rw [← withDensity_indicator_one hB.compl]; congr 1; funext x
    by_cases e : x ∈ B <;> simp [f, e, Set.indicator]
  let A : Set (Measure E) := {η | η B = 0}
  have ma : MeasurableSet A := (Measure.measurable_coe hB) (measurableSet_singleton _)
  let c := ENNReal.ofReal (exp (μ.real B))
  have density : likelihood μ (μ.restrict Bᶜ) f = c • A.indicator 1 := by
    have Z : {x | f x = 0} = B := by ext; simp [f]
    have logzero x : log (f x) = 0 := by by_cases e : x ∈ B <;> simp [f, e]
    have diff := measureReal_add_measureReal_compl (μ := μ) hB
    funext η; rw [likelihood, Z]
    simp only [logzero, neg_zero, ENNReal.ofReal_zero, lintegral_zero, ENNReal.toReal_zero,
      sub_zero, add_zero,
      measureReal_restrict_apply_univ, show μ.real univ - μ.real Bᶜ = μ.real B by linarith]
    by_cases e : η B = 0 <;> simp [A, c, e, Set.indicator]
  have W := withDensity_likelihood μ (μ.restrict Bᶜ) mf base
  rw [density, withDensity_smul' c _ ENNReal.ofReal_ne_top, withDensity_indicator_one ma] at W
  rw [← W, smul_smul, ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add, neg_add_cancel,
    exp_zero, ENNReal.ofReal_one, one_smul]

/-- **Lift the Lebesgue decomposition through Poisson sampling.** Let $\mu,\lambda,\sigma$ be
finite, with $\lambda\ll\mu$ and $\sigma\perp\mu$. For $P_{\lambda+\sigma}$ relative to $P_\mu$,
the absolutely continuous part is $e^{-\sigma(E)}P_\lambda$. The remaining mass is
$1-e^{-\sigma(E)}$, the probability of at least one point in a measurable set carrying
$\sigma$ and null for $\mu$.

Source: derived here from Leskelä,
[§4.1, (4.1)–(4.2) and §7.5, Lemma 7.4, pp. 10, 28](https://arxiv.org/pdf/2404.00294v2#page=28).
This quantitative decomposition is not the absolute-continuity equivalence alone. -/
public theorem process_decomposition (μ ρ σ : Measure E)
    [IsFiniteMeasure μ] [IsFiniteMeasure ρ] [IsFiniteMeasure σ]
    (ac : ρ ≪ μ) (sing : σ ⟂ₘ μ) :
    let P := poissonPointProcess (ρ + σ)
    let Q := poissonPointProcess μ
    Q.withDensity (P.rnDeriv Q) = ENNReal.ofReal (exp (-σ.real univ)) • poissonPointProcess ρ ∧
      (P.singularPart Q).real univ = 1 - exp (-σ.real univ) := by
  obtain ⟨B, hB, muB, sigB⟩ := sing.symm
  let A : Set (Measure E) := {η | η B = 0}
  have ma : MeasurableSet A := (Measure.measurable_coe hB) (measurableSet_singleton _)
  let ν := ρ + σ
  let P := poissonPointProcess ν
  let Q := poissonPointProcess μ
  have base : ν.restrict Bᶜ = ρ := by
    rw [show ν = ρ + σ from rfl, Measure.restrict_add, Measure.restrict_eq_zero.mpr sigB, add_zero]
    apply Measure.restrict_eq_self_of_ae_mem; rw [ae_iff]; simpa using ac muB
  have mass : ν.real B = σ.real univ := by
    rw [measureReal_def, show ν B = ρ B + σ B from rfl, ac muB, zero_add]; change σ.real B = _
    have H := measureReal_add_measureReal_compl (μ := σ) hB
    rw [measureReal_def (s := Bᶜ), sigB, ENNReal.toReal_zero, add_zero] at H; exact H
  let c := ENNReal.ofReal (exp (-σ.real univ))
  have W : P.restrict A = c • poissonPointProcess ρ := by
    simpa only [base, mass] using restrict_avoid ν hB
  have ok : P.restrict A ≪ Q := W ▸ ((absolutelyContinuous_process_iff μ ρ).mpr ac).smul_left c
  have miss : Q Aᶜ = 0 := by
    have z := (lintegral_eq_zero_iff (Measure.measurable_coe hB)).mp ((count_mean μ hB).trans muB)
    exact ae_iff.mp z
  have bad : P.restrict Aᶜ ⟂ₘ Q := ⟨A, ma, by rw [Measure.restrict_apply ma]; simp, miss⟩
  have part : P.restrict Aᶜ = P.singularPart Q := by
    apply Measure.eq_singularPart (Measure.measurable_rnDeriv (P.restrict A) Q) bad
    rw [Measure.withDensity_rnDeriv_eq _ _ ok, add_comm, Measure.restrict_add_restrict_compl ma]
  have regular : Q.withDensity (P.rnDeriv Q) = P.restrict A := by
    apply (Measure.add_left_inj (P.singularPart Q) _ _).mp
    rw [Measure.rnDeriv_add_singularPart, ← part, Measure.restrict_add_restrict_compl ma]
  refine ⟨regular.trans W, ?_⟩
  have total := congrArg (fun m : Measure (Measure E) ↦ m.real univ) W
  simp only [measureReal_restrict_apply_univ, measureReal_ennreal_smul_apply,
    probReal_univ, mul_one] at total
  change P.real A = c.toReal at total
  rw [← part, measureReal_restrict_apply_univ, probReal_compl_eq_one_sub ma, total,
    ENNReal.toReal_ofReal (exp_pos _).le]

private lemma finite_sample_integrable (μ : Measure E) [IsFiniteMeasure μ] {g : E → ℝ}
    (hg : Measurable g) : ∀ᵐ η ∂poissonPointProcess μ, Integrable g η := by
  have cond : ∀ᵐ η ∂poissonPointProcess μ, (∫⁻ x, ‖g x‖ₑ ∂η) < ∞ := by
    unfold poissonPointProcess; refine Measure.ae_sum_iff.mpr fun n ↦ Measure.ae_smul_measure ?_ _
    rw [ae_map_iff (measurable_countingMeasure n).aemeasurable
      (measurableSet_lt (Measure.measurable_lintegral hg.eNorm) measurable_const)]
    apply Filter.Eventually.of_forall; intro x; rw [lintegral_countingMeasure x hg.eNorm]
    exact lt_top_iff_ne_top.mpr (ENNReal.sum_ne_top.mpr fun _ _ ↦ eNorm_ne_top)
  exact cond.mono fun η h ↦ ⟨hg.aestronglyMeasurable, h⟩

/-- **Likelihood as a log integral over the observed points.** For measurable $f\ge0$ and
finite reference intensity, Lean's real logarithm (with $\log 0=0$) is almost surely
integrable against the sampled configuration. It need not be integrable against the
intensity. On a configuration with no zero-density points this gives the usual log integral.
If a zero-density point occurs, the likelihood is zero: the real logarithm's value at zero
must not be used to turn that point's factor into one.

Source: Leskelä,
[§4.1, Theorem 4.1 and Remarks 4.2–4.3, pp. 10–11](https://arxiv.org/pdf/2404.00294v2#page=11). -/
public theorem likelihood_formula (μ ν : Measure E) [IsFiniteMeasure μ] {f : E → ℝ≥0}
    (hf : Measurable f) : ∀ᵐ η ∂poissonPointProcess μ,
    Integrable (fun x ↦ log (f x)) η ∧ likelihood μ ν f η =
      if η {x | f x = 0} = 0 then
        ENNReal.ofReal (exp (μ.real univ - ν.real univ + ∫ x, log (f x) ∂η)) else 0 := by
  filter_upwards [finite_sample_integrable μ (Real.measurable_log.comp hf.coe_nnreal_real)]
    with η hi
  change Integrable (fun x ↦ log (f x)) η at hi
  exact ⟨hi, by rw [likelihood, integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi]⟩

/-- **Exact singular probability for any pair of finite intensities.** The singular part of
the target Poisson law has mass $1-\exp(-\nu_{\rm s}(E))$, where $\nu_{\rm s}$ is the
singular part of the intensity relative to the reference. In particular two such process
laws are never mutually singular, even for disjoint nonzero intensity supports.

Source: consequence proved here using the zero-density event in Leskelä,
[§4.1, (4.1)–(4.2); §7.5, Lemma 7.4](https://arxiv.org/pdf/2404.00294v2#page=10). -/
public theorem singular_probability (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    ((poissonPointProcess ν).singularPart (poissonPointProcess μ)).real univ =
      1 - exp (-(ν.singularPart μ).real univ) ∧
      ¬ poissonPointProcess ν ⟂ₘ poissonPointProcess μ := by
  let σ := ν.singularPart μ
  let ρ := μ.withDensity (ν.rnDeriv μ)
  have eq : ρ + σ = ν := Measure.rnDeriv_add_singularPart _ _
  have part := (process_decomposition μ ρ σ (withDensity_absolutelyContinuous _ _)
    (Measure.mutuallySingular_singularPart _ _)).2
  have pp_eq : poissonPointProcess (ρ + σ) = poissonPointProcess ν := by
    unfold poissonPointProcess; rw [eq]
  rw [pp_eq] at part; refine ⟨part, fun h ↦ ?_⟩
  rw [Measure.singularPart_eq_self.mpr h, probReal_univ] at part; linarith [exp_pos (-σ.real univ)]

end MathlibExt.Probability.PoissonPointProcess
