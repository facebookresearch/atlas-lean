/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.CaseReproductionNumber
public import Domains.Biology.Epidemiology.ReedFrostHousehold
public import MathlibExt.Probability.InfinitelyDivisible
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Group.IntegralConvolution

/-!
# Household reproduction number from the growth rate

The outward infection measure of a size-biased Reed–Frost household has mass `μ * R_G`.
Its generation interval is a mixture of convolution powers of the individual interval law.
The mixture determines the household mean interval and the two reproduction numbers under
exponential growth.
-/

open MeasureTheory ProbabilityTheory Finset Real
open scoped ENNReal NNReal
open WantedExt.Biology.Epidemiology
open MathlibExt.Biology.Epidemiology.EulerLotka

namespace Domains.Biology.Epidemiology.ReedFrostHousehold

private lemma mean_convPow {g : Measure ℝ} [IsProbabilityMeasure g]
    (hg : Integrable id g) (i : ℕ) :
    Integrable id (g.convPow i) ∧ (∫ x, x ∂g.convPow i) = i * ∫ x, x ∂g := by
  induction i with
  | zero =>
    rw [Measure.convPow_zero]
    exact ⟨integrable_dirac (by simp), by simp⟩
  | succ i ih =>
    have := Measure.isProbabilityMeasure_convPow (ν := g) i
    rw [Measure.convPow_succ]
    have hi : Integrable id (g.convPow i ∗ g) := by
      rw [Measure.conv, integrable_map_measure (by fun_prop) (by fun_prop)]
      exact (ih.1.comp_fst g).add (hg.comp_snd _)
    refine ⟨hi, ?_⟩
    have inner (x : ℝ) : (∫ y, x + y ∂g) = x + ∫ y, y ∂g := by
      rw [integral_add (g := fun y => y) (integrable_const x) hg]
      simp
    rw [integral_conv (f := fun x => x) hi]
    simp_rw [inner]
    rw [integral_add (f := fun x => x) ih.1 (integrable_const _)]
    simp only [ih.2, integral_const, probReal_univ, one_smul, Nat.cast_succ]
    ring

private lemma exponentialMoment_convPow {g : Measure ℝ} [IsProbabilityMeasure g]
    {t : ℝ} (hg : Integrable (fun x => exp (t * x)) g) (i : ℕ) :
    Integrable (fun x => exp (t * x)) (g.convPow i) ∧
      (∫ x, exp (t * x) ∂g.convPow i) = (∫ x, exp (t * x) ∂g) ^ i := by
  induction i with
  | zero =>
    rw [Measure.convPow_zero]
    exact ⟨integrable_dirac (by simp), by simp⟩
  | succ i ih =>
    have := Measure.isProbabilityMeasure_convPow (ν := g) i
    rw [Measure.convPow_succ]
    have hi : Integrable (fun x => exp (t * x)) (g.convPow i ∗ g) := by
      rw [Measure.conv, integrable_map_measure (by fun_prop) (by fun_prop)]
      simpa only [Function.comp_def, mul_add, exp_add] using ih.1.mul_prod hg
    refine ⟨hi, ?_⟩
    rw [integral_conv hi]
    simp_rw [mul_add, exp_add, integral_const_mul, integral_mul_const, ih.2, pow_succ]

private lemma mixture_integral {g : Measure ℝ} {s : Finset ℕ} {m : ℕ → ℝ} {μ : ℝ}
    (hm : ∀ i, 0 ≤ m i) (hμ : 0 < μ) {f : ℝ → ℝ} (hf : ∀ i, Integrable f (g.convPow i)) :
    let G := ENNReal.ofReal μ⁻¹ • ∑ i ∈ s, ENNReal.ofReal (m i) • g.convPow i
    Integrable f G ∧ (∫ x, f x ∂G) = (∑ i ∈ s, m i * ∫ x, f x ∂g.convPow i) / μ := by
  have hi (i : ℕ) (_ : i ∈ s) : Integrable f (ENNReal.ofReal (m i) • g.convPow i) :=
    (hf i).smul_measure ENNReal.ofReal_ne_top
  refine ⟨(integrable_finsetSum_measure.mpr hi).smul_measure ENNReal.ofReal_ne_top, ?_⟩
  rw [integral_smul_measure, integral_finsetSum_measure hi, ENNReal.toReal_ofReal (by positivity),
    smul_eq_mul, div_eq_inv_mul]
  congr 1
  exact sum_congr rfl fun i _ => by
    rw [integral_smul_measure, ENNReal.toReal_ofReal (hm i), smul_eq_mul]

private lemma mixture_growth {g : Measure ℝ} [IsProbabilityMeasure g]
    {s : Finset ℕ} {m : ℕ → ℝ} {μ R r c : ℝ} (hs : 1 ∈ s) (hm : ∀ i, 0 ≤ m i)
    (h1 : m 1 = 1) (hμ : 0 < μ) (hc : 0 < c) :
    let G := ENNReal.ofReal μ⁻¹ • ∑ i ∈ s, ENNReal.ofReal (m i) • g.convPow i
    IsProbabilityMeasure G →
    (∀ t, c * exp (r * t) = R * ∫ x, c * exp (r * (t - x)) ∂G) →
    R = reproductionNumber G r ∧
      R = μ / ∑ i ∈ s, m i * (reproductionNumber g r)⁻¹ ^ i := by
  intro G hG he
  -- A nonzero solution forces the Laplace integral to exist. The first term of the
  -- mixture has positive weight, so this also gives integrability for one gap.
  have hi : Integrable (fun x => exp (-r * x)) G := by
    by_contra hn
    have h := (renewal_exp_iff G R hc.ne').mp he
    simp only [mgf, id_eq, integral_undef hn, mul_zero] at h
    exact zero_ne_one h
  have hg : Integrable (fun x => exp (-r * x)) g := by
    have h := (integrable_smul_measure (ENNReal.ofReal_ne_zero_iff.mpr (inv_pos.mpr hμ))
      ENNReal.ofReal_ne_top).mp hi
    simpa [h1, Measure.convPow_one] using integrable_finsetSum_measure.mp h 1 hs
  have hR := (renewal_exp_iff_reproductionNumber G R hc.ne' hi).mp he
  refine ⟨hR, ?_⟩
  have hM := (mixture_integral (s := s) hm hμ fun i => (exponentialMoment_convPow hg i).1).2
  rw [hR]
  simp only [reproductionNumber, mgf, id_eq, inv_inv, show (∫ x, exp (-r * x) ∂G) = _ from hM,
    fun i => (exponentialMoment_convPow hg i).2, inv_div]

/-- **Household reproduction number from the growth rate.** For household size fractions `k`
nonnegative and summing to one on `1,…,nmax`, let `m i` be the expected size of generation `i`
in the size-biased Reed–Frost model with parameters `ρ`, and `μ` their sum. Each gap has law `g`
with density `w` on the nonnegative half-line. Successive gaps are independent. Each outward
infection seeds a new household. `B` counts these infections in expectation by time since the
index case: generation `i` contributes the outward profile `R_G g` shifted by `i - 1` gaps.

`R_G ≥ 0` is the case reproduction number for the outward profile. The total `R_star` is
`μ R_G`. The household generation law `G` has density equal to the mixture of the Lebesgue
densities of the convolution powers with weights `m i / μ`. It satisfies `B = R_star G`,
including at `R_G = 0`. For a finite individual mean, the household mean is the individual
mean times `∑ i, i m i / μ`.
For positive exponential household incidence solving renewal at rate `r`, write `R` for the
individual Euler–Lotka number ignoring households and `D = ∑ i, m i R⁻ⁱ`. Then `R_star = μ / D`
and `R_G = 1 / D`, both equal to `R` when `μ = 1`.

Source: [C. Fraser, *Estimating individual and household reproduction numbers in an emerging
epidemic* (Methods, equations (1)–(12) and (22)–(39))][fraser2007household]
(not read; unverified). -/
public theorem household_reproduction_from_growth_rate (nmax : ℕ) (k : ℕ → ℝ) (ρ : ℕ → ℝ≥0)
    (hk : ∀ n, 0 ≤ k n) (hk1 : ∑ n ∈ Icc 1 nmax, k n = 1)
    (w : ℝ → ℝ) (hw : ∀ x, 0 ≤ x → 0 ≤ w x) (hw1 : ∫ x in Set.Ici (0 : ℝ), w x = 1)
    (R_G : ℝ) (hRG : 0 ≤ R_G) :
    let s := Icc 1 nmax
    let m := generationMean nmax k ρ
    let μ := ∑ i ∈ s, m i
    let g := generationIntervalMeasure w
    let B := ∑ i ∈ s, ENNReal.ofReal (m i) • ((ENNReal.ofReal R_G • g) ∗ g.convPow (i - 1))
    let R_star := B.real Set.univ
    let G := ENNReal.ofReal μ⁻¹ • ∑ i ∈ s, ENNReal.ofReal (m i) • g.convPow i
    (∀ t, caseReproduction (fun _ x => R_G * w x) t = R_G) ∧
    R_star = μ * R_G ∧ IsProbabilityMeasure G ∧
    G = volume.withDensity (fun x => ENNReal.ofReal μ⁻¹ *
      ∑ i ∈ s, ENNReal.ofReal (m i) * (g.convPow i).rnDeriv volume x) ∧
    B = ENNReal.ofReal R_star • G ∧
    (Integrable id g → Integrable id G ∧
      (∫ x, x ∂G) = (∫ x, x ∂g) * (∑ i ∈ s, i * m i) / μ) ∧
    (∀ r c : ℝ, 0 < c → (∀ t, c * exp (r * t) = ∫ x, c * exp (r * (t - x)) ∂B) →
      let R := reproductionNumber g r
      let D := ∑ i ∈ s, m i * R⁻¹ ^ i
      R = 1 / (∫ x in Set.Ici (0 : ℝ), exp (-r * x) * w x) ∧
      R_star = reproductionNumber G r ∧ R_star = μ / D ∧ R_G = 1 / D ∧
      (μ = 1 → R_star = R_G ∧ R_G = R)) := by
  intro s m μ g B R_star G
  have hwint : IntegrableOn w (Set.Ici (0 : ℝ)) := by
    by_contra hn
    exact zero_ne_one ((integral_undef hn).symm.trans hw1)
  have hw0 : 0 ≤ᵐ[volume.restrict (Set.Ici (0 : ℝ))] w := by
    filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx using hw x hx
  have hprob : IsProbabilityMeasure g := by
    constructor
    unfold g
    rw [generationIntervalMeasure,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hwint hw0, hw1, ENNReal.ofReal_one]
  have hs : 1 ∈ s := by
    refine mem_Icc.mpr ⟨le_rfl, ?_⟩
    by_contra! h
    simp [Icc_eq_empty_of_lt h] at hk1
  have hm (i : ℕ) : 0 ≤ m i :=
    tsum_nonneg fun X => mul_nonneg (Nat.cast_nonneg _) (stateLaw_nonneg ρ hk X)
  have h1 : m 1 = 1 := generationMean_one ρ hk hk1
  have hμ : 0 < μ := sum_pos' (fun i _ => hm i) ⟨1, hs, h1.symm ▸ one_pos⟩
  let M := ∑ i ∈ s, ENNReal.ofReal (m i) • g.convPow i
  have hmass : M Set.univ = ENNReal.ofReal μ := by
    unfold M μ
    rw [_root_.sum_apply, ENNReal.ofReal_sum_of_nonneg fun i _ => hm i]
    refine sum_congr rfl fun i _ => ?_
    have := Measure.isProbabilityMeasure_convPow (ν := g) i
    simp
  have hG : IsProbabilityMeasure G := by
    constructor
    change (ENNReal.ofReal μ⁻¹ • M) Set.univ = 1
    rw [smul_apply, smul_eq_mul, hmass, ← ENNReal.ofReal_mul (by positivity),
      inv_mul_cancel₀ hμ.ne', ENNReal.ofReal_one]
  have hB : B = ENNReal.ofReal R_G • M := by
    unfold B M
    rw [Finset.smul_sum]
    refine sum_congr rfl fun i hi => ?_
    have := Measure.isProbabilityMeasure_convPow (ν := g) (i - 1)
    rw [Measure.conv_smul_left, Measure.conv_comm, ← Measure.convPow_succ,
      Nat.sub_add_cancel (mem_Icc.mp hi).1, smul_comm]
  have hR : R_star = μ * R_G := by
    unfold R_star
    rw [measureReal_def, hB, smul_apply, smul_eq_mul, hmass, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hRG, ENNReal.toReal_ofReal hμ.le, mul_comm]
  have hfactor : B = ENNReal.ofReal R_star • G := by
    change B = ENNReal.ofReal R_star • ENNReal.ofReal μ⁻¹ • M
    rw [hB, hR, smul_smul, ← ENNReal.ofReal_mul (mul_nonneg hμ.le hRG),
      mul_comm μ R_G, mul_assoc, mul_inv_cancel₀ hμ.ne', mul_one]
  refine ⟨fun t => ?_, hR, hG, ?_, hfactor, ?_, ?_⟩
  · rw [caseReproduction, integral_const_mul, hw1, mul_one]
  · have hac : g ≪ volume :=
      (withDensity_absolutelyContinuous _ _).trans Measure.absolutelyContinuous_restrict
    ext A hA
    unfold G
    rw [smul_apply, smul_eq_mul, _root_.sum_apply, withDensity_apply _ hA,
      lintegral_const_mul _ (by fun_prop), lintegral_finsetSum _ (fun i _ => by fun_prop)]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    have := Measure.isProbabilityMeasure_convPow (ν := g) i
    have hi' : g.convPow i ≪ volume := by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (mem_Icc.mp hi).1)
      rw [Measure.convPow_succ]
      exact Measure.conv_absolutelyContinuous hac
    rw [smul_apply, smul_eq_mul, lintegral_const_mul _ (Measure.measurable_rnDeriv _ _),
      ← withDensity_apply _ hA, Measure.withDensity_rnDeriv_eq _ _ hi']
  · intro hg
    obtain ⟨hint, hmean⟩ := mixture_integral (s := s) (f := fun x => x) hm hμ
      fun i => (mean_convPow hg i).1
    refine ⟨hint, hmean.trans ?_⟩
    rw [mul_sum]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [(mean_convPow hg i).2]
    ring
  · intro r c hc he R D
    have he' : ∀ t, c * exp (r * t) = R_star * ∫ x, c * exp (r * (t - x)) ∂G := by
      intro t
      rw [he t, hfactor, integral_smul_measure, smul_eq_mul,
        ENNReal.toReal_ofReal (hR.symm ▸ mul_nonneg hμ.le hRG)]
    obtain ⟨hel, hD⟩ := mixture_growth hs hm h1 hμ hc hG he'
    have hRGD : R_G = 1 / D := by
      apply mul_left_cancel₀ hμ.ne'
      rw [← hR, ← mul_div_assoc, mul_one]
      exact hD
    refine ⟨?_, hel, hD, hRGD, ?_⟩
    · unfold R reproductionNumber mgf g generationIntervalMeasure
      rw [one_div, integral_withDensity_eq_integral_toReal_smul₀
        (f := fun x => ENNReal.ofReal (w x))
        (ENNReal.measurable_ofReal.comp_aemeasurable hwint.aemeasurable)
        (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      congr 1
      refine setIntegral_congr_fun measurableSet_Ici fun x hx => ?_
      rw [smul_eq_mul, ENNReal.toReal_ofReal (hw x hx), id_eq, mul_comm]
    · intro hμ1
      have hz : ∑ i ∈ s.erase 1, m i = 0 := by
        have h := sum_erase_add s m hs
        rw [h1, show ∑ i ∈ s, m i = 1 from hμ1] at h
        exact add_right_cancel (h.trans (zero_add (1 : ℝ)).symm)
      have hsingle : D = R⁻¹ := by
        unfold D
        rw [sum_eq_single_of_mem 1 hs, h1, one_mul, pow_one]
        intro i hi hi1
        rw [(sum_eq_zero_iff_of_nonneg (fun i _ => hm i)).mp hz i (mem_erase.mpr ⟨hi1, hi⟩),
          zero_mul]
      rw [hR, hμ1, one_mul, hRGD, hsingle, one_div, inv_inv]
      exact ⟨rfl, rfl⟩

end Domains.Biology.Epidemiology.ReedFrostHousehold
