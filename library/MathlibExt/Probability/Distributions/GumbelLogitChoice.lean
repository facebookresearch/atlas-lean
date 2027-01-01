/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.Gumbel
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Independence.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import MathlibExt.Probability.CdfContinuityPoints
import MathlibExt.Probability.Copula.Basic

/-!
# Logit choice probabilities from Gumbel shocks

If $K$ is a finite nonempty set of alternatives and $v_k + \varepsilon_k$, $k \in K$, are
utilities with independent Gumbel shocks $\varepsilon_k$ of scale $\sigma$, then almost surely
exactly one $k$ maximizes them, and it is $k$ with the logit probability
$e^{v_k/\sigma} / \sum_{l \in K} e^{v_l/\sigma}$.

## Main results

* `ProbabilityTheory.logit_choice_probabilities_of_gumbel`: the page's statement.
* `ProbabilityTheory.logit_choice_of_gumbelCDF`: the same without the hypothesis $\sigma > 0$.

## Conventions

* The shocks are measurable functions `ε k : Ω → ℝ` on a probability space, independent in the
  sense of `ProbabilityTheory.iIndepFun`, and the distribution function of each law
  `P.map (ε k)`, `ProbabilityTheory.cdf`, is main's `ProbabilityTheory.gumbelCDF 0 σ`, that is,
  $F(x) = \exp(-e^{-x/\sigma})$.
* The page's random maximizer $k^\ast$ is not defined as a function: the event $k^\ast = k$ is the
  event that $k$ is the unique maximizer, $v_l + \varepsilon_l < v_k + \varepsilon_k$ for every
  $l \ne k$, and its probability is stated with `MeasureTheory.Measure.real`.

Related declarations: `ProbabilityTheory.competing_exponential_clocks`.

## References

* [D. Acemoglu and P. D. Azar, *Endogenous production networks*][acemoglu2020endogenous]
  (not read; unverified)
-/

open MeasureTheory Set Real Filter Topology

namespace ProbabilityTheory

public section

variable {σ : ℝ}

/-- For a real exponent `0 ≤ a`, the expectation of the `a`-th power of the Gumbel distribution
function at a Gumbel variable is `1 / (a + 1)`. -/
private theorem lintegral_gumbelCDF_rpow {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h : ∀ x, cdf μ x = gumbelCDF 0 σ x) {a : ℝ} (ha : 0 ≤ a) :
    ∫⁻ x, ENNReal.ofReal (gumbelCDF 0 σ x ^ a) ∂μ = ENNReal.ofReal (1 / (a + 1)) := by
  have hmeas : Measurable fun u : ℝ => ENNReal.ofReal (u ^ a) :=
    ENNReal.measurable_ofReal.comp (measurable_id.pow_const a)
  have hf : (fun x => cdf μ x) = gumbelCDF 0 σ := funext h
  have hG : Continuous (gumbelCDF 0 σ) :=
    continuous_exp.comp
      (continuous_exp.comp ((continuous_id.sub continuous_const).neg.div_const σ)).neg
  have hc : Continuous (cdf μ) := by
    rw [show (cdf μ : ℝ → ℝ) = gumbelCDF 0 σ from funext h]
    exact hG
  -- The law of `F(X)` is uniform on `[0, 1]` (main's `MathlibExt.Probability.map_cdf_eq_uniform`).
  rw [← lintegral_map hmeas hG.measurable, ← hf,
    MathlibExt.Probability.map_cdf_eq_uniform μ hc, ← Measure.restrict_congr_set Ioo_ae_eq_Icc,
    ← ofReal_integral_eq_lintegral_ofReal]
  · congr 1
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      integral_rpow (Or.inl (by linarith)), Real.zero_rpow (by linarith), Real.one_rpow,
      sub_zero]
  · exact ((Real.continuous_rpow_const ha).integrableOn_Icc).mono_set Ioo_subset_Icc_self
  · exact ae_restrict_of_forall_mem measurableSet_Ioo fun u hu => Real.rpow_nonneg hu.1.le a

variable {Ω K : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [Fintype K]

/-- A product of Gumbel distribution functions at shifted arguments is a power of the Gumbel
distribution function. -/
private theorem prod_gumbelCDF_add {ι : Type*} (s : Finset ι) (c : ι → ℝ) (t : ℝ) :
    ∏ l ∈ s, gumbelCDF 0 σ (t + c l) = gumbelCDF 0 σ t ^ ∑ l ∈ s, exp (-c l / σ) := by
  rw [Real.rpow_sum_of_pos (a := gumbelCDF 0 σ t) (exp_pos _)]
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [gumbelCDF, gumbelCDF, ← Real.exp_mul]
  congr 1
  rw [neg_mul, ← Real.exp_add]
  congr 2
  ring

/-- The probability that `k` is the unique maximizer of `v l + ε l`. -/
private theorem measure_unique_argmax_eq (v : K → ℝ) {ε : K → Ω → ℝ}
    (hmeas : ∀ k, Measurable (ε k)) (hind : iIndepFun ε P)
    (hcdf : ∀ k x, cdf (P.map (ε k)) x = gumbelCDF 0 σ x) (k : K) :
    P {ω | ∀ l, l ≠ k → v l + ε l ω < v k + ε k ω} =
      ENNReal.ofReal (1 / ∑ l, exp ((v l - v k) / σ)) := by
  classical
  set μ : K → Measure ℝ := fun l => P.map (ε l) with hμ
  -- The event's probability is computed under the product law of the shocks.
  have hlaw : P.map (fun ω l => ε l ω) = Measure.pi μ :=
    (iIndepFun_iff_map_fun_eq_pi_map fun l => (hmeas l).aemeasurable).mp hind
  set E : Set (K → ℝ) := {x | ∀ l, l ≠ k → v l + x l < v k + x k} with hE
  have hEm : MeasurableSet E := by
    have hEeq : E = ⋂ l, ⋂ (_ : l ≠ k), {x : K → ℝ | v l + x l < v k + x k} := by
      ext x
      simp [E]
    rw [hEeq]
    exact MeasurableSet.iInter fun l => MeasurableSet.iInter fun _ =>
      measurableSet_lt (by fun_prop) (by fun_prop)
  have hvec : Measurable fun ω (l : K) => ε l ω := measurable_pi_iff.mpr hmeas
  have h1 : P {ω | ∀ l, l ≠ k → v l + ε l ω < v k + ε k ω} = Measure.pi μ E := by
    rw [← hlaw, Measure.map_apply hvec hEm]
    rfl
  rw [h1]
  -- Split off the coordinate `k`.
  let p : K → Prop := fun i => i = k
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : K => ℝ) p
  have hmp := measurePreserving_piEquivPiSubtypeProd μ p
  have hsymm_k : ∀ (x : (i : {i // p i}) → ℝ) (y : (i : {i // ¬ p i}) → ℝ),
      e.symm (x, y) k = x ⟨k, rfl⟩ := fun x y => by
    change (if h : k = k then x ⟨k, h⟩ else y ⟨k, h⟩) = x ⟨k, rfl⟩
    simp
  have hsymm_l : ∀ (x : (i : {i // p i}) → ℝ) (y : (i : {i // ¬ p i}) → ℝ) (l : K)
      (hl : ¬ l = k), e.symm (x, y) l = y ⟨l, hl⟩ := fun x y l hl => by
    change (if h : l = k then x ⟨l, h⟩ else y ⟨l, h⟩) = y ⟨l, hl⟩
    simp [hl]
  have hpre : E = e ⁻¹' (e.symm ⁻¹' E) := by
    ext x
    simp
  rw [hpre, hmp.measure_preimage_equiv, Measure.prod_apply (e.symm.measurable hEm)]
  have hinner : ∀ x : (i : {i // p i}) → ℝ,
      (Measure.pi fun i : {i // ¬ p i} => μ i) (Prod.mk x ⁻¹' (e.symm ⁻¹' E)) =
        ∏ l : {i // ¬ p i}, ENNReal.ofReal (gumbelCDF 0 σ (x ⟨k, rfl⟩ + (v k - v l))) := by
    intro x
    have hset : Prod.mk x ⁻¹' (e.symm ⁻¹' E) =
        Set.pi univ fun l : {i // ¬ p i} => Iio (x ⟨k, rfl⟩ + (v k - v l)) := by
      ext y
      simp only [mem_preimage, E, mem_ofPred_eq, Set.mem_pi, mem_univ, true_implies, mem_Iio]
      constructor
      · intro hy l
        have hyl := hy l.1 l.2
        rw [hsymm_k, hsymm_l x y l.1 l.2] at hyl
        linarith
      · intro hy l hl
        rw [hsymm_k, hsymm_l x y l hl]
        have hyl := hy ⟨l, hl⟩
        linarith
    rw [hset, Measure.pi_pi]
    -- The Gumbel law has no atoms, so `Iio` and `Iic` have the same measure.
    refine Finset.prod_congr rfl fun l _ => ?_
    have hsing : μ l {x ⟨k, rfl⟩ + (v k - v l)} = 0 :=
      MathlibExt.Probability.CdfContinuityPoints.cdf_continuousAt_singleton_null (μ l) _
        (by
          rw [show (cdf (μ l) : ℝ → ℝ) = gumbelCDF 0 σ from funext (hcdf l)]
          exact (continuous_exp.comp (continuous_exp.comp
            ((continuous_id.sub continuous_const).neg.div_const σ)).neg).continuousAt)
    rw [measure_congr (Iio_ae_eq_Iic' hsing), ← ofReal_cdf]
    exact congrArg ENNReal.ofReal (hcdf l _)
  rw [lintegral_congr fun x => hinner x]
  -- Integrate over the single coordinate `k`.
  let _ : Unique {i // p i} := ⟨⟨⟨k, rfl⟩⟩, fun i => Subtype.ext i.2⟩
  have hk : ∫⁻ x, (∏ l : {i // ¬ p i}, ENNReal.ofReal (gumbelCDF 0 σ (x ⟨k, rfl⟩ + (v k - v l))))
        ∂(Measure.pi fun i : {i // p i} => μ i) =
      ∫⁻ t, ∏ l : {i // ¬ p i}, ENNReal.ofReal (gumbelCDF 0 σ (t + (v k - v l))) ∂(μ k) :=
    (measurePreserving_piUnique (fun i : {i // p i} => μ i)).lintegral_comp_emb
      (MeasurableEquiv.piUnique _).measurableEmbedding
      (fun t => ∏ l : {i // ¬ p i}, ENNReal.ofReal (gumbelCDF 0 σ (t + (v k - v l))))
  -- The integrand is a power of the distribution function.
  have hprod : ∀ t : ℝ, ∏ l : {i // ¬ p i}, ENNReal.ofReal (gumbelCDF 0 σ (t + (v k - v l))) =
      ENNReal.ofReal (gumbelCDF 0 σ t ^ ∑ l : {i // ¬ p i}, exp ((v l - v k) / σ)) := by
    intro t
    rw [← ENNReal.ofReal_prod_of_nonneg
        (f := fun l : {i // ¬ p i} => gumbelCDF 0 σ (t + (v k - v l))) fun l _ => (exp_pos _).le,
      prod_gumbelCDF_add Finset.univ (fun l : {i // ¬ p i} => v k - v l) t]
    simp only [neg_sub]
  calc _ = ∫⁻ t, ∏ l : {i // ¬ p i}, ENNReal.ofReal (gumbelCDF 0 σ (t + (v k - v l))) ∂(μ k) := by
        convert hk using 3
    _ = ENNReal.ofReal (1 / ∑ l, exp ((v l - v k) / σ)) := by
        rw [lintegral_congr fun t => hprod t,
          lintegral_gumbelCDF_rpow (hcdf k) (Finset.sum_nonneg fun l _ => (exp_pos _).le)]
        have hsplit : ∑ l, exp ((v l - v k) / σ) =
            1 + ∑ l : {i // ¬ p i}, exp ((v l - v k) / σ) := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ p]
          congr 1
          · have hfilter : Finset.univ.filter p = {k} := by
              ext i
              simp [p]
            rw [hfilter, Finset.sum_singleton, sub_self, zero_div, exp_zero]
          · exact Finset.sum_subtype _ (fun x => by simp) _
        rw [hsplit, add_comm]

/-- **Logit choice probabilities from Gumbel shocks, without the scale hypothesis.** Let $K$ be a
finite nonempty set, $v_k \in \mathbb{R}$ for $k \in K$, $\sigma \in \mathbb{R}$, and
$(\varepsilon_k)_{k \in K}$ independent real random variables on a probability space, each with
cumulative distribution function $F(x) = \exp(-e^{-x/\sigma})$. Then almost surely
$v_k + \varepsilon_k$ has a unique maximizer $k^\ast \in K$, and for every $k \in K$ the event
$k^\ast = k$, that is, that $v_l + \varepsilon_l < v_k + \varepsilon_k$ for every $l \ne k$, has
probability $e^{v_k/\sigma} / \sum_{l \in K} e^{v_l/\sigma}$.

No hypothesis $\sigma > 0$ is assumed; the statement is only informative for $\sigma > 0$.

Source: [D. Acemoglu and P. D. Azar, *Endogenous production networks* (Appendix A, the proof of
Lemma 4, which refers to the derivation of these probabilities in Lemma 1 of McFadden (1973),
p. 79)][acemoglu2020endogenous] (not read; unverified). -/
theorem logit_choice_of_gumbelCDF [Nonempty K] (v : K → ℝ) (ε : K → Ω → ℝ)
    (hmeas : ∀ k, Measurable (ε k)) (hind : iIndepFun ε P)
    (hcdf : ∀ k x, cdf (P.map (ε k)) x = gumbelCDF 0 σ x) :
    (∀ᵐ ω ∂P, ∃! k, ∀ l, v l + ε l ω ≤ v k + ε k ω) ∧
      ∀ k, P.real {ω | ∀ l, l ≠ k → v l + ε l ω < v k + ε k ω} =
        exp (v k / σ) / ∑ l, exp (v l / σ) := by
  classical
  -- The logit probability of `k`, in two forms.
  have hlogit : ∀ k, 1 / ∑ l, exp ((v l - v k) / σ) = exp (v k / σ) / ∑ l, exp (v l / σ) := by
    intro k
    have hsum : ∑ l, exp ((v l - v k) / σ) = (∑ l, exp (v l / σ)) / exp (v k / σ) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [sub_div, Real.exp_sub]
    rw [hsum, one_div_div]
  have hnonneg : ∀ k, 0 ≤ exp (v k / σ) / ∑ l, exp (v l / σ) := fun k =>
    div_nonneg (exp_pos _).le (Finset.sum_nonneg fun l _ => (exp_pos _).le)
  have hA : ∀ k, P {ω | ∀ l, l ≠ k → v l + ε l ω < v k + ε k ω} =
      ENNReal.ofReal (exp (v k / σ) / ∑ l, exp (v l / σ)) := fun k => by
    rw [measure_unique_argmax_eq v hmeas hind hcdf k, hlogit k]
  refine ⟨?_, fun k => by rw [measureReal_def, hA k, ENNReal.toReal_ofReal (hnonneg k)]⟩
  -- The events that `k` is the unique maximizer are disjoint and their probabilities sum to `1`.
  set A : K → Set Ω := fun k => {ω | ∀ l, l ≠ k → v l + ε l ω < v k + ε k ω} with hAdef
  have hAm : ∀ k, MeasurableSet (A k) := fun k => by
    have hAeq : A k = ⋂ l, ⋂ (_ : l ≠ k), {ω | v l + ε l ω < v k + ε k ω} := by
      ext ω
      simp [A]
    rw [hAeq]
    exact MeasurableSet.iInter fun l => MeasurableSet.iInter fun _ =>
      measurableSet_lt (by fun_prop) (by fun_prop)
  have hdisj : Pairwise (Function.onFun Disjoint A) := fun k j hkj => by
    refine Set.disjoint_left.mpr fun ω hk hj => ?_
    have h1 := hk j (Ne.symm hkj)
    have h2 := hj k hkj
    linarith
  have hunion : P (⋃ k, A k) = 1 := by
    rw [measure_iUnion hdisj hAm, tsum_fintype]
    simp only [A, hA]
    rw [← ENNReal.ofReal_sum_of_nonneg fun k _ => hnonneg k, ← Finset.sum_div,
      div_self (Finset.sum_pos (fun l _ => exp_pos _) Finset.univ_nonempty).ne',
      ENNReal.ofReal_one]
  have hcompl : P (⋃ k, A k)ᶜ = 0 := (prob_compl_eq_zero_iff (MeasurableSet.iUnion hAm)).mpr hunion
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hcompl] with ω hω
  simp only [mem_compl_iff, not_not, mem_iUnion] at hω
  obtain ⟨k, hk⟩ := hω
  refine ⟨k, fun l => ?_, fun j hj => ?_⟩
  · rcases eq_or_ne l k with rfl | hlk
    · exact le_rfl
    · exact (hk l hlk).le
  · by_contra hjk
    have h1 := hk j hjk
    have h2 := hj k
    linarith

/-- **Logit choice probabilities from Gumbel shocks.** Let $K$ be a finite nonempty set and
$v_k \in \mathbb{R}$ for $k \in K$. Let $(\varepsilon_k)_{k \in K}$ be independent random
variables, each with the Gumbel distribution of scale $\sigma > 0$, whose cumulative distribution
function is $F(x) = \exp(-e^{-x/\sigma})$. Almost surely, $v_k + \varepsilon_k$ has a unique
maximizer $k^\ast \in K$, and for every $k \in K$,
$\Pr(k^\ast = k) = e^{v_k/\sigma} / \sum_{l \in K} e^{v_l/\sigma}$. Here the event $k^\ast = k$ is
the event that $v_l + \varepsilon_l < v_k + \varepsilon_k$ for every $l \ne k$. The result holds
without the hypothesis $\sigma > 0$.

It follows from `ProbabilityTheory.logit_choice_of_gumbelCDF`.

Source: [D. Acemoglu and P. D. Azar, *Endogenous production networks* (Appendix A, the proof of
Lemma 4, which refers to the derivation of these probabilities in Lemma 1 of McFadden (1973),
p. 79)][acemoglu2020endogenous] (not read; unverified). -/
theorem logit_choice_probabilities_of_gumbel [Nonempty K] (v : K → ℝ) (_hσ : 0 < σ)
    (ε : K → Ω → ℝ) (hmeas : ∀ k, Measurable (ε k)) (hind : iIndepFun ε P)
    (hcdf : ∀ k x, cdf (P.map (ε k)) x = gumbelCDF 0 σ x) :
    (∀ᵐ ω ∂P, ∃! k, ∀ l, v l + ε l ω ≤ v k + ε k ω) ∧
      ∀ k, P.real {ω | ∀ l, l ≠ k → v l + ε l ω < v k + ε k ω} =
        exp (v k / σ) / ∑ l, exp (v l / σ) :=
  logit_choice_of_gumbelCDF v ε hmeas hind hcdf

end

end ProbabilityTheory
