/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.PoissonDNdS
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.HasLaw
public import MathlibExt.Probability.Distributions.ChiSquare
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Independence.CharacteristicFunction
import MathlibExt.Probability.Distributions.CochranTheorem

/-!
# Chi-square limit of the dN/dS likelihood ratio test

Wilks' theorem for the Poisson dN/dS model of `Domains.Biology.CancerGenomics.PoissonDNdS`:
fix a neutral parameter `θ` (`ω ≡ 1`) and a design `L` positive in every cell. As the site
counts `m • L` grow with `m → ∞`, the likelihood ratio statistic of the test with one ratio
for the truncating substitutions converges in distribution to the chi-square law with `2`
degrees of freedom, the number of free ratios (`ω_m` and `ω_n = ω_e`)
that the alternative adds to the neutral hypothesis. This is the calibration of the source's
test for selection with `2` degrees of freedom.

The standardized counts converge to a standard Gaussian vector. In these coordinates the null
log-mean shifts form the row-effect subspace, and the alternative adds a missense effect and a
shared truncating effect. On bounded sets of standardized counts, the centered supremum of the
log-likelihood over either subspace is asymptotic to half the squared norm of the projection.
Cochran's theorem gives the law of the squared projection onto the two added dimensions.

## References

* I. Martincorena, K. M. Raine, M. Gerstung et al., "Universal Patterns of Selection in Cancer
  and Somatic Tissues", Cell 171 (2017) 1029–1041.e21, <https://doi.org/10.1016/j.cell.2017.09.042>
  (PMC5720395), STAR Methods, "Likelihood ratio tests for the inference of selection".
* S. S. Wilks, "The large-sample distribution of the likelihood ratio for testing composite
  hypotheses", Ann. Math. Statist. 9 (1938) 60–62.
-/

open MeasureTheory ProbabilityTheory Filter
open Domains.Biology.CancerGenomics.PoissonDNdS

@[expose] public section

namespace WantedExt.Biology.CancerGenomics.PoissonDNdSWanted

open scoped Topology NNReal
open Asymptotics

private lemma mean_nsmul {ι : Type*} {i₀ : ι} (L : ι × Impact → ℕ) (θ : Params ι i₀)
    (m : ℕ) (c : ι × Impact) :
    mean (m • L) θ c = (m : ℝ) * mean L θ c := by
  change θ.t * θ.r c.1 * ((m * L c : ℕ) : ℝ) * θ.ω c.2 =
    (m : ℝ) * (θ.t * θ.r c.1 * (L c : ℝ) * θ.ω c.2)
  rw [Nat.cast_mul]
  ring

private noncomputable def standardizedCounts {J : Type*} [Fintype J]
    (μ : J → ℝ) (m : ℕ) (n : J → ℕ) : EuclideanSpace ℝ J :=
  WithLp.toLp 2 fun j => ((n j : ℝ) - m * μ j) / (√(m : ℝ) * √(μ j))

private lemma exp_remainder_complex :
    (fun u : ℂ => Complex.exp u - 1 - u - u ^ 2 / 2) =o[𝓝 0] (fun u => u ^ 2) := by
  refine (Complex.exp_sub_sum_range_succ_isLittleO_pow 2).congr_left fun u => ?_
  norm_num [Finset.sum_range_succ]
  ring

private lemma tendsto_centeredPoisson_exponent {a : ℝ} (ha : 0 < a) (t : ℝ) :
    Tendsto (fun m : ℕ =>
      let u : ℂ := ((t / (√(m : ℝ) * √a) : ℝ) : ℂ) * Complex.I
      (((m : ℝ) * a : ℝ) : ℂ) * (Complex.exp u - 1 - u))
      atTop (𝓝 (-((t : ℂ) ^ 2) / 2)) := by
  let u (m : ℕ) : ℂ := ((t / (√(m : ℝ) * √a) : ℝ) : ℂ) * Complex.I
  have hs : Tendsto (fun m : ℕ => (√(m : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hu : Tendsto u atTop (𝓝 0) := by
    have h := Complex.continuous_ofReal.continuousAt.tendsto.comp
      (hs.mul_const (t / √a))
    have h' := h.mul_const Complex.I
    simpa [u, div_eq_mul_inv, mul_inv, mul_assoc, mul_left_comm, mul_comm] using h'
  have herr := (exp_remainder_complex.comp_tendsto hu).tendsto_div_nhds_zero
  have hsq : ∀ᶠ m : ℕ in atTop,
      (((m : ℝ) * a : ℝ) : ℂ) * u m ^ 2 = -((t : ℂ) ^ 2) := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    have hm0 : ((√(m : ℝ) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 hm').ne'
    have ha0 : ((√a : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 ha).ne'
    have hmsq : ((√(m : ℝ) : ℝ) : ℂ) ^ 2 = ((m : ℝ) : ℂ) := by
      exact_mod_cast Real.sq_sqrt hm'.le
    have hasq : ((√a : ℝ) : ℂ) ^ 2 = (a : ℂ) := by
      exact_mod_cast Real.sq_sqrt ha.le
    simp only [u, Complex.ofReal_div, Complex.ofReal_mul, mul_pow, Complex.I_sq]
    field_simp [hm0, ha0]
    ring_nf
    rw [hmsq, hasq]
    ring
  change Tendsto (fun m : ℕ => (((m : ℝ) * a : ℝ) : ℂ) *
    (Complex.exp (u m) - 1 - u m)) atTop _
  have h := ((herr.add_const (1 / 2)).const_mul (-((t : ℂ) ^ 2)))
  rw [zero_add, mul_one_div] at h
  refine h.congr' ?_
  filter_upwards [hsq] with m hm
  by_cases hu0 : u m = 0
  · rw [hu0, pow_two, mul_zero] at hm
    simp [hu0, ← hm]
  · rw [← hm]
    change (((m : ℝ) * a : ℝ) : ℂ) * u m ^ 2 *
      ((Complex.exp (u m) - 1 - u m - u m ^ 2 / 2) / u m ^ 2 + 1 / 2) = _
    field_simp
    ring

private lemma charFun_standardizedPoisson (a : ℝ) (ha : 0 ≤ a) (m : ℕ) (t : ℝ) :
    charFun ((poissonMeasure ((m : ℝ) * a).toNNReal).map
      (fun k : ℕ => ((k : ℝ) - m * a) / (√(m : ℝ) * √a))) t =
    Complex.exp ((((m : ℝ) * a : ℝ) : ℂ) *
      (Complex.exp (((t / (√(m : ℝ) * √a) : ℝ) : ℂ) * Complex.I) - 1 -
        (((t / (√(m : ℝ) * √a) : ℝ) : ℂ) * Complex.I))) := by
  let b : ℝ := √(m : ℝ) * √a
  let r : ℝ := (m : ℝ) * a
  have hr : 0 ≤ r := mul_nonneg (Nat.cast_nonneg m) ha
  have heq : (fun k : ℕ => ((k : ℝ) - r) / b) =
      (fun x : ℝ => x + -(b⁻¹ * r)) ∘ (fun k : ℕ => b⁻¹ * (k : ℝ)) := by
    ext k
    simp [div_eq_mul_inv]
    ring
  change charFun ((poissonMeasure r.toNNReal).map (fun k : ℕ => ((k : ℝ) - r) / b)) t =
    Complex.exp ((r : ℂ) * (Complex.exp ((↑(t / b) : ℂ) * Complex.I) - 1 -
      (↑(t / b) : ℂ) * Complex.I))
  rw [heq, ← Measure.map_map (by fun_prop) (by fun_prop), charFun_map_add_const,
    charFun_map_mul_comp AEMeasurable.of_discrete, charFun_map_cast_poissonMeasure,
    Real.coe_toNNReal _ hr, ← Complex.exp_add]
  congr 1
  simp only [Real.inner_apply, div_eq_mul_inv, Complex.ofReal_mul, Complex.ofReal_neg]
  rw [mul_comm (↑b⁻¹ : ℂ) (t : ℂ)]
  ring

private lemma tendstoInDistribution_standardizedCounts {ι : Type*} [Fintype ι] {i₀ : ι}
    (L : ι × Impact → ℕ) (hL : ∀ c, L c ≠ 0) (θ : Params ι i₀) :
    TendstoInDistribution (standardizedCounts (mean L θ)) atTop
      (id : EuclideanSpace ℝ (ι × Impact) → _) (fun m => countLaw (m • L) θ)
      (stdGaussian _) := by
  classical
  refine TendstoInDistribution.of_tendsto_charFun (fun _ => .of_discrete)
    measurable_id.aemeasurable fun t => ?_
  simp only [Measure.map_id, charFun_stdGaussian, ← Complex.ofReal_pow,
    EuclideanSpace.real_norm_sq_eq]
  let X (m : ℕ) (c : ι × Impact) (k : ℕ) : ℝ :=
    ((k : ℝ) - m * mean L θ c) / (√(m : ℝ) * √(mean L θ c))
  have hprod (m : ℕ) :
      charFun ((countLaw (m • L) θ).map (standardizedCounts (mean L θ) m)) t =
        ∏ c, charFun ((poissonMeasure ((m : ℝ) * mean L θ c).toNNReal).map (X m c)) (t c) := by
    rw [countLaw]
    simp_rw [mean_nsmul]
    let μ (c : ι × Impact) := poissonMeasure ((m : ℝ) * mean L θ c).toNNReal
    have h := (iIndepFun_iff_charFun_pi
      (X := fun c (ω : ι × Impact → ℕ) => X m c (ω c))
      (P := Measure.pi μ) (fun _ => AEMeasurable.of_discrete)).1
      (iIndepFun_pi (fun _ => AEMeasurable.of_discrete)) t
    change charFun ((Measure.pi μ).map (fun ω => WithLp.toLp 2 fun c => X m c (ω c))) t = _
    rw [h]
    refine Finset.prod_congr rfl fun c _ => ?_
    have hm : Measurable (X m c) := .of_discrete
    rw [show (fun ω : ι × Impact → ℕ => X m c (ω c)) = X m c ∘ (fun ω => ω c) from rfl,
      ← Measure.map_map hm (measurable_pi_apply c), (measurePreserving_eval μ c).map_eq]
  simp_rw [hprod]
  have hlim (c : ι × Impact) :
      Tendsto (fun m : ℕ => charFun
        ((poissonMeasure ((m : ℝ) * mean L θ c).toNNReal).map (X m c)) (t c))
        atTop (𝓝 (Complex.exp (-((t c : ℂ) ^ 2) / 2))) := by
    simp only [X, charFun_standardizedPoisson _ (mean_nonneg L θ c)]
    exact Complex.continuous_exp.continuousAt.tendsto.comp
      (tendsto_centeredPoisson_exponent ((mean_pos_iff L θ c).2 (hL c)) (t c))
  convert tendsto_finsetProd Finset.univ (fun c _ => hlim c) using 1
  rw [← Complex.exp_sum]
  congr 1
  simp [Finset.sum_div, Complex.ofReal_sum, Complex.ofReal_pow, neg_div]

section LogMeanSpaces

variable {ι : Type*} {i₀ : ι}

private def impactTerm (b : Fin 2 → ℝ) : Impact → ℝ
  | .synonymous => 0
  | .missense => b 0
  | .nonsense | .essentialSplice => b 1

private noncomputable def truncatingDesign (μ : ι × Impact → ℝ) :
    ((ι → ℝ) × (Fin 2 → ℝ)) →ₗ[ℝ] EuclideanSpace ℝ (ι × Impact) where
  toFun β := WithLp.toLp 2 fun c => √(μ c) * (β.1 c.1 + impactTerm β.2 c.2)
  map_add' β γ := by
    ext ⟨i, k⟩
    change √(μ (i, k)) * ((β.1 i + γ.1 i) + impactTerm (β.2 + γ.2) k) =
      √(μ (i, k)) * (β.1 i + impactTerm β.2 k) + √(μ (i, k)) * (γ.1 i + impactTerm γ.2 k)
    cases k <;> simp only [impactTerm, Pi.add_apply] <;> ring
  map_smul' r β := by
    ext ⟨i, k⟩
    change √(μ (i, k)) * (r * β.1 i + impactTerm (r • β.2) k) =
      r * (√(μ (i, k)) * (β.1 i + impactTerm β.2 k))
    cases k <;> simp only [impactTerm, Pi.smul_apply, smul_eq_mul] <;> ring

private noncomputable def neutralDesign (μ : ι × Impact → ℝ) :
    (ι → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (ι × Impact) :=
  truncatingDesign μ ∘ₗ LinearMap.inl ℝ (ι → ℝ) (Fin 2 → ℝ)

private lemma truncatingDesign_injective {μ : ι × Impact → ℝ} (hμ : ∀ c, 0 < μ c) (i₀ : ι) :
    Function.Injective (truncatingDesign μ) := by
  intro β γ h
  have hcell (i : ι) (k : Impact) : β.1 i + impactTerm β.2 k = γ.1 i + impactTerm γ.2 k :=
    mul_left_cancel₀ (Real.sqrt_pos.2 (hμ (i, k))).ne'
      (congrArg (fun z : EuclideanSpace ℝ (ι × Impact) => z (i, k)) h)
  have hr : β.1 = γ.1 := funext fun i => by simpa [impactTerm] using hcell i .synonymous
  refine Prod.ext hr (funext fun j => ?_)
  fin_cases j
  · simpa [hr, impactTerm] using hcell i₀ .missense
  · simpa [hr, impactTerm] using hcell i₀ .nonsense

private lemma neutralDesign_range_le (μ : ι × Impact → ℝ) :
    LinearMap.range (neutralDesign μ) ≤ LinearMap.range (truncatingDesign μ) := by
  intro x hx
  obtain ⟨a, rfl⟩ := hx
  exact ⟨(a, 0), rfl⟩

private lemma finrank_logMean_difference [Fintype ι] {μ : ι × Impact → ℝ}
    (hμ : ∀ c, 0 < μ c) (i₀ : ι) :
    Module.finrank ℝ ((LinearMap.range (neutralDesign μ))ᗮ ⊓
      LinearMap.range (truncatingDesign μ) : Submodule ℝ (EuclideanSpace ℝ (ι × Impact))) = 2 := by
  classical
  have ht := truncatingDesign_injective hμ i₀
  have hn : Function.Injective (neutralDesign μ) := fun a b hab =>
    congrArg Prod.fst (ht (show truncatingDesign μ (a, 0) = truncatingDesign μ (b, 0) from hab))
  apply Submodule.finrank_add_inf_finrank_orthogonal' (neutralDesign_range_le μ)
  rw [← (LinearEquiv.ofInjective _ hn).finrank_eq, ← (LinearEquiv.ofInjective _ ht).finrank_eq,
    Module.finrank_prod]
  simp [Module.finrank_fintype_fun_eq_card]

private noncomputable def shiftedParams (θ : Params ι i₀) (a : ι → ℝ) (b : Fin 2 → ℝ) :
    Params ι i₀ where
  t := θ.t * θ.r i₀ * Real.exp (a i₀)
  r i := θ.t * θ.r i * Real.exp (a i) / (θ.t * θ.r i₀ * Real.exp (a i₀))
  ω k := Real.exp (impactTerm b k)
  t_pos := mul_pos (mul_pos θ.t_pos (θ.r_pos _)) (Real.exp_pos _)
  r_pos i := div_pos (mul_pos (mul_pos θ.t_pos (θ.r_pos i)) (Real.exp_pos _))
    (mul_pos (mul_pos θ.t_pos (θ.r_pos _)) (Real.exp_pos _))
  r_ref := div_self (mul_pos (mul_pos θ.t_pos (θ.r_pos _)) (Real.exp_pos _)).ne'
  ω_pos _ := Real.exp_pos _
  ω_syn := Real.exp_zero

private lemma shiftedParams_truncating (θ : Params ι i₀) (a : ι → ℝ) (b : Fin 2 → ℝ) :
    shiftedParams θ a b ∈ truncating :=
  (mem_truncating_iff _).2 rfl

private lemma shiftedParams_neutral (θ : Params ι i₀) (a : ι → ℝ) :
    shiftedParams θ a 0 ∈ neutral := by
  apply (mem_neutral_iff _).2
  intro k
  cases k <;> simp [shiftedParams, impactTerm]

private lemma mean_shiftedParams (L : ι × Impact → ℕ) {θ : Params ι i₀} (hθ : θ ∈ neutral)
    (a : ι → ℝ) (b : Fin 2 → ℝ) (c : ι × Impact) :
    mean L (shiftedParams θ a b) c = mean L θ c * Real.exp (a c.1 + impactTerm b c.2) := by
  have ht : (shiftedParams θ a b).t ≠ 0 := (shiftedParams θ a b).t_pos.ne'
  simp only [mean, (mem_neutral_iff θ).1 hθ, mul_one, Real.exp_add]
  have hr : (shiftedParams θ a b).t * (shiftedParams θ a b).r c.1 =
      θ.t * θ.r c.1 * Real.exp (a c.1) := by
    change (shiftedParams θ a b).t * (_ / (shiftedParams θ a b).t) = _
    rw [mul_comm, div_mul_cancel₀ _ ht]
  rw [hr]
  change _ * Real.exp (impactTerm b c.2) = _
  ring

private lemma exists_mean_eq_exp_of_truncating (L : ι × Impact → ℕ) {θ θ' : Params ι i₀}
    (hθ : θ ∈ neutral) (hθ' : θ' ∈ truncating) :
    ∃ (a : ι → ℝ) (b : Fin 2 → ℝ), ∀ c,
      mean L θ' c = mean L θ c * Real.exp (a c.1 + impactTerm b c.2) := by
  let a (i : ι) := Real.log (θ'.t * θ'.r i / (θ.t * θ.r i))
  let b : Fin 2 → ℝ := ![Real.log (θ'.ω .missense), Real.log (θ'.ω .nonsense)]
  refine ⟨a, b, fun c => ?_⟩
  have ha := Real.exp_log (div_pos (mul_pos θ'.t_pos (θ'.r_pos c.1))
    (mul_pos θ.t_pos (θ.r_pos c.1)))
  have hb (k : Impact) : Real.exp (impactTerm b k) = θ'.ω k := by
    cases k <;> simp [impactTerm, b, θ'.ω_syn, Real.exp_log (θ'.ω_pos _),
      (mem_truncating_iff θ').1 hθ']
  rw [Real.exp_add, hb]
  unfold a
  rw [ha]
  simp only [mean, (mem_neutral_iff θ).1 hθ, mul_one]
  field_simp [θ.t_pos.ne', (θ.r_pos c.1).ne']

private lemma exists_mean_eq_exp_of_neutral (L : ι × Impact → ℕ) {θ θ' : Params ι i₀}
    (hθ : θ ∈ neutral) (hθ' : θ' ∈ neutral) :
    ∃ a : ι → ℝ, ∀ c,
      mean L θ' c = mean L θ c * Real.exp (a c.1 + impactTerm 0 c.2) := by
  refine ⟨fun i => Real.log (θ'.t * θ'.r i / (θ.t * θ.r i)), fun c => ?_⟩
  have hb : impactTerm 0 c.2 = 0 := by cases c.2 <;> rfl
  rw [hb, add_zero, Real.exp_log (div_pos (mul_pos θ'.t_pos (θ'.r_pos c.1))
    (mul_pos θ.t_pos (θ.r_pos c.1)))]
  simp only [mean, (mem_neutral_iff θ).1 hθ, (mem_neutral_iff θ').1 hθ', mul_one]
  field_simp [θ.t_pos.ne', (θ.r_pos c.1).ne']

end LogMeanSpaces

section QuadraticApproximation

open scoped RealInnerProductSpace

private noncomputable def cellGain (b z x : ℝ) : ℝ :=
  z * x - b ^ 2 * (Real.exp (x / b) - 1 - x / b)

private lemma exists_cellGain_bounds {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 4) :
    ∃ δ > 0, ∀ {b p : ℝ}, 0 < b → |p / b| < δ →
      (1 / 2 - η) * p ^ 2 ≤ cellGain b p p ∧
      ∀ x : ℝ, cellGain b p x ≤ (1 / 2 + 2 * η) * p ^ 2 := by
  have h : (fun u : ℝ => Real.exp u - 1 - u - u ^ 2 / 2) =o[𝓝 0] (fun u => u ^ 2) := by
    refine (Real.exp_sub_sum_range_succ_isLittleO_pow 2).congr_left fun u => ?_
    norm_num [Finset.sum_range_succ]
    ring
  have hlocal := (isLittleO_iff.mp h) hη
  rw [Metric.eventually_nhds_iff] at hlocal
  obtain ⟨r, hr, hbound⟩ := hlocal
  have htaylor {u : ℝ} (hu : |u| < r) :
      |Real.exp u - 1 - u - u ^ 2 / 2| ≤ η * u ^ 2 := by
    simpa [Real.dist_eq, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg u)] using
      hbound (by simpa [Real.dist_eq] using hu : dist u 0 < r)
  have hc : ContinuousAt (fun u : ℝ => Real.log (1 + u)) 0 :=
    Real.continuousAt_log (by norm_num : 1 + (0 : ℝ) ≠ 0) |>.comp (by fun_prop)
  rw [Metric.continuousAt_iff] at hc
  obtain ⟨d, hd, hlog⟩ := hc r hr
  refine ⟨min r (min d 1), lt_min hr (lt_min hd one_pos), fun {b p} hb hp => ?_⟩
  have hpt := htaylor (lt_of_lt_of_le hp (min_le_left ..))
  have hpd : |p / b| < d := hp.trans_le ((min_le_right ..).trans (min_le_left ..))
  have hp1 : |p / b| < 1 := hp.trans_le ((min_le_right ..).trans (min_le_right ..))
  have hpos : 0 < 1 + p / b := by linarith [(abs_lt.1 hp1).1]
  let v := Real.log (1 + p / b)
  have hvt : |v| < r := by
    simpa only [v, Real.dist_eq, sub_zero, add_zero, Real.log_one] using
      hlog (by simpa only [Real.dist_eq, sub_zero] using hpd : dist (p / b) 0 < d)
  have hscale (x : ℝ) : b ^ 2 * (x / b) ^ 2 = x ^ 2 := by
    rw [div_pow, mul_comm, div_mul_cancel₀ _ (pow_ne_zero _ hb.ne')]
  constructor
  · unfold cellGain
    have hle := mul_le_mul_of_nonneg_left (abs_le.1 hpt).2 (sq_nonneg b)
    rw [mul_left_comm (b ^ 2) η, hscale] at hle
    nlinarith only [hle, hscale p]
  · intro x
    -- The projected score `p` gives a cellwise maximizer at `b * v`.
    have hv : Real.exp v = 1 + p / b := Real.exp_log hpos
    have hvb : (b * v) / b = v := by field_simp
    have hsupport := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (x / b - v))
      (Real.exp_pos v).le
    rw [← Real.exp_add, show v + (x / b - v) = x / b by ring, hv] at hsupport
    have hcancel : b ^ 2 * (p / b * (x / b - v)) = p * (x - b * v) := by
      field_simp
    have hmax : cellGain b p x ≤ cellGain b p (b * v) := by
      unfold cellGain
      rw [hvb, hv]
      nlinarith only [mul_le_mul_of_nonneg_left hsupport (sq_nonneg b), hcancel]
    refine hmax.trans ?_
    have hlow := mul_le_mul_of_nonneg_left (abs_le.1 (htaylor hvt)).1 (sq_nonneg b)
    have hquad : cellGain b p (b * v) ≤ p * (b * v) - (1 / 2 - η) * (b * v) ^ 2 := by
      unfold cellGain
      rw [hvb]
      nlinarith only [hlow]
    refine hquad.trans ?_
    have hηsq := mul_nonneg hη.le (sub_nonneg.mpr hη')
    have h := mul_nonneg (sq_nonneg p) (show 0 ≤ η - 4 * η ^ 2 by nlinarith only [hηsq])
    have hden : 0 < 1 - 2 * η := by linarith
    apply (le_of_mul_le_mul_left _ hden)
    nlinarith only [mul_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      (sq_nonneg ((1 - 2 * η) * (b * v) - p)), h]

private noncomputable def subspaceGain {J : Type*} [Fintype J] (b : J → ℝ)
    (K : Submodule ℝ (EuclideanSpace ℝ J)) (z : EuclideanSpace ℝ J) : ℝ :=
  sSup ((fun x : EuclideanSpace ℝ J => ∑ j, cellGain (b j) (z j) (x j)) '' (K : Set _))

private lemma subspaceGain_bounds {J : Type*} [Fintype J] {η : ℝ} (hη : 0 < η)
    (hη' : η ≤ 1 / 4) :
    ∃ δ > 0, ∀ (b : J → ℝ) (K : Submodule ℝ (EuclideanSpace ℝ J)) (z : EuclideanSpace ℝ J),
      (∀ j, 0 < b j) → (∀ j, ‖z‖ / b j < δ) →
      |subspaceGain b K z - ‖K.starProjection z‖ ^ 2 / 2| ≤ 2 * η * ‖z‖ ^ 2 := by
  obtain ⟨δ, hδ, hcell⟩ := exists_cellGain_bounds hη hη'
  refine ⟨δ, hδ, fun b K z hb hsmall => ?_⟩
  let p := K.starProjection z
  have hp (j : J) : |p j / b j| < δ := by
    rw [abs_div, abs_of_pos (hb j)]
    refine lt_of_le_of_lt (div_le_div_of_nonneg_right ?_ (hb j).le) (hsmall j)
    have hcoord : |p j| ≤ ‖p‖ := by
      rw [← sq_le_sq₀ (abs_nonneg _) (norm_nonneg _), sq_abs, EuclideanSpace.real_norm_sq_eq]
      exact Finset.single_le_sum (f := fun j => p j ^ 2) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ j)
    exact hcoord.trans (K.norm_starProjection_apply_le z)
  -- Only the projection of the score contributes to the linear term on the subspace.
  have hreplace {x : EuclideanSpace ℝ J} (hx : x ∈ K) :
      ∑ j, cellGain (b j) (z j) (x j) = ∑ j, cellGain (b j) (p j) (x j) := by
    have h : ⟪z, x⟫ = ⟪p, x⟫ := by
      rw [Submodule.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.2 hx]
    have hsum : ∑ j, z j * x j = ∑ j, p j * x j := by
      simpa [PiLp.inner_apply, RCLike.inner_apply, mul_comm] using h
    simp only [cellGain, Finset.sum_sub_distrib, hsum]
  have hup (x : EuclideanSpace ℝ J) (hx : x ∈ K) :
      ∑ j, cellGain (b j) (z j) (x j) ≤ (1 / 2 + 2 * η) * ‖p‖ ^ 2 := by
    rw [hreplace hx, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => (hcell (hb j) (hp j)).2 (x j)
  have hmem : p ∈ K := K.starProjection_apply_mem z
  have hbelow : (1 / 2 - η) * ‖p‖ ^ 2 ≤ ∑ j, cellGain (b j) (z j) (p j) := by
    rw [hreplace hmem, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => (hcell (hb j) (hp j)).1
  have hset : BddAbove ((fun x : EuclideanSpace ℝ J => ∑ j, cellGain (b j) (z j) (x j)) ''
      (K : Set _)) := ⟨_, Set.forall_mem_image.2 hup⟩
  have hmin : (1 / 2 - η) * ‖p‖ ^ 2 ≤ subspaceGain b K z :=
    hbelow.trans (le_csSup hset ⟨p, hmem, rfl⟩)
  have hmax : subspaceGain b K z ≤ (1 / 2 + 2 * η) * ‖p‖ ^ 2 :=
    csSup_le ⟨_, p, hmem, rfl⟩ (Set.forall_mem_image.2 hup)
  have hnorm : ‖p‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    gcongr
    exact K.norm_starProjection_apply_le z
  change |subspaceGain b K z - ‖p‖ ^ 2 / 2| ≤ _
  rw [abs_le]
  constructor <;> nlinarith only [hmax, hmin, mul_le_mul_of_nonneg_left hnorm hη.le,
    mul_nonneg hη.le (sq_nonneg ‖z‖)]

private lemma norm_sq_starProjection_sub {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {S T : Submodule ℝ E}
    (hST : S ≤ T) (z : E) :
    ‖T.starProjection z‖ ^ 2 - ‖S.starProjection z‖ ^ 2 =
      ‖(Sᗮ ⊓ T : Submodule ℝ E).starProjection z‖ ^ 2 := by
  have he : S.starProjection (T.starProjection z) = S.starProjection z :=
    DFunLike.congr_fun (Submodule.starProjection_comp_starProjection_of_le hST) z
  have hp : (Sᗮ ⊓ T : Submodule ℝ E).starProjection z =
      T.starProjection z - S.starProjection z := by
    apply Submodule.eq_starProjection_of_mem_orthogonal
    · exact ⟨he ▸ S.sub_starProjection_mem_orthogonal (T.starProjection z),
        T.sub_mem (T.starProjection_apply_mem z) (hST (S.starProjection_apply_mem z))⟩
    · rw [show z - (T.starProjection z - S.starProjection z) =
        (z - T.starProjection z) + S.starProjection z by abel]
      exact Submodule.add_mem _
        (Submodule.orthogonal_le inf_le_right (T.sub_starProjection_mem_orthogonal z))
        (Submodule.orthogonal_le inf_le_left
          (S.le_orthogonal_orthogonal (S.starProjection_apply_mem z)))
  have hpy := S.norm_sq_eq_add_norm_sq_starProjection (T.starProjection z)
  rw [he, Submodule.starProjection_orthogonal_val, he] at hpy
  rw [hp]
  linarith only [hpy]

end QuadraticApproximation

section LikelihoodRatio

variable {ι : Type*} [Fintype ι] {i₀ : ι}

private lemma logLik_sub_eq_sum_cellGain {L : ι × Impact → ℕ}
    {θ θ' : Params ι i₀} {m : ℕ} (hm : 0 < m) (hL : ∀ c, L c ≠ 0)
    (n : ι × Impact → ℕ) (x : EuclideanSpace ℝ (ι × Impact))
    (h : ∀ c, mean L θ' c = mean L θ c *
      Real.exp (x c / (√(m : ℝ) * √(mean L θ c)))) :
    logLik (m • L) n θ' - logLik (m • L) n θ =
      ∑ c, cellGain (√(m : ℝ) * √(mean L θ c)) (standardizedCounts (mean L θ) m n c) (x c) := by
  classical
  unfold logLik MathlibExt.Probability.Statistics.PoissonLikelihood.poissonLogLik
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  let μ := mean L θ c
  let b := √(m : ℝ) * √μ
  have hμ : 0 < μ := (mean_pos_iff L θ c).2 (hL c)
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hb2 : b ^ 2 = (m : ℝ) * μ := by
    dsimp [b]
    rw [mul_pow, Real.sq_sqrt hm'.le, Real.sq_sqrt hμ.le]
  have hlog : Real.log ((m : ℝ) * (μ * Real.exp (x c / b))) =
      Real.log ((m : ℝ) * μ) + x c / b := by
    rw [← mul_assoc, Real.log_mul (mul_pos hm' hμ).ne' (Real.exp_pos _).ne', Real.log_exp]
  simp only [mean_nsmul, h c]
  change _ * Real.log ((m : ℝ) * (μ * Real.exp (x c / b))) - _ - _ -
    (_ * Real.log ((m : ℝ) * μ) - _ - _) = cellGain b (((n c : ℝ) - m * μ) / b) (x c)
  rw [hlog, cellGain, hb2]
  ring

private lemma logLik_sup_sub_eq_subspaceGain {B : Type*} [AddCommMonoid B] [Module ℝ B]
    {L : ι × Impact → ℕ} {θ : Params ι i₀} {m : ℕ} (hm : 0 < m) (hL : ∀ c, L c ≠ 0)
    (n : ι × Impact → ℕ) {H : Set (Params ι i₀)} (hθ : θ ∈ H)
    (D : B →ₗ[ℝ] EuclideanSpace ℝ (ι × Impact)) (f : B → ι × Impact → ℝ)
    (hD : ∀ β c, D β c = √(mean L θ c) * f β c)
    (hforward : ∀ θ' ∈ H, ∃ β, ∀ c, mean L θ' c = mean L θ c * Real.exp (f β c))
    (hbackward : ∀ β, ∃ θ' ∈ H, ∀ c, mean L θ' c = mean L θ c * Real.exp (f β c)) :
    sSup (logLik (m • L) n '' H) - logLik (m • L) n θ =
      subspaceGain (fun c => √(m : ℝ) * √(mean L θ c)) (LinearMap.range D)
        (standardizedCounts (mean L θ) m n) := by
  let b (c : ι × Impact) : ℝ := √(m : ℝ) * √(mean L θ c)
  let gain (x : EuclideanSpace ℝ (ι × Impact)) : ℝ :=
    ∑ c, cellGain (b c) (standardizedCounts (mean L θ) m n c) (x c)
  let ℓ : Params ι i₀ → ℝ := logLik (m • L) n
  let shift (β : B) := √(m : ℝ) • D β
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hb (c : ι × Impact) : 0 < b c :=
    mul_pos (Real.sqrt_pos.2 hm') (Real.sqrt_pos.2 ((mean_pos_iff L θ c).2 (hL c)))
  have hform (β : B) (c : ι × Impact) : shift β c / b c = f β c := by
    change √(m : ℝ) * D β c / b c = _
    rw [hD]
    rw [← mul_assoc]
    exact mul_div_cancel_left₀ _ (hb c).ne'
  have hgain (θ' : Params ι i₀) (β : B)
      (h : ∀ c, mean L θ' c = mean L θ c * Real.exp (f β c)) :
      ℓ θ' - ℓ θ = gain (shift β) := by
    exact logLik_sub_eq_sum_cellGain hm hL n _ fun c => by rw [hform, h c]
  have hset : (fun θ' => ℓ θ' - ℓ θ) '' H = gain '' (LinearMap.range D : Set _) := by
    ext y
    constructor
    · rintro ⟨θ', hθ', rfl⟩
      obtain ⟨β, hβ⟩ := hforward θ' hθ'
      exact ⟨shift β, (LinearMap.range D).smul_mem _ ⟨β, rfl⟩, (hgain θ' β hβ).symm⟩
    · rintro ⟨x, ⟨β, rfl⟩, rfl⟩
      let γ := (√(m : ℝ))⁻¹ • β
      obtain ⟨θ', hθ', hγ⟩ := hbackward γ
      refine ⟨θ', hθ', (hgain θ' γ hγ).trans ?_⟩
      rw [show shift γ = D β by
        simp [shift, γ, smul_smul, (Real.sqrt_pos.2 hm').ne']]
  have hcompatible : Compatible (m • L) n := fun c hc => by
    have hpos : 0 < (m • L) c := Nat.mul_pos hm (Nat.pos_of_ne_zero (hL c))
    exact (hpos.ne' hc).elim
  let e : ℝ ≃o ℝ := OrderIso.addRight (-ℓ θ)
  have he := e.map_csSup' (Set.Nonempty.image ℓ ⟨θ, hθ⟩) (bddAbove_logLik_image hcompatible H)
  change sSup (ℓ '' H) + -ℓ θ = sSup (e '' (ℓ '' H)) at he
  rw [Set.image_image] at he
  change sSup (ℓ '' H) - ℓ θ = _
  exact he.trans (congrArg sSup (show (e ∘ ℓ) '' H = gain '' (LinearMap.range D : Set _) by
    simpa only [e, Function.comp_def, OrderIso.addRight_apply, ← sub_eq_add_neg] using hset))

private lemma lrtStatistic_eq_subspaceGains {L : ι × Impact → ℕ}
    {θ : Params ι i₀} (hθ : θ ∈ neutral) {m : ℕ} (hm : 0 < m) (hL : ∀ c, L c ≠ 0)
    (n : ι × Impact → ℕ) :
    lrtStatistic (m • L) n (neutral (i₀ := i₀)) truncating =
      2 * (subspaceGain (fun c => √(m : ℝ) * √(mean L θ c))
          (LinearMap.range (truncatingDesign (mean L θ))) (standardizedCounts (mean L θ) m n) -
        subspaceGain (fun c => √(m : ℝ) * √(mean L θ c))
          (LinearMap.range (neutralDesign (mean L θ))) (standardizedCounts (mean L θ) m n)) := by
  have ht := logLik_sup_sub_eq_subspaceGain hm hL n (neutral_subset_truncating hθ)
    (truncatingDesign (mean L θ)) (fun β c => β.1 c.1 + impactTerm β.2 c.2)
    (fun _ _ => rfl)
    (fun θ' hθ' => by
      obtain ⟨a, b, h⟩ := exists_mean_eq_exp_of_truncating L hθ hθ'
      exact ⟨(a, b), h⟩)
    (fun β => ⟨shiftedParams θ β.1 β.2, shiftedParams_truncating θ β.1 β.2,
      mean_shiftedParams L hθ β.1 β.2⟩)
  have hn := logLik_sup_sub_eq_subspaceGain hm hL n hθ
    (neutralDesign (mean L θ)) (fun a c => a c.1 + impactTerm 0 c.2)
    (fun _ _ => rfl) (fun _ => exists_mean_eq_exp_of_neutral L hθ)
    (fun a => ⟨shiftedParams θ a 0, shiftedParams_neutral θ a, mean_shiftedParams L hθ a 0⟩)
  rw [lrtStatistic, ← ht, ← hn]
  ring

end LikelihoodRatio

private lemma tendstoInDistribution_of_uniformApproxOnBalls
    {Ω E : Type*} [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    {P : ℕ → Measure Ω} [∀ m, IsProbabilityMeasure (P m)]
    {Q : Measure E} [IsProbabilityMeasure Q]
    {X : ℕ → Ω → E} {Y : ℕ → Ω → ℝ} {q : E → ℝ}
    (hX : TendstoInDistribution X atTop id P Q) (hq : Continuous q)
    (htight : IsTightMeasureSet (Set.range fun m => (P m).map (X m)))
    (happrox : ∀ R > 0, ∀ ε > 0, ∀ᶠ m in atTop, ∀ ω, ‖X m ω‖ ≤ R →
      |Y m ω - q (X m ω)| ≤ ε) :
    TendstoInDistribution Y atTop q P Q := by
  have hqX : TendstoInDistribution (fun m => q ∘ X m) atTop q P Q :=
    hX.continuous_comp hq
  refine ⟨fun _ => .of_discrete, hq.measurable.aemeasurable, ?_⟩
  apply tendsto_iff_forall_lipschitz_integral_tendsto.2
  rintro F ⟨C, hC⟩ ⟨ℓ, hℓ⟩
  have hC0 : 0 ≤ C := by simpa using hC (0 : ℝ) 0
  have hnorm (x : ℝ) : ‖F x‖ ≤ ‖F 0‖ + C := by
    calc
      ‖F x‖ = ‖F x - F 0 + F 0‖ := by rw [sub_add_cancel]
      _ ≤ ‖F x - F 0‖ + ‖F 0‖ := norm_add_le _ _
      _ ≤ ‖F 0‖ + C := by
        rw [← dist_eq_norm, add_comm ‖F 0‖ C]
        exact add_le_add (hC x 0) le_rfl
  have h₁ (m : ℕ) : Integrable (fun ω => F (Y m ω)) (P m) := by
    apply Integrable.of_bound (C := ‖F 0‖ + C) Measurable.of_discrete.aestronglyMeasurable
    exact ae_of_all _ fun ω => hnorm (Y m ω)
  have h₂ (m : ℕ) : Integrable (fun ω => F (q (X m ω))) (P m) := by
    apply Integrable.of_bound (C := ‖F 0‖ + C) Measurable.of_discrete.aestronglyMeasurable
    exact ae_of_all _ fun ω => hnorm (q (X m ω))
  have hdiff : Tendsto (fun m => ∫ ω, F (Y m ω) - F (q (X m ω)) ∂(P m)) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    let δ : ℝ := ε / (4 * (1 + C))
    let α : ℝ := ε / (4 * (1 + (ℓ : ℝ)))
    have hδ : 0 < δ := by dsimp [δ]; positivity
    have hα : 0 < α := by dsimp [α]; positivity
    obtain ⟨K, hK, hmass⟩ :=
      isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1 htight
        (ENNReal.ofReal δ) (ENNReal.ofReal_pos.2 hδ)
    obtain ⟨R₀, hR₀⟩ := hK.isBounded.exists_norm_le
    let R := max 1 R₀
    have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    filter_upwards [happrox R hR α hα] with m hm
    let B := {ω | R < ‖X m ω‖}
    have hB : MeasurableSet B := .of_discrete
    have htail : (P m).real B ≤ δ := by
      rw [← ENNReal.toReal_ofReal hδ.le]
      apply ENNReal.toReal_mono ENNReal.ofReal_ne_top
      have hmK := hmass ((P m).map (X m)) ⟨m, rfl⟩
      rw [Measure.map_apply .of_discrete hK.isClosed.measurableSet.compl] at hmK
      have hsub : B ⊆ (X m) ⁻¹' Kᶜ := by
        intro ω hω hωK
        exact (show R < ‖X m ω‖ from hω).not_ge ((hR₀ _ hωK).trans (le_max_right _ _))
      exact (measure_mono hsub).trans hmK
    have hpoint (ω : Ω) :
        ‖F (Y m ω) - F (q (X m ω))‖ ≤ (ℓ : ℝ) * α + B.indicator (fun _ => C) ω := by
      by_cases hω : ω ∈ B
      · rw [Set.indicator_of_mem hω]
        exact (by simpa [← dist_eq_norm] using hC (Y m ω) (q (X m ω)) :
          ‖F (Y m ω) - F (q (X m ω))‖ ≤ C).trans (le_add_of_nonneg_left (by positivity))
      · rw [Set.indicator_of_notMem hω, add_zero]
        have hω' : ‖X m ω‖ ≤ R := le_of_not_gt hω
        exact (hℓ.norm_sub_le _ _).trans (mul_le_mul_of_nonneg_left
          (by simpa [Real.norm_eq_abs] using hm ω hω') ℓ.coe_nonneg)
    have hint := integral_mono ((h₁ m).sub (h₂ m)).norm
      ((integrable_const _).add ((integrable_const C).indicator hB)) hpoint
    change (∫ ω, ‖F (Y m ω) - F (q (X m ω))‖ ∂(P m)) ≤
      ∫ ω, (ℓ : ℝ) * α + B.indicator (fun _ => C) ω ∂(P m) at hint
    rw [integral_add (integrable_const _) ((integrable_const C).indicator hB), integral_const,
      integral_indicator_const _ hB] at hint
    simp only [probReal_univ, smul_eq_mul, one_mul] at hint
    have hα' : (ℓ : ℝ) * α ≤ ε / 4 := by
      calc
        _ ≤ (1 + (ℓ : ℝ)) * α := by gcongr; linarith
        _ = _ := by dsimp [α]; field_simp
    have hδ' : (P m).real B * C ≤ ε / 4 := by
      calc
        _ ≤ δ * C := mul_le_mul_of_nonneg_right htail hC0
        _ ≤ δ * (1 + C) := by gcongr; linarith
        _ = _ := by dsimp [δ]; field_simp
    rw [dist_zero_right]
    exact (norm_integral_le_integral_norm _).trans_lt (hint.trans_lt (by linarith))
  have hlim := tendsto_iff_forall_lipschitz_integral_tendsto.1 hqX.tendsto
    F ⟨C, hC⟩ ⟨ℓ, hℓ⟩
  simp only [ProbabilityMeasure.coe_mk] at hlim ⊢
  simp_rw [integral_map AEMeasurable.of_discrete hℓ.continuous.aestronglyMeasurable] at hlim ⊢
  have hsum := hdiff.add hlim
  simp_rw [integral_sub (h₁ _) (h₂ _), Function.comp_apply, sub_add_cancel, zero_add] at hsum
  exact hsum

private lemma lrtStatistic_approx {ι : Type*} [Fintype ι] {i₀ : ι}
    {L : ι × Impact → ℕ} (hL : ∀ c, L c ≠ 0) {θ : Params ι i₀} (hθ : θ ∈ neutral)
    {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ n, ‖standardizedCounts (mean L θ) m n‖ ≤ R →
      |lrtStatistic (m • L) n (neutral (i₀ := i₀)) truncating -
        ‖((LinearMap.range (neutralDesign (mean L θ)))ᗮ ⊓
          LinearMap.range (truncatingDesign (mean L θ)) : Submodule ℝ
            (EuclideanSpace ℝ (ι × Impact))).starProjection
              (standardizedCounts (mean L θ) m n)‖ ^ 2|
        ≤ ε := by
  let η : ℝ := min (1 / 4) (ε / (8 * R ^ 2))
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  obtain ⟨δ, hδ, hδbound⟩ := subspaceGain_bounds (J := ι × Impact) hη (min_le_left ..)
  let b (m : ℕ) (c : ι × Impact) : ℝ := √(m : ℝ) * √(mean L θ c)
  have hlarge : ∀ᶠ m in atTop, ∀ c, R / δ < b m c := by
    apply Filter.eventually_all.2
    intro c
    have h := Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    have hpos := Real.sqrt_pos.2 ((mean_pos_iff L θ c).2 (hL c))
    exact (h.atTop_mul_const hpos).eventually_gt_atTop _
  filter_upwards [eventually_gt_atTop (0 : ℕ), hlarge] with m hm hlarge
  intro n hn
  let z := standardizedCounts (mean L θ) m n
  let S := LinearMap.range (neutralDesign (mean L θ))
  let T := LinearMap.range (truncatingDesign (mean L θ))
  have hb (c : ι × Impact) : 0 < b m c :=
    (div_pos hR hδ).trans (hlarge c)
  have hz (c : ι × Impact) : ‖z‖ / b m c < δ := by
    rw [div_lt_iff₀ (hb c)]
    exact hn.trans_lt (by simpa only [mul_comm] using (div_lt_iff₀ hδ).1 (hlarge c))
  have hs := hδbound (b m) S z hb hz
  have ht := hδbound (b m) T z hb hz
  have hproj := norm_sq_starProjection_sub (neutralDesign_range_le (mean L θ)) z
  have hrewrite : lrtStatistic (m • L) n (neutral (i₀ := i₀)) truncating -
        ‖(Sᗮ ⊓ T : Submodule ℝ _).starProjection z‖ ^ 2 =
      2 * ((subspaceGain (b m) T z - ‖T.starProjection z‖ ^ 2 / 2) -
        (subspaceGain (b m) S z - ‖S.starProjection z‖ ^ 2 / 2)) := by
    rw [lrtStatistic_eq_subspaceGains hθ hm hL, ← hproj]
    change 2 * (subspaceGain (b m) T z - subspaceGain (b m) S z) -
      (‖T.starProjection z‖ ^ 2 - ‖S.starProjection z‖ ^ 2) = _
    ring
  change |lrtStatistic (m • L) n _ _ - ‖(Sᗮ ⊓ T : Submodule ℝ _).starProjection z‖ ^ 2| ≤ ε
  rw [hrewrite, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  calc
    _ ≤ 2 * (2 * η * ‖z‖ ^ 2 + 2 * η * ‖z‖ ^ 2) := by
      gcongr
      exact (abs_sub _ _).trans (add_le_add ht hs)
    _ = 8 * η * ‖z‖ ^ 2 := by ring
    _ ≤ 8 * η * R ^ 2 := by
      gcongr
    _ ≤ ε := by
      calc
        _ ≤ 8 * (ε / (8 * R ^ 2)) * R ^ 2 := by gcongr; exact min_le_right ..
        _ = _ := by field_simp

/-- **Chi-square limit of the dN/dS likelihood ratio test with one truncating ratio** (Wilks'
theorem). Let every cell `(i, k)` have `L (i, k) > 0` sites, and for `m = 0, 1, 2, …` let the
counts follow the Poisson dN/dS model (`countLaw`) with `m L (i, k)` sites and a neutral
parameter `θ` (`ω_m = ω_n = ω_e = 1`, any `t > 0` and relative rates `r`). Let `Λ_m` be the
likelihood ratio statistic `2 (sup_{ω_n = ω_e} ℓ - sup_{ω ≡ 1} ℓ)` of the counts at the sites
`m L` (`lrtStatistic` of `neutral` against `truncating`, suprema over all parameters of each
hypothesis). Then, as `m → ∞`, `Λ_m` converges in distribution to the chi-square law with `2`
degrees of freedom (`chiSquareMeasure 2`).

Source: I. Martincorena, K. M. Raine, M. Gerstung et al., Cell 171 (2017) 1029–1041.e21
(PMC5720395), STAR Methods, "Likelihood ratio tests for the inference of selection". -/
public theorem tendstoInDistribution_lrtStatistic_neutral_truncating {ι : Type*} [Fintype ι]
    {i₀ : ι} (L : ι × Impact → ℕ) (hL : ∀ c, L c ≠ 0) {θ : Params ι i₀} (hθ : θ ∈ neutral)
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → ℝ} (hZ : HasLaw Z (chiSquareMeasure 2) P') :
    TendstoInDistribution
      (fun (m : ℕ) (n : ι × Impact → ℕ) =>
        lrtStatistic (m • L) n (neutral (i₀ := i₀)) truncating)
      atTop Z (fun m => countLaw (m • L) θ) P'
    := by
  let E := EuclideanSpace ℝ (ι × Impact)
  let K : Submodule ℝ E := (LinearMap.range (neutralDesign (mean L θ)))ᗮ ⊓
    LinearMap.range (truncatingDesign (mean L θ))
  let q (z : E) : ℝ := ‖K.starProjection z‖ ^ 2
  let X := standardizedCounts (mean L θ)
  have hX := tendstoInDistribution_standardizedCounts L hL θ
  have hcont : Continuous q := by unfold q; fun_prop
  have hc : ContinuousAt (charFun (stdGaussian E)) 0 := by
    have heq : charFun (stdGaussian E) =
        fun t : E => Complex.exp (- (‖t‖ : ℂ) ^ 2 / 2) :=
      funext charFun_stdGaussian
    rw [heq]
    fun_prop
  have htight : IsTightMeasureSet (Set.range fun m => (countLaw (m • L) θ).map (X m)) := by
    refine isTightMeasureSet_of_tendsto_charFun hc fun t => ?_
    simpa only [Measure.map_id] using hX.tendsto_charFun t
  have hlim : TendstoInDistribution
      (fun (m : ℕ) (n : ι × Impact → ℕ) =>
        lrtStatistic (m • L) n (neutral (i₀ := i₀)) truncating)
      atTop q (fun m => countLaw (m • L) θ) (stdGaussian E) :=
    tendstoInDistribution_of_uniformApproxOnBalls hX hcont htight
      (fun _ hR _ hε => lrtStatistic_approx hL hθ hR hε)
  have hK : Module.finrank ℝ K = 2 :=
    finrank_logMean_difference (fun c => (mean_pos_iff L θ c).2 (hL c)) i₀
  have hq : (stdGaussian E).map q = chiSquareMeasure 2 := by
    have hkpos : 0 < Module.finrank ℝ K := by rw [hK]; decide
    rw [stdGaussian_map_norm_sq_starProjection K hkpos, hK]
  have hmZ := hZ.aemeasurable
  let pZ : ProbabilityMeasure ℝ := ⟨P'.map Z, inferInstance⟩
  let pq : ProbabilityMeasure ℝ := ⟨(stdGaussian E).map q, inferInstance⟩
  have heq : pZ = pq := Subtype.ext (hZ.map_eq.trans hq.symm)
  refine ⟨hlim.forall_aemeasurable, hmZ, ?_⟩
  change Tendsto _ atTop (𝓝 pZ)
  rw [heq]
  exact hlim.tendsto

end WantedExt.Biology.CancerGenomics.PoissonDNdSWanted
