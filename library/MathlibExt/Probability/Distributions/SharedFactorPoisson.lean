/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.NegativeBinomial
public import MathlibExt.Probability.Distributions.PoissonKernel
import MathlibExt.Probability.Distributions.Gamma
import MathlibExt.Probability.Distributions.GammaMoments
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Poisson counts with a shared gamma factor

Draw mutually independent unit-mean factors `U, Vᵢ`. A factor of dispersion `d > 0` has
shape and rate both `1/d`; a factor of dispersion zero is identically one. Given *all* factors,
draw independent Poisson counts of rates `mᵢ U Vᵢ`. The vector law integrates a single
conditional product, not a product of marginal count laws. When `s, θ > 0`, the rescaled
common factor `s U` has shape `1/θ` and rate `1/(s θ)`; a fixed scale can be absorbed in `mᵢ`.

The product of the two rate factors contributes the interaction `θ δᵢ` to the squared relative
rate variation. A common-only marginal is negative binomial for `θ > 0`; a double gamma mixture
is not generally negative binomial. The independent-rate convolution in
`MathlibExt.Probability.Distributions.PoissonMixtureSum` applies after fixing `U`, not after
averaging the shared factor out.

## References

C. A. Vallejos, J. C. Marioni and S. Richardson, *BASiCS: Bayesian Analysis of Single-Cell
Sequencing Data*, PLoS Comput. Biol. 11(6) (2015), e1004333,
<https://doi.org/10.1371/journal.pcbi.1004333>, Materials and Methods, "The BASiCS model",
Eqs. (1)–(5). With `mᵢ = φ_j^{I_i} s_j μ_i`, `U = ν_j / s_j`, `Vᵢ = ρ_ij` for biological genes
and `δᵢ = 0` for spike-ins, `marginal_mean` gives Eq. (4), `marginal_variance` gives Eq. (5) and
`marginal_mass_common_only` gives the negative binomial law stated after Eq. (1).
-/

public section

noncomputable section

set_option autoImplicit false

open MeasureTheory
open scoped NNReal ENNReal Nat

namespace ProbabilityTheory.SharedFactorPoisson

/-- **Unit-mean gamma factor.** The law `Gamma(1/d, 1/d)` (shape, rate) for dispersion `d > 0`,
and the point mass at `1` for `d = 0`. -/
@[expose] noncomputable def factor (d : ℝ≥0) : Measure ℝ :=
  if d = 0 then Measure.dirac 1 else gammaMeasure (d : ℝ)⁻¹ (d : ℝ)⁻¹

instance (d : ℝ≥0) : IsProbabilityMeasure (factor d) := by
  unfold factor
  split_ifs with h
  · infer_instance
  · have hp : 0 < (d : ℝ)⁻¹ :=
      inv_pos.mpr (by exact_mod_cast (pos_iff_ne_zero.mpr h : 0 < d))
    exact isProbabilityMeasure_gammaMeasure hp hp

private lemma inv_pos_of_ne_zero {d : ℝ≥0} (hd : d ≠ 0) : 0 < (d : ℝ)⁻¹ :=
  inv_pos.mpr (by exact_mod_cast (pos_iff_ne_zero.mpr hd : 0 < d))

private lemma factor_nonneg (d : ℝ≥0) : ∀ᵐ x ∂factor d, 0 ≤ x := by
  by_cases h : d = 0
  · simp [factor, h]
  · simpa [factor, h] using ae_nonneg_gammaMeasure (d : ℝ)⁻¹ (d : ℝ)⁻¹

private lemma factor_mean (d : ℝ≥0) : ∫ x, x ∂factor d = 1 := by
  by_cases h : d = 0
  · simp [factor, h]
  · have hp := inv_pos_of_ne_zero h
    simp [factor, h, integral_id_gammaMeasure hp hp, hp.ne']

private lemma factor_second (d : ℝ≥0) : ∫ x, x ^ 2 ∂factor d = 1 + (d : ℝ) := by
  rcases eq_or_ne d 0 with rfl | h
  · simp [factor]
  · have hp := inv_pos_of_ne_zero h
    rw [factor, ite_eq_right h, integral_sq_gammaMeasure hp hp]
    have hd : (d : ℝ) ≠ 0 := by exact_mod_cast h
    field_simp [hd]

/-- **Law of a shared-factor rate.** The law of `m U V` for independent `U ~ factor θ` and
`V ~ factor δ`. -/
@[expose] noncomputable def rateLaw (m θ δ : ℝ≥0) : Measure ℝ :=
  ((factor θ).prod (factor δ)).map fun z : ℝ × ℝ => (m : ℝ) * z.1 * z.2

instance (m θ δ : ℝ≥0) : IsProbabilityMeasure (rateLaw m θ δ) := by
  unfold rateLaw
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance

private lemma product_nonneg (m θ δ : ℝ≥0) :
    ∀ᵐ z ∂(factor θ).prod (factor δ), 0 ≤ (m : ℝ) * z.1 * z.2 := by
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_le measurable_const (by fun_prop))).2
  filter_upwards [factor_nonneg θ] with u hu
  filter_upwards [factor_nonneg δ] with v hv
  exact mul_nonneg (mul_nonneg m.2 hu) hv

/-- **Nonnegative rates.** Almost every rate `m U V` under `rateLaw m θ δ` is nonnegative. -/
theorem rate_nonneg (m θ δ : ℝ≥0) : ∀ᵐ x ∂rateLaw m θ δ, 0 ≤ x := by
  unfold rateLaw
  exact (ae_map_iff (by fun_prop) measurableSet_Ici).2 (product_nonneg m θ δ)

/-- **Raw moments of a shared-factor rate.** `E[(m U V)ⁿ] = mⁿ E[Uⁿ] E[Vⁿ]` for independent
`U ~ factor θ` and `V ~ factor δ`. -/
theorem rate_pow (m θ δ : ℝ≥0) (n : ℕ) :
    ∫ r, r ^ n ∂rateLaw m θ δ =
      (m : ℝ) ^ n * (∫ u, u ^ n ∂factor θ) * ∫ v, v ^ n ∂factor δ := by
  rw [rateLaw, integral_map (by fun_prop) (by fun_prop)]
  simp only [mul_pow]
  rw [integral_prod_mul (fun u : ℝ => (m : ℝ) ^ n * u ^ n) (fun v : ℝ => v ^ n),
    integral_const_mul]

private lemma rate_square_integrable (m θ δ : ℝ≥0) :
    Integrable (fun x : ℝ => x ^ 2) (rateLaw m θ δ) := by
  have hs (d : ℝ≥0) : Integrable (fun x : ℝ => x ^ 2) (factor d) := by
    apply Integrable.of_integral_ne_zero
    rw [factor_second]
    positivity
  rw [rateLaw, integrable_map_measure (by fun_prop) (by fun_prop)]
  simpa only [Function.comp_def, mul_pow] using
    (((hs θ).const_mul ((m : ℝ) ^ 2)).mul_prod (hs δ))

variable {ι : Type*} [Fintype ι]

/-- **Shared-factor Poisson law.** The law on `ι → ℕ` of counts that, given independent
`U ~ factor θ` and `Vᵢ ~ factor (δ i)`, are independent Poisson with means `mᵢ U Vᵢ`. -/
@[expose] noncomputable def law (m : ι → ℝ≥0) (θ : ℝ≥0) (δ : ι → ℝ≥0) : Measure (ι → ℕ) :=
  ((factor θ).prod (Measure.pi fun i => factor (δ i))).bind
    (fun z => piPoissonKernel ι (fun i => ((m i : ℝ) * z.1 * z.2 i).toNNReal))

instance (m : ι → ℝ≥0) (θ : ℝ≥0) (δ : ι → ℝ≥0) : IsProbabilityMeasure (law m θ δ) := by
  let r := fun (z : ℝ × (ι → ℝ)) (i : ι) => ((m i : ℝ) * z.1 * z.2 i).toNNReal
  have hr : Measurable r := by dsimp [r]; fun_prop
  have hκ : Measurable (fun z => piPoissonKernel ι (r z)) :=
    (piPoissonKernel ι).measurable.comp hr
  change IsProbabilityMeasure (((factor θ).prod (Measure.pi fun i => factor (δ i))).bind
    (fun z => piPoissonKernel ι (r z)))
  exact isProbabilityMeasure_bind hκ.aemeasurable
    (ae_of_all _ fun z => inferInstanceAs (IsProbabilityMeasure (piPoissonKernel ι (r z))))

-- Proof notation for the product measure and the rates in the joint law above.
private abbrev latent (θ : ℝ≥0) (δ : ι → ℝ≥0) :=
  (factor θ).prod (Measure.pi fun i => factor (δ i))

private abbrev raw (m : ι → ℝ≥0) (z : ℝ × (ι → ℝ)) (i : ι) : ℝ :=
  (m i : ℝ) * z.1 * z.2 i

private abbrev rates (m : ι → ℝ≥0) (z : ℝ × (ι → ℝ)) (i : ι) : ℝ≥0 :=
  (raw m z i).toNNReal

omit [Fintype ι] in
private lemma measurable_rates (m : ι → ℝ≥0) : Measurable (rates m) := by
  unfold rates raw
  fun_prop

private lemma coordinate_rate (m δ : ι → ℝ≥0) (θ : ℝ≥0) (i : ι) :
    (latent θ δ).map (fun z => raw m z i) = rateLaw (m i) θ (δ i) := by
  let e := Prod.map (id : ℝ → ℝ) (Function.eval i : (ι → ℝ) → ℝ)
  have he : Measurable e := by dsimp [e]; fun_prop
  have hpair : (latent θ δ).map e = (factor θ).prod (factor (δ i)) := by
    rw [show (latent θ δ).map e =
      ((factor θ).map id).prod ((Measure.pi fun j => factor (δ j)).map (Function.eval i)) from
        (Measure.map_prod_map _ _ measurable_id (measurable_pi_apply i)).symm,
      Measure.map_id, (measurePreserving_eval (fun j => factor (δ j)) i).map_eq]
  let f := fun z : ℝ × ℝ => (m i : ℝ) * z.1 * z.2
  change (latent θ δ).map (f ∘ e) = ((factor θ).prod (factor (δ i))).map f
  rw [← Measure.map_map (show Measurable f by dsimp [f]; fun_prop) he, hpair]

private lemma coe_rate_ae (m δ : ι → ℝ≥0) (θ : ℝ≥0) (i : ι) :
    ∀ᵐ z ∂latent θ δ, (rates m z i : ℝ) = raw m z i := by
  have hn := rate_nonneg (m i) θ (δ i)
  rw [← coordinate_rate m δ θ i] at hn
  have hr : Measurable (fun z => raw m z i) := by unfold raw; fun_prop
  exact ((ae_map_iff hr.aemeasurable measurableSet_Ici).1 hn).mono
    fun _ h => Real.coe_toNNReal _ h

/-- **Marginal masses.** `P(Nᵢ = k)` is the Poisson mixture mass at `k` over the rate law
`rateLaw (m i) θ (δ i)`. -/
theorem marginal_mass (m : ι → ℝ≥0) (θ : ℝ≥0) (δ : ι → ℝ≥0) (i : ι) (k : ℕ) :
    (law m θ δ).real {x | x i = k} = poissonMixtureReal (rateLaw (m i) θ (δ i)) k := by
  let κ := fun z => piPoissonKernel ι (rates m z)
  have hκ : Measurable κ := (piPoissonKernel ι).measurable.comp (measurable_rates m)
  have hs : MeasurableSet {x : ι → ℕ | x i = k} := measurableSet_eq_fun (measurable_pi_apply i)
    measurable_const
  have hr : Measurable (fun z => raw m z i) := by unfold raw; fun_prop
  let w := fun r : ℝ => Real.exp (-r) * r ^ k / (k ! : ℝ)
  have hw : Measurable w := by dsimp [w]; fun_prop
  have hw₀ : ∀ᵐ r ∂rateLaw (m i) θ (δ i), 0 ≤ w r :=
    (rate_nonneg (m i) θ (δ i)).mono fun r h => by dsimp [w]; positivity
  change (((latent θ δ).bind κ) {x | x i = k}).toReal = ∫ r, w r ∂rateLaw (m i) θ (δ i)
  rw [Measure.bind_apply hs hκ.aemeasurable,
    integral_eq_lintegral_of_nonneg_ae hw₀ hw.aestronglyMeasurable,
    ← coordinate_rate m δ θ i, lintegral_map hw.ennreal_ofReal hr]
  congr 1
  apply lintegral_congr_ae
  filter_upwards [coe_rate_ae m δ θ i] with z hz
  let ν : ι → Measure ℕ := fun j => poissonMeasure (rates m z j)
  let ev : (ι → ℕ) → ℕ := fun n => n i
  have hev : Measurable ev := measurable_pi_apply i
  have hmap : (Measure.pi ν).map ev = ν i := (measurePreserving_eval ν i).map_eq
  change (Measure.pi ν) (ev ⁻¹' ({k} : Set ℕ)) = ENNReal.ofReal (w (raw m z i))
  calc
    _ = ((Measure.pi ν).map ev) ({k} : Set ℕ) :=
      (Measure.map_apply hev (measurableSet_singleton k)).symm
    _ = (poissonMeasure (rates m z i)) ({k} : Set ℕ) :=
      congrArg (fun μ : Measure ℕ => μ ({k} : Set ℕ)) hmap
    _ = ENNReal.ofReal (w (rates m z i : ℝ)) := by simp only [poissonMeasure_singleton, w]
    _ = _ := congrArg (fun r : ℝ => ENNReal.ofReal (w r)) hz

/-- **Mean of a shared-factor Poisson count.** `∑ k P(Nᵢ = k) = mᵢ`, including at `mᵢ = 0`. -/
theorem marginal_mean (m : ι → ℝ≥0) (θ : ℝ≥0) (δ : ι → ℝ≥0) (i : ι) :
    HasSum (fun k : ℕ => (k : ℝ) * (law m θ δ).real {x | x i = k}) (m i : ℝ) := by
  have hs := rate_square_integrable (m i) θ (δ i)
  have hL : MemLp id 2 (rateLaw (m i) θ (δ i)) :=
    (memLp_two_iff_integrable_sq aestronglyMeasurable_id).2 hs
  have hmean := rate_pow (m i) θ (δ i) 1
  simp only [pow_one, factor_mean, mul_one] at hmean
  simp_rw [marginal_mass]
  simpa only [hmean] using hasSum_mul_poissonMixtureReal (rate_nonneg (m i) θ (δ i))
    (hL.integrable one_le_two)

/-- **Variance of a shared-factor Poisson count.**
`∑ k² P(Nᵢ = k) − (∑ k P(Nᵢ = k))² = mᵢ + mᵢ² (θ + δᵢ (1 + θ))`; with `δᵢ = 0` this is
`mᵢ + θ mᵢ²`. -/
theorem marginal_variance (m : ι → ℝ≥0) (θ : ℝ≥0) (δ : ι → ℝ≥0) (i : ι) :
    (∑' k : ℕ, (k : ℝ) ^ 2 * (law m θ δ).real {x | x i = k}) -
        (∑' k : ℕ, (k : ℝ) * (law m θ δ).real {x | x i = k}) ^ 2 =
      (m i : ℝ) + (m i : ℝ) ^ 2 * ((θ : ℝ) + (δ i : ℝ) * (1 + (θ : ℝ))) := by
  rw [(marginal_mean m θ δ i).tsum_eq]
  simp_rw [marginal_mass]
  rw [(hasSum_sq_poissonMixtureReal (rate_nonneg (m i) θ (δ i))
    (rate_square_integrable (m i) θ (δ i))).tsum_eq, rate_pow, factor_second, factor_second]
  have h := rate_pow (m i) θ (δ i) 1
  simp only [pow_one, factor_mean, mul_one] at h
  rw [h]
  ring

/-- **Common-only marginal.** If `δᵢ = 0` and `θ > 0`, then `Nᵢ` is negative binomial with
size `1/θ` and mean `mᵢ`; for `mᵢ = 0` this is the point mass at zero. -/
theorem marginal_mass_common_only (m : ι → ℝ≥0) {θ : ℝ≥0} (hθ : θ ≠ 0)
    (δ : ι → ℝ≥0) (i : ι) (hi : δ i = 0) (k : ℕ) :
    (law m θ δ).real {x | x i = k} = negBinomialReal (θ : ℝ)⁻¹ (m i : ℝ) k := by
  have ha := inv_pos_of_ne_zero hθ
  rw [marginal_mass]
  rcases eq_zero_or_pos (m i) with hm | hm
  · rw [hm]
    simp only [NNReal.coe_zero, negBinomialReal_mean_zero ha]
    have hz : rateLaw 0 θ (δ i) = Measure.dirac 0 := by simp [rateLaw, Measure.map_const]
    rw [hz, poissonMixtureReal_dirac]
    cases k <;> simp
  have hc : 0 < (m i : ℝ) := by exact_mod_cast hm
  rw [rateLaw, hi, show factor 0 = Measure.dirac 1 by simp [factor],
    Measure.prod_dirac, Measure.map_map (by fun_prop) measurable_prodMk_right]
  simp only [Function.comp_def, mul_one]
  rw [factor, ite_eq_right hθ, gammaMeasure_map_const_mul ha ha hc,
    poissonMixtureReal_gammaMeasure_mean ha hc]

private lemma pi_cross {α : Type*} [MeasurableSpace α] (ν : ι → Measure α)
    [∀ i, IsProbabilityMeasure (ν i)] (f : α → ℝ) (hf : Measurable f) {i j : ι} (hij : i ≠ j) :
    (∫ x, f (x i) * f (x j) ∂Measure.pi ν) = (∫ a, f a ∂ν i) * ∫ b, f b ∂ν j := by
  have hi : iIndepFun (fun l (x : ι → α) => x l) (Measure.pi ν) :=
    iIndepFun_pi (X := fun _ => id) fun _ => aemeasurable_id
  have hp := (hi.indepFun hij).map_prod_eq_prod_map_map
    (measurable_pi_apply i).aemeasurable (measurable_pi_apply j).aemeasurable
  rw [(measurePreserving_eval ν i).map_eq, (measurePreserving_eval ν j).map_eq] at hp
  have hm : Measurable (fun x : ι → α => (x i, x j)) :=
    (measurable_pi_apply i).prodMk (measurable_pi_apply j)
  calc
    _ = ∫ p : α × α, f p.1 * f p.2 ∂((Measure.pi ν).map fun x => (x i, x j)) :=
      (integral_map hm.aemeasurable
        ((hf.comp measurable_fst).mul (hf.comp measurable_snd)).aestronglyMeasurable).symm
    _ = _ := by rw [hp, integral_prod_mul f f]

/-- **Cross moment of shared-factor Poisson counts.** For `i ≠ j`, `E[Nᵢ Nⱼ] = mᵢ mⱼ (1 + θ)`,
independent of both local dispersions. -/
theorem cross_moment (m : ι → ℝ≥0) (θ : ℝ≥0) (δ : ι → ℝ≥0) {i j : ι} (hij : i ≠ j) :
    ∫ n, (n i : ℝ) * (n j : ℝ) ∂law m θ δ = (m i : ℝ) * (m j : ℝ) * (1 + (θ : ℝ)) := by
  let κ := fun z => piPoissonKernel ι (rates m z)
  let f := fun n : ι → ℕ => (n i : ℝ) * (n j : ℝ)
  let g := fun z => (rates m z i : ℝ) * (rates m z j : ℝ)
  have hκ : Measurable κ := (piPoissonKernel ι).measurable.comp (measurable_rates m)
  have hf : Measurable f := by dsimp [f]; fun_prop
  have hg : Measurable g := by dsimp [g, rates, raw]; fun_prop
  have hf₀ (n) : 0 ≤ f n := by dsimp [f]; positivity
  have hg₀ (z) : 0 ≤ g z := mul_nonneg (rates m z i).2 (rates m z j).2
  have hc (z) : ∫ n, f n ∂κ z = g z := by
    dsimp only [κ, f, g, piPoissonKernel_apply]
    rw [pi_cross _ (fun a : ℕ => (a : ℝ)) (by fun_prop) hij]
    simp only [integral_natCast_poissonMeasure]
  have hfi (z) : Integrable f (κ z) := by
    let ν := fun l => poissonMeasure (rates m z l)
    have hL (l : ι) : MemLp (fun n : ℕ => (n : ℝ)) 2 (ν l) :=
      (memLp_two_iff_integrable_sq (by fun_prop)).2 (integrable_natCast_sq_poissonMeasure _)
    exact ((hL i).comp_measurePreserving (measurePreserving_eval ν i)).integrable_mul
      ((hL j).comp_measurePreserving (measurePreserving_eval ν j))
  have mix : (∫ n, f n ∂law m θ δ) = ∫ z, g z ∂latent θ δ := by
    rw [law, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hf₀) hf.aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hg₀) hg.aestronglyMeasurable,
      Measure.lintegral_bind hκ.aemeasurable hf.ennreal_ofReal.aemeasurable]
    congr 1
    apply lintegral_congr
    intro z
    rw [← hc, ofReal_integral_eq_lintegral_ofReal (hfi z) (ae_of_all _ hf₀)]
  have hsplit : (∫ z, g z ∂latent θ δ) =
      ∫ z, ((m i : ℝ) * (m j : ℝ) * z.1 ^ 2) * (z.2 i * z.2 j) ∂latent θ δ := by
    apply integral_congr_ae
    filter_upwards [coe_rate_ae m δ θ i, coe_rate_ae m δ θ j] with z hi hj
    dsimp only [g]
    rw [hi, hj]
    unfold raw
    ring
  have hlocal : (∫ v : ι → ℝ, v i * v j ∂Measure.pi (fun l => factor (δ l))) = 1 := by
    simpa only [id_eq, factor_mean, mul_one] using
      (pi_cross (fun l => factor (δ l)) id measurable_id hij)
  change (∫ n, f n ∂law m θ δ) = _
  rw [mix, hsplit, integral_prod_mul (fun u : ℝ => (m i : ℝ) * (m j : ℝ) * u ^ 2)
    (fun v : ι → ℝ => v i * v j), integral_const_mul, factor_second, hlocal, mul_one]

end ProbabilityTheory.SharedFactorPoisson
