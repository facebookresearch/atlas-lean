/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.MeasureTheory.OptimalTransport.MongeKantorovich
public import MathlibExt.Probability.RegularConditionalDistribution
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-! # Martingale transport plans on the real line -/

open MeasureTheory ProbabilityTheory Filter Set
open MathlibExt.Analysis.OptimalTransportWanted.Analysis (Couplings mem_couplings_iff)
open MathlibExt.MeasureTheory.OptimalTransport.KantorovichWanted (IsCoupling)

namespace WantedExt.Probability.MartingaleTransportPlans

private abbrev X : ℝ × ℝ → ℝ := Prod.fst
private abbrev Y : ℝ × ℝ → ℝ := Prod.snd
private abbrev info := MeasurableSpace.comap X inferInstance
private abbrev tests (π : Measure (ℝ × ℝ)) := ∀ g : ℝ → ℝ, Measurable g →
  (∃ M : ℝ, ∀ x, |g x| ≤ M) → ∫ p, g p.1 * (p.2 - p.1) ∂π = 0

-- Use the probability-valued coupling interface so the source and target are probability laws.
private abbrev paired (μ ν : ProbabilityMeasure ℝ) (π : Measure (ℝ × ℝ)) :=
  ∃ hπ : IsProbabilityMeasure π, IsCoupling μ ν ⟨π, hπ⟩

private lemma paired_iff (μ ν : ProbabilityMeasure ℝ) (π : Measure (ℝ × ℝ)) :
    paired μ ν π ↔ π ∈ Couplings μ ν := by
  constructor
  · rintro ⟨hπ, h⟩; exact (mem_couplings_iff μ ν ⟨π, hπ⟩).mpr h
  · intro h; have hπ : IsProbabilityMeasure π := h.1
    exact ⟨hπ, (mem_couplings_iff μ ν ⟨π, hπ⟩).mp h⟩

-- Equality for each measurable set initially has a set-dependent exceptional null set.
-- Passing through rectangles gives equality of the two entire kernels almost everywhere.
private lemma rcd_ae_eq {π : Measure (ℝ × ℝ)} [IsFiniteMeasure π] {κ : Kernel ℝ ℝ}
    (hκ : IsRegularConditionalDistribution κ Y X π) :
    κ =ᵐ[π.fst] condDistrib Y X π := by
  have := hκ.isMarkovKernel
  let η := condDistrib Y X π
  apply Kernel.ae_eq_of_compProd_eq
  apply Measure.ext_prod; intro s t hs ht
  rw [Measure.compProd_apply_prod hs ht, Measure.compProd_apply_prod hs ht]
  apply lintegral_congr_ae; apply ae_restrict_of_ae
  apply (ae_map_iff measurable_fst.aemeasurable
    (measurableSet_eq_fun (κ.measurable_coe ht) (η.measurable_coe ht))).mpr
  filter_upwards [hκ.ae_eq_condExp ht, condDistrib_ae_eq_condExp (μ := π) measurable_fst
    (show Measurable Y from measurable_snd) ht] with p h₁ h₂
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
    (h₁.trans h₂.symm)

private lemma tests_iff {π : Measure (ℝ × ℝ)} [IsProbabilityMeasure π]
    (hx : Integrable X π) (hy : Integrable Y π) :
    tests π ↔ π[Y | info] =ᵐ[π] X := by
  have hm : info ≤ (inferInstance : MeasurableSpace (ℝ × ℝ)) := measurable_fst.comap_le
  have sm : StronglyMeasurable[info] X := (comap_measurable X).stronglyMeasurable
  constructor
  · intro h; apply EventuallyEq.symm
    apply ae_eq_condExp_of_forall_setIntegral_eq hm hy (fun _ _ _ ↦ hx.integrableOn) _
      sm.aestronglyMeasurable
    rintro _ ⟨s, hs, rfl⟩ _
    have bound (x : ℝ) : |s.indicator (fun _ ↦ (1 : ℝ)) x| ≤ 1 := by
      by_cases h : x ∈ s <;> simp [Set.indicator, h]
    have zero := h _ (measurable_const.indicator hs) ⟨1, bound⟩
    have he (p : ℝ × ℝ) : s.indicator (fun _ ↦ (1 : ℝ)) p.1 * (p.2 - p.1) =
        (X ⁻¹' s).indicator (Y - X) p := by
      by_cases h : X p ∈ s
      · rw [indicator_of_mem h, indicator_of_mem (show p ∈ X ⁻¹' s from h), one_mul]; rfl
      · rw [indicator_of_notMem h, indicator_of_notMem (show p ∉ X ⁻¹' s from h), zero_mul]
    simp_rw [he] at zero
    rw [integral_indicator (measurable_fst hs)] at zero
    have diff : (∫ p in X ⁻¹' s, Y p - X p ∂π) = 0 := zero
    rw [integral_sub hy.integrableOn hx.integrableOn, sub_eq_zero] at diff; exact diff.symm
  · intro h g hg ⟨M, hM⟩
    let w := g ∘ X
    have hd := hy.sub hx
    have z : π[Y - X | info] =ᵐ[π] 0 := by
      have H := condExp_sub hy hx info
      rw [condExp_of_stronglyMeasurable hm sm hx] at H
      filter_upwards [H, h] with p he he'; simpa [Pi.sub_apply, he'] using he
    have hw : StronglyMeasurable[info] w := (hg.comp (comap_measurable X)).stronglyMeasurable
    have wi : Integrable (w * (Y - X)) π := hd.bdd_mul (hg.comp measurable_fst).aestronglyMeasurable
      (Eventually.of_forall fun p ↦ (Real.norm_eq_abs _).symm ▸ hM p.1)
    have pull := condExp_mul_of_stronglyMeasurable_left hw wi hd
    have zero : π[w * (Y - X) | info] =ᵐ[π] 0 := by
      filter_upwards [pull, z] with p hp hz; simpa [Pi.mul_apply, hz] using hp
    change (∫ p, (w * (Y - X)) p ∂π) = 0
    rw [← integral_condExp hm, integral_congr_ae zero]; simp

/-- **Martingale transport plans.** For real probability laws $\mu,\nu$ with finite first
moments, $\Pi_M(\mu,\nu)$ consists of their couplings $\pi$ for which a regular conditional
distribution $\pi_x$ of the second coordinate given the first has finite first moment and
mean $x$ for $\mu$-almost every $x$.

Sources:
- M. Beiglböck, M. Nutz and N. Touzi, *Complete Duality for Martingale Optimal Transport on
  the Line*, [§1, p. 2, after (1.1)](https://arxiv.org/pdf/1507.00671v3#page=2), define the
  two-marginal class by conditional expectation and give the equivalent barycenter condition
  for the disintegration with respect to the first marginal.
- M. Beiglböck and N. Juillet, *On a problem of optimal transport under marginal martingale
  constraints*, §1.1, definition of $\Pi_M$ before (2). -/
public noncomputable def martingaleTransportPlans
    (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : Integrable (fun x : ℝ => x) μ) (hν : Integrable (fun y : ℝ => y) ν) :
    {plans : Set (Measure (ℝ × ℝ)) //
      plans = {π | π ∈ MathlibExt.Analysis.OptimalTransportWanted.Analysis.Couplings μ ν ∧
        ∃ κ : Kernel ℝ ℝ,
          IsRegularConditionalDistribution κ Prod.snd Prod.fst π ∧
          ∀ᵐ x ∂μ, Integrable (fun y : ℝ => y) (κ x) ∧ (∫ y, y ∂(κ x)) = x}} := by
  let M : ProbabilityMeasure ℝ := ⟨μ, inferInstance⟩
  let N : ProbabilityMeasure ℝ := ⟨ν, inferInstance⟩
  refine ⟨{π | paired M N π ∧ tests π}, ?_⟩
  ext π; simp only [mem_ofPred_eq, paired_iff]; apply and_congr_right; intro c
  obtain ⟨hπ, hm, hn⟩ := c
  change π.fst = μ at hm; change π.snd = ν at hn
  have hx : Integrable X π := (hm ▸ hμ : Integrable id π.fst).comp_measurable measurable_fst
  have hy : Integrable Y π := (hn ▸ hν : Integrable id π.snd).comp_measurable measurable_snd
  rw [tests_iff hx hy, ← hm]
  let η := condDistrib Y X π
  have H := condExp_ae_eq_integral_condDistrib' (show Measurable X from measurable_fst) hy
  constructor
  · intro h
    refine ⟨η, condDistrib_isRegularConditionalDistribution measurable_fst measurable_snd, ?_⟩
    have joint : Integrable Y (π.map (fun p ↦ (X p, Y p))) := by
      change Integrable Y (π.map id); rwa [Measure.map_id]
    have hi := joint.condDistrib_ae_map (X := X) (Y := Y) measurable_fst.aemeasurable
      measurable_snd.aemeasurable
    have mean : ∀ᵐ x ∂π.fst, (∫ y, y ∂η x) = x :=
      (ae_map_iff measurable_fst.aemeasurable (measurableSet_eq_fun
        (stronglyMeasurable_id.integral_kernel (κ := η)).measurable measurable_id)).mpr
          (H.symm.trans h)
    exact hi.and mean
  · rintro ⟨κ, hk, hmean⟩; apply H.trans
    apply ae_of_ae_map (p := fun x ↦ (∫ y, y ∂η x) = x) measurable_fst.aemeasurable
    filter_upwards [rcd_ae_eq hk, hmean] with x he hx
    rw [← he]; exact hx.2

/-- **Bounded tests for a martingale transport plan.** A coupling of integrable real laws
is a martingale plan exactly when $\int g(x)(y-x)\,d\pi(x,y)=0$ for every bounded Borel
function $g$.

Sources:
- M. Beiglböck, P. Henry-Labordère and F. Penkner, *Model-independent bounds for option
  prices: a mass transport approach*, [Lemma 2.3 and its proof, p. 6](https://arxiv.org/pdf/1106.5929v2#page=6).
  For two dates the lemma tests the increment against bounded continuous functions of the
  first coordinate; its proof also gives the Borel indicator criterion. The equivalence for
  all bounded Borel functions is not stated there and is proved here.
- M. Beiglböck and N. Juillet, *On a problem of optimal transport under marginal martingale
  constraints*, §2.1, (4). -/
public theorem mem_iff_bounded_tests (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : Integrable id μ) (hν : Integrable id ν) {π : Measure (ℝ × ℝ)} :
    π ∈ (martingaleTransportPlans μ ν hμ hν).val ↔ π ∈ Couplings μ ν ∧
      ∀ g : ℝ → ℝ, Measurable g → (∃ M : ℝ, ∀ x, |g x| ≤ M) →
        (∫ p, g p.1 * (p.2 - p.1) ∂π) = 0 := by
  exact and_congr (paired_iff ⟨μ, inferInstance⟩ ⟨ν, inferInstance⟩ π) Iff.rfl

end WantedExt.Probability.MartingaleTransportPlans
