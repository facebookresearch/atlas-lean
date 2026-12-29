/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.PopulationGenetics.Coalescent.PolyaAeppliFeller
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Sym.Card
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.ProductMeasure
import MathlibExt.MeasureTheory.Measure.MomentDeterminacy
import MathlibExt.MeasureTheory.Measure.PiWithDensity
import MathlibExt.Probability.BranchingProcess.FellerDiffusion
import MathlibExt.Probability.Distributions.DirichletMultinomial
import MathlibExt.Probability.Distributions.Gamma
import MathlibExt.Probability.Distributions.PoissonKernel
import MathlibExt.RingTheory.Polynomial.BernsteinConvergence

/-!
# Ancestor counts in a Feller diffusion

For positive initial mass and `0 < s ≤ t`, the Feller family law determines the whole-population
ancestor count and the number of distinct ancestors in a sample taken on survival.

## References

* [C. J. Burden and R. C. Griffiths, *Coalescence and sampling distributions for Feller diffusions*
  (Theoretical Population Biology 155, pp. 67–76)][burden2024coalescence] (not read; unverified).
  Numbering follows [arXiv:2210.12894v2](https://arxiv.org/abs/2210.12894v2), Definition 1,
  Theorem 1, Lemma 1 and Theorem 2.
-/

namespace WantedExt.Biology.PolyaAeppliFellerWanted

open MeasureTheory ProbabilityTheory Set Real
open MathlibExt.Probability.FellerBranchingDiffusion
open scoped NNReal ENNReal BigOperators Topology

-- Integer Laplace transforms determine finite measures on the half-line.
private theorem ext_laplace_nat {μ ν : Measure ℝ≥0} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ n : ℕ, ∫ x, exp (-(n : ℝ) * x) ∂μ = ∫ x, exp (-(n : ℝ) * x) ∂ν) : μ = ν := by
  let f (x : ℝ≥0) : unitInterval := ⟨exp (-x), (exp_pos _).le, exp_le_one_iff.mpr (by simp)⟩
  have hf : MeasurableEmbedding f := by
    apply Measurable.measurableEmbedding (by fun_prop : Measurable f)
    intro x y hxy
    apply NNReal.eq
    have he : exp (-(x : ℝ)) = exp (-(y : ℝ)) := congrArg Subtype.val hxy
    simpa using exp_injective he
  apply hf.map_injective
  apply measure_eq_of_forall_integral_pow_eq
  intro n
  rw [hf.integral_map, hf.integral_map]
  simpa only [f, ← Real.exp_nat_mul, mul_neg, neg_mul] using h n

private lemma exponent_eq (α t q : ℝ) :
    fellerLaplaceExponent α t q = laplaceExponent (1 / 2) α t q := by
  simp only [fellerLaplaceExponent, laplaceExponent, growth]
  split_ifs <;> ring_nf

-- The branching functional on a constant multiple of a measurable set indicator.
private theorem set_mass_transform {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ≥0} {F : Ω → FiniteMeasure ℝ} {α x₀ r s : ℝ}
    (h : IsFellerFamilyLaw P X F α x₀ r s) {A : Set ℝ} (hA : MeasurableSet A)
    {B : Set ℝ≥0} (hB : MeasurableSet B) (q : ℝ≥0) :
    (∫ ω in X ⁻¹' B, exp (-((F ω : Measure ℝ).real A * q)) ∂P) =
      ∫ ω in X ⁻¹' B, exp (-(volume.real (Ioc 0 (X ω : ℝ) ∩ A) *
        fellerLaplaceExponent α s q)) ∂P := by
  let f := A.indicator (fun _ ↦ q)
  have hf (a : ℝ) : f a ≤ q := by
    by_cases ha : a ∈ A <;> simp [f, ha]
  have h₁ : (fun a ↦ (f a : ℝ)) = A.indicator (fun _ ↦ (q : ℝ)) := by
    funext a
    by_cases ha : a ∈ A <;> simp [f, ha]
  have h₂ : (fun a ↦ fellerLaplaceExponent α s (f a)) =
      A.indicator (fun _ ↦ fellerLaplaceExponent α s q) := by
    funext a
    by_cases ha : a ∈ A <;> simp [f, ha, fellerLaplaceExponent]
  have H := h.2.2.2 f (measurable_const.indicator hA) ⟨q, hf⟩ B hB
  simp_rw [h₁, h₂, setIntegral_indicator hA, integral_indicator hA, setIntegral_const,
    smul_eq_mul] at H
  exact H

private lemma exponent_bounds (α : ℝ) {s : ℝ} (hs : 0 < s) (q : ℝ≥0) :
    0 ≤ fellerLaplaceExponent α s q ∧
      fellerLaplaceExponent α s q ≤ clusterMean (1 / 2) α s := by
  have hg := growth_pos α hs
  rw [exponent_eq, laplaceExponent, clusterMean]
  refine ⟨by positivity, ?_⟩
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [exp_pos (α * s)]

-- The probability of hitting a set is bounded by its potential ancestor intensity.
private lemma hit_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ≥0} {F : Ω → FiniteMeasure ℝ} {α x₀ r s : ℝ}
    (h : IsFellerFamilyLaw P X F α x₀ r s) (hs : 0 < s) {A : Set ℝ} (hA : MeasurableSet A)
    (M : ℝ≥0) :
    (P.restrict (X ⁻¹' Iic M)) {ω | 0 < (F ω : Measure ℝ) A} ≤
      ENNReal.ofReal (clusterMean (1 / 2) α s) * volume (Ioc 0 (M : ℝ) ∩ A) := by
  classical
  let Q := P.restrict (X ⁻¹' Iic M)
  let m (ω : Ω) := (F ω : Measure ℝ).real A
  let S := {ω | 0 < (F ω : Measure ℝ) A}
  let L (x : ℝ≥0) := volume.real (Ioc 0 (x : ℝ) ∩ A)
  let C := clusterMean (1 / 2) α s
  have hC : 0 ≤ C := (exponent_bounds α hs 0).1.trans (exponent_bounds α hs 0).2
  have hL : Monotone L := fun a b hab ↦ measureReal_mono
    (inter_subset_inter_left A (Ioc_subset_Ioc_right hab))
    ((measure_mono inter_subset_left).trans_lt (by simp [Real.volume_Ioc])).ne
  have hm' := (Measure.measurable_coe hA).comp (measurable_subtype_coe.comp h.2.1)
  have hm : Measurable m := hm'.ennreal_toReal
  have hS : MeasurableSet S := measurableSet_lt measurable_const hm'
  have hconv : Filter.Tendsto (fun n : ℕ ↦ ∫ ω, 1 - exp (-(m ω * n)) ∂Q)
      Filter.atTop (𝓝 (∫ ω, S.indicator (fun _ ↦ (1 : ℝ)) ω ∂Q)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ ↦ 1)
    · intro n
      exact (measurable_const.sub (hm.mul_const _).neg.exp).aestronglyMeasurable
    · exact integrable_const _
    · intro n
      filter_upwards with ω
      have hu : exp (-(m ω * n)) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg
          measureReal_nonneg n.cast_nonneg))
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hu)]
      linarith [exp_pos (-(m ω * n))]
    · filter_upwards with ω
      by_cases hω : ω ∈ S
      · have hmω : 0 < m ω := ENNReal.toReal_pos (ne_of_gt hω) (measure_ne_top _ _)
        rw [indicator_of_mem hω]
        have htop : Filter.Tendsto (fun n : ℕ ↦ m ω * (n : ℝ)) Filter.atTop Filter.atTop :=
          Filter.Tendsto.const_mul_atTop hmω tendsto_natCast_atTop_atTop
        simpa only [Function.comp_apply, sub_zero] using
          (tendsto_exp_neg_atTop_nhds_zero.comp htop).const_sub (1 : ℝ)
      · have hmω : m ω = 0 := by
          have : (F ω : Measure ℝ) A = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hω)
          simp [m, measureReal_def, this]
        simp [indicator_of_notMem hω, hmω]
  have hstep (n : ℕ) : (∫ ω, 1 - exp (-(m ω * n)) ∂Q) ≤ C * L M := by
    have hprob : Q.real univ ≤ 1 := by
      simpa [Q, measureReal_def] using measureReal_mono (μ := P) (subset_univ (X ⁻¹' Iic M))
    have hcut : ∀ᵐ ω ∂Q, X ω ≤ M := ae_restrict_mem (h.1 measurableSet_Iic)
    have hq : 0 ≤ fellerLaplaceExponent α s n ∧ fellerLaplaceExponent α s n ≤ C := by
      simpa only [NNReal.coe_natCast] using exponent_bounds α hs (n : ℝ≥0)
    have hinteg : Integrable (fun ω ↦ exp (-(m ω * n))) Q :=
      (integrable_const (1 : ℝ)).mono' ((hm.mul_const _).neg.exp.aestronglyMeasurable)
        (.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), exp_le_one_iff]
          exact neg_nonpos.mpr (mul_nonneg measureReal_nonneg n.cast_nonneg))
    rw [integral_sub (integrable_const _) hinteg]
    have H := set_mass_transform h hA measurableSet_Iic (n : ℝ≥0) (B := Iic M)
    simp only [NNReal.coe_natCast] at H
    change (∫ _ : Ω, (1 : ℝ) ∂Q) -
      (∫ ω in X ⁻¹' Iic M, exp (-((F ω : Measure ℝ).real A * n)) ∂P) ≤ _
    rw [H]
    have hmL : Measurable (fun ω ↦ L (X ω)) := hL.measurable.comp h.1
    have hR : Integrable (fun ω ↦ exp (-(L (X ω) * fellerLaplaceExponent α s n))) Q :=
      (integrable_const (1 : ℝ)).mono' ((hmL.mul_const _).neg.exp.aestronglyMeasurable)
        (.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), exp_le_one_iff]
          exact neg_nonpos.mpr (mul_nonneg measureReal_nonneg hq.1))
    have hlow : (∫ _ : Ω, 1 - C * L M ∂Q) ≤ ∫ ω, exp (-(L (X ω) *
        fellerLaplaceExponent α s n)) ∂Q := by
      apply integral_mono_ae (integrable_const _) hR
      filter_upwards [hcut] with ω hω
      have hh := mul_le_mul (hL hω) hq.2 hq.1 (show 0 ≤ L M from measureReal_nonneg)
      linarith [add_one_le_exp (-(L (X ω) * fellerLaplaceExponent α s n))]
    simp only [integral_const, smul_eq_mul] at hlow ⊢
    have hv := mul_le_mul_of_nonneg_right hprob (mul_nonneg hC (show 0 ≤ L M from
        measureReal_nonneg))
    linarith
  have hlim := le_of_tendsto' hconv hstep
  rw [integral_indicator hS, setIntegral_const, smul_eq_mul, mul_one] at hlim
  have hfin : volume (Ioc 0 (M : ℝ) ∩ A) ≠ ⊤ :=
    ((measure_mono inter_subset_left).trans_lt (by simp [Real.volume_Ioc])).ne
  have hh := ENNReal.ofReal_le_ofReal hlim
  rw [ENNReal.ofReal_mul hC] at hh
  simpa only [L, measureReal_def, ENNReal.ofReal_toReal hfin,
    ENNReal.ofReal_toReal (measure_ne_top Q S)] using hh

-- Rational cuts give finite observable partitions separating any finite set of labels.
private noncomputable def bucket (n : ℕ) (x : ℝ) (i : Fin n) : Bool :=
  if x ≤ (((Encodable.decode i.val).getD 0 : ℚ) : ℝ) then true else false

private lemma measurable_bucket (n : ℕ) : Measurable (bucket n) := by
  apply Measurable.of_eval
  intro i
  exact Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const
    measurable_const

private lemma bucket_eventually_distinct {x y : ℝ} (hxy : x ≠ y) :
    ∀ᶠ n : ℕ in Filter.atTop, bucket n x ≠ bucket n y := by
  wlog hlt : x < y generalizing x y
  · exact (this hxy.symm (lt_of_le_of_ne (le_of_not_gt hlt) hxy.symm)).mono fun _ h ↦ h.symm
  obtain ⟨q, hxq, hqy⟩ := exists_rat_btwn hlt
  filter_upwards [Filter.eventually_ge_atTop (Encodable.encode q + 1)] with n hn
  intro h
  have he := congrFun h (⟨Encodable.encode q, by omega⟩ : Fin n)
  simp [bucket, Encodable.encodek, hxq.le, not_le.mpr hqy] at he

private noncomputable def occupied (n : ℕ) (μ : FiniteMeasure ℝ) : ℝ≥0∞ :=
  ∑ b : Fin n → Bool, if 0 < (μ : Measure ℝ) (bucket n ⁻¹' {b}) then 1 else 0

private lemma measurable_occupied (n : ℕ) : Measurable (occupied n) := by
  apply Finset.measurable_sum
  intro b _
  exact Measurable.ite (measurableSet_lt measurable_const ((Measure.measurable_coe
    ((measurable_bucket n) (measurableSet_singleton b))).comp measurable_subtype_coe))
    measurable_const measurable_const

private lemma expected_occupied_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ≥0} {F : Ω → FiniteMeasure ℝ} {α x₀ r s : ℝ}
    (h : IsFellerFamilyLaw P X F α x₀ r s) (hs : 0 < s) (M : ℝ≥0) (n : ℕ) :
    ∫⁻ ω in X ⁻¹' Iic M, occupied n (F ω) ∂P ≤
      ENNReal.ofReal (clusterMean (1 / 2) α s) * volume (Ioc 0 (M : ℝ)) := by
  classical
  let cell (b : Fin n → Bool) := bucket n ⁻¹' {b}
  let hits (b : Fin n → Bool) := {ω | 0 < (F ω : Measure ℝ) (cell b)}
  have hm (b) : MeasurableSet (cell b) := measurable_bucket n (measurableSet_singleton b)
  have hh (b) : MeasurableSet (hits b) := measurableSet_lt measurable_const
    ((Measure.measurable_coe (hm b)).comp (measurable_subtype_coe.comp h.2.1))
  let I := Ioc 0 (M : ℝ)
  let C := ENNReal.ofReal (clusterMean (1 / 2) α s)
  have hd : Pairwise (fun i j ↦ Disjoint (I ∩ cell i) (I ∩ cell j)) := fun i j hij ↦
    (Disjoint.preimage (bucket n) (Set.disjoint_singleton.mpr hij)).mono inter_subset_right
      inter_subset_right
  have hU : (⋃ b, I ∩ cell b) = I := by ext x; simp [cell, I]
  calc
    _ = ∫⁻ ω in X ⁻¹' Iic M, ∑ b, (hits b).indicator (fun _ ↦ 1) ω ∂P := by
      simp only [occupied, hits, cell, indicator_apply, mem_ofPred_eq]
    _ = ∑ b, (P.restrict (X ⁻¹' Iic M)) (hits b) := by
      rw [lintegral_finsetSum _ fun i _ ↦ measurable_const.indicator (hh i)]
      simp only [lintegral_indicator (hh _), lintegral_const, Measure.restrict_apply_univ, one_mul]
    _ ≤ ∑ b, C * volume (I ∩ cell b) := Finset.sum_le_sum fun b _ ↦ hit_bound h hs (hm b) M
    _ = _ := by
      rw [← Finset.mul_sum]
      congr 1
      simpa only [hU, tsum_fintype] using (measure_iUnion (μ := volume) hd
        (fun b ↦ measurableSet_Ioc.inter (hm b))).symm

private lemma measurable_transition (α s : ℝ) (hs : 0 < s) :
    Measurable (transitionKernel (1 / 2) α s) := by
  change Measurable (fun x ↦ transitionKernel (1 / 2) α s x)
  simp only [transitionKernel, hs, ↓reduceIte]
  exact (Measure.measurable_bind' (measurable_of_countable _)).comp
    (measurable_poissonMeasure.comp (by fun_prop))

-- The law of the mass on A, on any event determined by the mass at the cut.
private theorem set_mass_law {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ≥0} {F : Ω → FiniteMeasure ℝ} {α x₀ r s : ℝ}
    (h : IsFellerFamilyLaw P X F α x₀ r s) (hs : 0 < s) {A : Set ℝ} (hA : MeasurableSet A)
    {B : Set ℝ≥0} (hB : MeasurableSet B) :
    let Q := P.restrict (X ⁻¹' B)
    Q.map (fun ω ↦ F ω A) = Q.bind (fun ω ↦ transitionKernel (1 / 2) α s
      (volume.real (Ioc 0 (X ω : ℝ) ∩ A)).toNNReal) := by
  intro Q
  let L (x : ℝ≥0) := volume.real (Ioc 0 (x : ℝ) ∩ A)
  have hL : Monotone L := fun a b hab ↦ measureReal_mono
    (inter_subset_inter_left A (Ioc_subset_Ioc_right hab))
    ((measure_mono inter_subset_left).trans_lt (by simp [Real.volume_Ioc])).ne
  let K (ω : Ω) := transitionKernel (1 / 2) α s (L (X ω)).toNNReal
  have hK : Measurable K := (measurable_transition α s hs).comp
    ((by fun_prop : Measurable Real.toNNReal).comp (hL.measurable.comp h.1))
  have hp ω := isProbabilityMeasure_transitionKernel (by norm_num : (0 : ℝ) < 1 / 2) α s
    (L (X ω)).toNNReal
  have hfin : IsFiniteMeasure (Q.bind K) := by
    constructor
    rw [Measure.bind_apply MeasurableSet.univ hK.aemeasurable]
    simpa only [show ∀ ω, K ω univ = 1 from fun ω ↦ (hp ω).measure_univ, lintegral_one] using
      measure_lt_top Q univ
  have hm : Measurable (fun ω ↦ F ω A) :=
    ((Measure.measurable_coe hA).comp (measurable_subtype_coe.comp h.2.1)).ennreal_toNNReal
  change Q.map _ = Q.bind K
  apply ext_laplace_nat
  intro n
  let g (x : ℝ≥0) := exp (-(n : ℝ) * x)
  have hg : Measurable g := by fun_prop
  have hg0 x : 0 ≤ g x := (exp_pos _).le
  have hV (ω : Ω) : ∫⁻ y, ENNReal.ofReal (g y) ∂K ω =
      ENNReal.ofReal (exp (-(L (X ω) * fellerLaplaceExponent α s n))) := by
    simpa only [K, g, neg_mul, ← exponent_eq, Real.coe_toNNReal _ (show 0 ≤ L (X ω) from
      measureReal_nonneg)] using lintegral_exp_neg_mul_transitionKernel (b := 1 / 2) (r := α)
        (by norm_num) hs (L (X ω)).toNNReal (u := n) (by positivity)
  change (∫ y, g y ∂Q.map _) = ∫ y, g y ∂Q.bind K
  rw [integral_map hm.aemeasurable hg.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (.of_forall hg0) hg.aestronglyMeasurable,
    Measure.lintegral_bind (m := Q) (f := fun y ↦ ENNReal.ofReal (g y)) hK.aemeasurable
      (ENNReal.measurable_ofReal.comp hg).aemeasurable]
  simp_rw [hV]
  rw [← integral_eq_lintegral_of_nonneg_ae (f := fun ω ↦ exp (-(L (X ω) * fellerLaplaceExponent α
      s n)))
    (.of_forall fun _ ↦ (exp_pos _).le)
    (((hL.measurable.comp h.1).mul_const _).neg.exp.aestronglyMeasurable)]
  change (∫ ω in X ⁻¹' B, exp (-(n : ℝ) * (F ω : Measure ℝ).real A) ∂P) = _
  simp_rw [neg_mul, mul_comm (n : ℝ) ((F _ : Measure ℝ).real A)]
  simpa only [NNReal.coe_natCast] using set_mass_transform h hA hB (n : ℝ≥0)

private lemma growth_add' (α r s : ℝ) : growth α (r + s) = growth α s + exp (α * s) * growth α
    r := by
  by_cases ha : α = 0
  · simp [growth, ha, add_comm]
  · simp only [growth, ha, ↓reduceIte, mul_add, exp_add]
    ring

private lemma mu_eq_clusterMean (α t : ℝ) : fellerMu α t = clusterMean (1 / 2) α t := by
  rcases eq_or_ne α 0 with rfl | ha
  · simp [fellerMu, clusterMean, growth, div_eq_mul_inv, mul_comm]
  · simp only [fellerMu, clusterMean, growth, ha, ↓reduceIte]
    simp [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]

-- On a finite partition the conditional joint Laplace transform factors over the cells.
private theorem joint_mass_transform {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω}
    {X : Ω → ℝ≥0} {F : Ω → FiniteMeasure ℝ} {α x₀ r s : ℝ}
    (h : IsFellerFamilyLaw P X F α x₀ r s) (A : ι → Set ℝ) (hA : ∀ i, MeasurableSet (A i))
    (hd : Pairwise fun i j ↦ Disjoint (A i) (A j)) {B : Set ℝ≥0} (hB : MeasurableSet B)
    (q : ι → ℝ≥0) :
    (∫ ω in X ⁻¹' B, exp (-(∑ i, (F ω : Measure ℝ).real (A i) * q i)) ∂P) =
      ∫ ω in X ⁻¹' B, exp (-(∑ i, volume.real (Ioc 0 (X ω : ℝ) ∩ A i) *
        fellerLaplaceExponent α s (q i))) ∂P := by
  classical
  let f (a : ℝ) := ∑ i, (A i).indicator (fun _ ↦ q i) a
  have hmeas : Measurable f := Finset.measurable_sum _ fun i _ ↦ measurable_const.indicator (hA i)
  have hbd a : f a ≤ ∑ i, q i := Finset.sum_le_sum fun i _ ↦ by
    by_cases ha : a ∈ A i <;> simp [ha]
  have hsplit (g : ℝ≥0 → ℝ) (hg : g 0 = 0) (a : ℝ) :
      g (f a) = ∑ i, (A i).indicator (fun _ ↦ g (q i)) a := by
    by_cases ha : ∃ i, a ∈ A i
    · obtain ⟨i, hi⟩ := ha
      have hout {j} (hji : j ≠ i) : a ∉ A j := fun hj ↦ Set.disjoint_left.mp (hd hji) hj hi
      simp only [f]
      rw [Finset.sum_eq_single i (fun j _ hj ↦ indicator_of_notMem (hout hj) _) (by simp),
        Finset.sum_eq_single i (fun j _ hj ↦ indicator_of_notMem (hout hj) _) (by simp)]
      simp [hi]
    · have hout i : a ∉ A i := fun hi ↦ ha ⟨i, hi⟩
      simp [f, hout, hg]
  have hleft (ω : Ω) : (∫ a, (f a : ℝ) ∂(F ω : Measure ℝ)) =
      ∑ i, (F ω : Measure ℝ).real (A i) * q i := by
    simp_rw [hsplit (fun t ↦ (t : ℝ)) rfl]
    rw [integral_finsetSum _ fun i _ ↦ (integrable_const _).indicator (hA i)]
    simp only [integral_indicator (hA _), setIntegral_const, smul_eq_mul]
  have hright (ω : Ω) : (∫ a in Ioc 0 (X ω : ℝ), fellerLaplaceExponent α s (f a)) =
      ∑ i, volume.real (Ioc 0 (X ω : ℝ) ∩ A i) * fellerLaplaceExponent α s (q i) := by
    simp_rw [hsplit (fun t ↦ fellerLaplaceExponent α s t) (by simp [fellerLaplaceExponent])]
    rw [integral_finsetSum _ fun i _ ↦ (integrable_const _).indicator (hA i)]
    simp only [setIntegral_indicator (hA _), setIntegral_const, smul_eq_mul]
  simpa only [hleft, hright] using h.2.2.2 f hmeas ⟨_, hbd⟩ B hB

-- For flat Dirichlet weights every count vector of fixed total n has the same probability.
private theorem flat_count_mass {k n : ℕ} (c : Fin (k + 1) → ℕ) (hc : ∑ i, c i = n) :
    (∫⁻ w, ENNReal.ofReal (multinomialReal n w c) ∂dirichletMeasure (fun _ ↦ (1 : ℝ))) =
      (n.factorial : ℝ≥0∞) / ((k + 1).ascFactorial n : ℝ≥0∞) := by
  have hone : ∀ _ : Fin (k + 1), (0 : ℝ) < 1 := fun _ ↦ one_pos
  rw [lintegral_multinomialReal_dirichletMeasure hone, dirichletMultinomialReal, ite_eq_left hc,
    dirichletMarginal_eq_prod_ascPochhammer hone, hc]
  simp only [ascPochhammer_eval_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, ascPochhammer_nat_eq_natCast_ascFactorial, ← Nat.cast_prod,
    ← mul_div_assoc, ← Nat.cast_mul, Nat.mul_comm (Nat.multinomial Finset.univ c),
    Nat.multinomial_spec, hc]
  have hd : 0 < (k + 1).ascFactorial n := Nat.ascFactorial_pos _ _
  rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast hd), ENNReal.ofReal_natCast,
    ENNReal.ofReal_natCast]

private lemma geometric_tail_parameter (α : ℝ) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    0 ≤ fellerP α s t ∧ fellerP α s t < 1 := by
  have ht := hs.trans_le hst
  rcases lt_trichotomy α 0 with ha | rfl | ha
  · have hs' := exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos ha hs)
    have ht' := exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos ha ht)
    have hst' := exp_le_exp.mpr (mul_le_mul_of_nonpos_left hst ha.le)
    simp only [fellerP, ha.ne, ↓reduceIte]
    exact ⟨div_nonneg (sub_nonneg.mpr hst') (sub_pos.mpr ht').le,
      (div_lt_one (sub_pos.mpr ht')).mpr (by linarith)⟩
  · simp only [fellerP, ite_true]
    exact ⟨sub_nonneg.mpr ((div_le_one ht).mpr hst), by linarith [div_pos hs ht]⟩
  · have hs' := one_lt_exp_iff.mpr (mul_pos ha hs)
    have ht' := one_lt_exp_iff.mpr (mul_pos ha ht)
    have hst' := exp_le_exp.mpr (mul_le_mul_of_nonneg_left hst ha.le)
    simp only [fellerP, ha.ne', ↓reduceIte]
    exact ⟨div_nonneg_of_nonpos (sub_nonpos.mpr hst') (sub_nonpos.mpr ht'.le),
      (div_lt_iff_of_neg (sub_neg.mpr ht')).mpr (by linarith)⟩

private lemma polya_at_zero (ν : ℝ≥0) : polyaAeppliMeasure ν 0 = poissonMeasure ν := by
  classical
  have hg : geometricMeasure 1 = Measure.dirac 0 := by
    apply Measure.ext_of_singleton
    intro i
    rw [geometricMeasure_singleton one_ne_zero]
    rcases i with _ | i <;> simp
  simp only [polyaAeppliMeasure, unitInterval.symm_zero, hg, ← Measure.infinitePi_eq_pi,
    Measure.infinitePi_dirac, Measure.map_dirac, zero_add, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, mul_one]
  exact Measure.sum_smul_dirac _

private theorem founders_from_whole_law {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {F : Ω → FiniteMeasure ℝ} {ν : ℝ≥0} {α t : ℝ} (ht : 0 < t) {p : unitInterval}
    (hp : (p : ℝ) = fellerP α t t)
    (hlaw : HasLaw (fun ω ↦ wholeAncestorCount (F ω)) (polyaAeppliMeasure ν p) P) :
    HasLaw (fun ω ↦ wholeAncestorCount (F ω)) (poissonMeasure ν) P := by
  have hp0 : p = 0 := Subtype.ext (by simpa [fellerP, div_self ht.ne'] using hp)
  simpa only [hp0, polya_at_zero] using hlaw

-- A set of ancestral labels is missed with the void probability of the claimed Poisson process.
private theorem void_probability {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ≥0} {F : Ω → FiniteMeasure ℝ} {α x₀ r s : ℝ}
    (h : IsFellerFamilyLaw P X F α x₀ r s) (hs : 0 < s) {A : Set ℝ} (hA : MeasurableSet A)
    {B : Set ℝ≥0} (hB : MeasurableSet B) :
    (P.restrict (X ⁻¹' B)) {ω | F ω A = 0} = ∫⁻ ω in X ⁻¹' B,
      ENNReal.ofReal (exp (-(fellerMu α s * volume.real (Ioc 0 (X ω : ℝ) ∩ A)))) ∂P := by
  let L (x : ℝ≥0) := volume.real (Ioc 0 (x : ℝ) ∩ A)
  have hL : Monotone L := fun a b hab ↦ measureReal_mono
    (inter_subset_inter_left A (Ioc_subset_Ioc_right hab))
    ((measure_mono inter_subset_left).trans_lt (by simp [Real.volume_Ioc])).ne
  have hK : Measurable (fun ω ↦ transitionKernel (1 / 2) α s
      (volume.real (Ioc 0 (X ω : ℝ) ∩ A)).toNNReal) := (measurable_transition α s hs).comp
    ((by fun_prop : Measurable Real.toNNReal).comp (hL.measurable.comp h.1))
  have hm : Measurable (fun ω ↦ F ω A) :=
    ((Measure.measurable_coe hA).comp (measurable_subtype_coe.comp h.2.1)).ennreal_toNNReal
  have H := congrArg (fun ρ : Measure ℝ≥0 ↦ ρ {0}) (set_mass_law h hs hA hB)
  rw [Measure.map_apply hm (measurableSet_singleton _),
    Measure.bind_apply (measurableSet_singleton _) hK.aemeasurable] at H
  have hzero : (fun ω ↦ F ω A) ⁻¹' ({0} : Set ℝ≥0) = {ω | F ω A = 0} := by ext; simp
  simpa only [hzero, transitionKernel_singleton_zero (by norm_num : (0 : ℝ) < 1 / 2) hs,
    Real.coe_toNNReal _ measureReal_nonneg, ← mu_eq_clusterMean] using H

-- Almost every label lies in a positive-mass cell at every resolution, simultaneously.
private def liveLabels (μ : FiniteMeasure ℝ) : Set ℝ :=
  {x | ∀ n, 0 < (μ : Measure ℝ) (bucket n ⁻¹' {bucket n x})}

private lemma ae_liveLabels (μ : FiniteMeasure ℝ) : ∀ᵐ x ∂(μ : Measure ℝ), x ∈ liveLabels μ := by
  apply ae_all_iff.mpr
  intro n
  have hb (b : Fin n → Bool) : ∀ᵐ x ∂(μ : Measure ℝ), bucket n x = b →
      0 < (μ : Measure ℝ) (bucket n ⁻¹' {b}) := by
    by_cases hz : (μ : Measure ℝ) (bucket n ⁻¹' {b}) = 0
    · have hx := (measure_eq_zero_iff_ae_notMem.mp hz)
      filter_upwards [hx] with x hx heq
      exact (hx heq).elim
    · exact .of_forall fun _ _ ↦ pos_of_ne_zero hz
  filter_upwards [ae_all_iff.mpr hb] with x hx
  exact hx _ rfl

private lemma finite_liveLabels (μ : FiniteMeasure ℝ)
    (hμ : Filter.liminf (fun n ↦ occupied n μ) Filter.atTop < ⊤) : (liveLabels μ).Finite := by
  classical
  by_contra hinf
  obtain ⟨k, hk⟩ := ENNReal.exists_nat_gt hμ.ne
  let e := Set.Infinite.natEmbedding (liveLabels μ) hinf
  let a (i : Fin k) : ℝ := (e i).val
  have ha : Function.Injective a := Subtype.val_injective.comp (e.injective.comp Fin.val_injective)
  have hsep : ∀ᶠ n in Filter.atTop, ∀ i j : Fin k, i ≠ j → bucket n (a i) ≠ bucket n (a j) := by
    apply Filter.eventually_all.mpr
    intro i
    apply Filter.eventually_all.mpr
    intro j
    by_cases hij : i = j
    · subst j; simp
    · exact (bucket_eventually_distinct (ha.ne hij)).mono fun _ hn _ ↦ hn
  refine hk.not_ge (Filter.le_liminf_of_le (by isBoundedDefault) ?_)
  filter_upwards [hsep] with n hn
  rw [occupied, Finset.sum_boole]
  have hh := Finset.card_le_card_of_injOn (s := Finset.univ)
    (t := Finset.univ.filter (fun b ↦ 0 < (μ : Measure ℝ) (bucket n ⁻¹' {b})))
    (fun i : Fin k ↦ bucket n (a i)) (fun i _ ↦ by
      simp only [Finset.coe_filter, Finset.mem_univ, true_and]
      exact (e i).property n)
    (fun i _ j _ heq ↦ by_contra fun hij ↦ hn i j hij heq)
  simpa only [Finset.card_univ, Fintype.card_fin] using (Nat.cast_le (α := ℝ≥0∞)).mpr hh

private theorem pure_atomic_of_liminf (μ : FiniteMeasure ℝ)
    (hμ : Filter.liminf (fun n ↦ occupied n μ) Filter.atTop < ⊤) :
    (ancestorLabels μ).Finite ∧ ∀ᵐ x ∂(μ : Measure ℝ), x ∈ ancestorLabels μ := by
  have hfinite := finite_liveLabels μ hμ
  have hsub : ancestorLabels μ ⊆ liveLabels μ := fun x hx n ↦
    lt_of_lt_of_le hx (measure_mono (singleton_subset_iff.mpr rfl))
  refine ⟨hfinite.subset hsub, ?_⟩
  have h (x : ℝ) : ∀ᵐ y ∂(μ : Measure ℝ), y = x → x ∈ ancestorLabels μ := by
    by_cases hx : x ∈ ancestorLabels μ
    · exact .of_forall fun _ _ ↦ hx
    · have hzero : (μ : Measure ℝ) {x} = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hx)
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp hzero] with y hy heq
      exact (hy heq).elim
  have h' := (ae_ball_iff hfinite.countable).mpr fun x _ ↦ h x
  filter_upwards [ae_liveLabels μ, h'] with x hx hh
  exact hh x hx rfl

private theorem ae_pure_atomic {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ≥0} {F : Ω → FiniteMeasure ℝ} {α x₀ r s : ℝ}
    (h : IsFellerFamilyLaw P X F α x₀ r s) (hs : 0 < s) :
    ∀ᵐ ω ∂P, (ancestorLabels (F ω)).Finite ∧ ∀ᵐ x ∂(F ω : Measure ℝ), x ∈ ancestorLabels (F ω) :=
        by
  have hm n := (measurable_occupied n).comp h.2.1
  have hlocal (M : ℝ≥0) : ∀ᵐ ω ∂P, X ω ≤ M →
      Filter.liminf (fun n ↦ occupied n (F ω)) Filter.atTop < ⊤ := by
    apply (ae_restrict_iff' (h.1 (measurableSet_Iic (a := M)))).mp
    let Q := P.restrict (X ⁻¹' Iic M)
    have hi := (lintegral_liminf_le (μ := Q) (u := Filter.atTop) hm).trans
      (Filter.liminf_le_of_frequently_le (Filter.Eventually.of_forall (expected_occupied_le h hs
          M)).frequently)
    apply ae_lt_top (Measurable.liminf hm) (hi.trans_lt _).ne
    rw [Real.volume_Ioc]; finiteness
  filter_upwards [ae_all_iff.mpr (fun n : ℕ ↦ hlocal n)] with ω hω
  obtain ⟨n, hn⟩ := exists_nat_ge (X ω)
  exact pure_atomic_of_liminf _ (hω n hn)

private lemma p_times_growth (α : ℝ) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 < s) :
    fellerP α s (r + s) * growth α (r + s) = exp (α * s) * growth α r := by
  have ht := add_pos_of_nonneg_of_pos hr hs
  by_cases ha : α = 0
  · subst α
    simp only [fellerP, growth, ite_true, zero_mul, exp_zero, one_mul]
    field_simp [ht.ne']; ring
  · have he : exp (α * (r + s)) ≠ 1 := fun he ↦ (mul_ne_zero ha ht.ne') ((exp_eq_one_iff _).mp he)
    simp only [fellerP, growth, ha, ↓reduceIte]
    field_simp [sub_ne_zero.mpr he.symm, ha]
    rw [mul_add, exp_add]
    ring

private lemma pgf_exponent (α : ℝ) {r s z : ℝ} (hr : 0 ≤ r) (hs : 0 < s) (hz : z ∈ Icc 0 1) :
    fellerLaplaceExponent α r (fellerMu α s * (1 - z)) =
      fellerMu α (r + s) * (1 - z) / (1 - fellerP α s (r + s) * z) := by
  let p := fellerP α s (r + s)
  have hp := geometric_tail_parameter α hs (show s ≤ r + s by linarith)
  have hden : 0 < 1 - p * z := sub_pos.mpr ((mul_le_of_le_one_right hp.1 hz.2).trans_lt hp.2)
  have hg := growth_pos α hs
  have hgt := growth_pos α (add_pos_of_nonneg_of_pos hr hs)
  have hg0 := growth_nonneg α hr
  have hμ : 0 ≤ fellerMu α s := by rw [mu_eq_clusterMean, clusterMean]; positivity
  have hq := one_add_mul_growth_pos (b := 1 / 2) (by norm_num) α hr (mul_nonneg hμ (sub_nonneg.mpr
      hz.2))
  rw [exponent_eq, laplaceExponent, div_eq_div_iff hq.ne' hden.ne']
  simp only [mu_eq_clusterMean, clusterMean, mul_add α r s, exp_add]
  set R := growth α r
  set S := growth α s
  set T := growth α (r + s)
  set A := exp (α * s)
  set D := exp (α * r)
  change A / (1 / 2 * S) * (1 - z) * D * (1 - p * z) = D * A / (1 / 2 * T) * (1 - z) *
    (1 + 1 / 2 * (A / (1 / 2 * S) * (1 - z)) * R)
  have hpt : p * T = A * R := p_times_growth α hr hs
  have hst : T = S + A * R := growth_add' α r s
  field_simp [show S ≠ 0 from hg.ne', show T ≠ 0 from hgt.ne']
  linear_combination (-(A * D * (1 - z) * z)) * hpt + (A * D * (1 - z)) * hst

private lemma occupied_eventually_count (μ : FiniteMeasure ℝ) (hf : (ancestorLabels μ).Finite)
    (hae : ∀ᵐ x ∂(μ : Measure ℝ), x ∈ ancestorLabels μ) :
    ∀ᶠ n in Filter.atTop, occupied n μ = (wholeAncestorCount μ : ℝ≥0∞) := by
  classical
  let S := hf.toFinset
  have hfull : (μ : Measure ℝ) (ancestorLabels μ)ᶜ = 0 := ae_iff.mp hae
  have hlive (n : ℕ) (b : Fin n → Bool) : 0 < (μ : Measure ℝ) (bucket n ⁻¹' {b}) ↔
      b ∈ S.image (bucket n) := by
    constructor
    · intro hm
      by_contra hn
      apply hm.ne'
      apply measure_mono_null _ hfull
      intro x hx hx'
      apply hn
      exact Finset.mem_image.mpr ⟨x, hf.mem_toFinset.mpr hx', hx⟩
    · intro hb
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hb
      exact lt_of_lt_of_le (hf.mem_toFinset.mp hx : 0 < (μ : Measure ℝ) {x})
        (measure_mono (singleton_subset_iff.mpr rfl))
  have hsep : ∀ᶠ n in Filter.atTop, (S : Set ℝ).InjOn (bucket n) := by
    have hpair (i j : S) : ∀ᶠ n in Filter.atTop, bucket n i = bucket n j → i = j := by
      by_cases h : i = j
      · simp [h]
      · exact (bucket_eventually_distinct (Subtype.val_injective.ne h)).mono fun _ hi he ↦
          (hi he).elim
    have hall := Filter.eventually_all.mpr fun i ↦ Filter.eventually_all.mpr (hpair i)
    filter_upwards [hall] with n hn x hx y hy heq
    exact congrArg Subtype.val (hn ⟨x, hx⟩ ⟨y, hy⟩ heq)
  filter_upwards [hsep] with n hn
  rw [occupied, Finset.sum_boole]
  have heq : Finset.univ.filter (fun b ↦ 0 < (μ : Measure ℝ) (bucket n ⁻¹' {b})) =
      S.image (bucket n) := by ext b; simp [hlive]
  rw [heq, Finset.card_image_of_injOn hn]
  simp only [S, wholeAncestorCount, ncard_eq_toFinset_card _ hf]

private lemma count_liminf_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ≥0} {F : Ω → FiniteMeasure ℝ} {α x₀ r s : ℝ}
    (h : IsFellerFamilyLaw P X F α x₀ r s) (hs : 0 < s) :
    ∀ᵐ ω ∂P, Filter.liminf (fun n ↦ occupied n (F ω)) Filter.atTop = wholeAncestorCount (F ω) := by
  filter_upwards [ae_pure_atomic h hs] with ω hω
  have he : (fun n ↦ occupied n (F ω)) =ᶠ[Filter.atTop]
      (fun _ ↦ (wholeAncestorCount (F ω) : ℝ≥0∞)) := occupied_eventually_count _ hω.1 hω.2
  exact (tendsto_const_nhds.congr' he.symm).liminf_eq

private lemma cell_length_measurable (A : Set ℝ) : Measurable (fun x : ℝ≥0 ↦
    volume.real (Ioc 0 (x : ℝ) ∩ A)) := by
  apply Monotone.measurable
  exact fun a b hab ↦ measureReal_mono (inter_subset_inter_left A (Ioc_subset_Ioc_right hab))
    ((measure_mono inter_subset_left).trans_lt (by simp [Real.volume_Ioc])).ne

private lemma void_products {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ≥0} {F : Ω → FiniteMeasure ℝ} {α x₀ r s : ℝ}
    (h : IsFellerFamilyLaw P X F α x₀ r s) (hs : 0 < s) (A : ι → Set ℝ)
    (hA : ∀ i, MeasurableSet (A i)) (hd : Pairwise fun i j ↦ Disjoint (A i) (A j))
    (T : Finset ι) :
    (∫⁻ ω, ∏ i ∈ T, (if F ω (A i) = 0 then 1 else 0 : ℝ≥0∞) ∂P) =
      ∫⁻ ω, ∏ i ∈ T, ENNReal.ofReal (exp (-(fellerMu α s *
        volume.real (Ioc 0 (X ω : ℝ) ∩ A i)))) ∂P := by
  classical
  let U := ⋃ i ∈ T, A i
  have hu : MeasurableSet U := MeasurableSet.biUnion T.countable_toSet (fun i _ ↦ hA i)
  have hm : Measurable (fun ω ↦ F ω U) :=
    ((Measure.measurable_coe hu).comp (measurable_subtype_coe.comp h.2.1)).ennreal_toNNReal
  have h0 (ω) : F ω U = 0 ↔ ∀ i ∈ T, F ω (A i) = 0 := by
    have heq (B : Set ℝ) : F ω B = 0 ↔ (F ω : Measure ℝ) B = 0 := by
      change ((F ω : Measure ℝ) B).toNNReal = 0 ↔ _
      simp [ENNReal.toNNReal_eq_zero_iff, measure_ne_top]
    simpa only [heq, U, Finset.mem_coe] using (measure_biUnion_null_iff (μ := (F ω : Measure ℝ))
      (s := A) T.countable_toSet)
  have hvol (x : ℝ≥0) : volume.real (Ioc 0 (x : ℝ) ∩ U) =
      ∑ i ∈ T, volume.real (Ioc 0 (x : ℝ) ∩ A i) := by
    let I := Ioc 0 (x : ℝ)
    have he : I ∩ U = ⋃ i ∈ T, I ∩ A i := by simp only [U, inter_iUnion]
    have hd' : (T : Set ι).PairwiseDisjoint (fun i ↦ I ∩ A i) :=
      fun i _ j _ hij ↦ (hd hij).mono inter_subset_right inter_subset_right
    simp only [measureReal_def]
    rw [he, measure_biUnion_finset hd' (fun i _ ↦ measurableSet_Ioc.inter (hA i)),
        ENNReal.toReal_sum]
    exact fun i _ ↦ ((measure_mono inter_subset_left).trans_lt
      (show volume I < ⊤ by simp [I, Real.volume_Ioc])).ne
  have hv := void_probability h hs hu (B := univ) MeasurableSet.univ
  simp only [preimage_univ, Measure.restrict_univ] at hv
  calc
    _ = ∫⁻ ω, {ω | F ω U = 0}.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω ∂P := by
      apply lintegral_congr; intro ω
      simp only [Finset.prod_boole, indicator_apply, mem_ofPred_eq, h0]
    _ = P {ω | F ω U = 0} := by
      have hm0 : MeasurableSet {ω | F ω U = 0} := measurableSet_eq_fun hm measurable_const
      rw [lintegral_indicator hm0, lintegral_const, Measure.restrict_apply_univ, one_mul]
    _ = _ := hv.trans (lintegral_congr fun ω ↦ by
      rw [hvol, Finset.mul_sum, ← Finset.sum_neg_distrib, Real.exp_sum,
        ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ (exp_pos _).le)])

-- Equality of the all-empty-cell moments gives the finite-partition generating function.
private lemma integral_multiaffine {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (u v : ι → Ω → ℝ≥0∞) (hu : ∀ i, Measurable (u i)) (hv : ∀ i, Measurable (v i))
    (h : ∀ T : Finset ι, (∫⁻ ω, ∏ i ∈ T, u i ω ∂P) = ∫⁻ ω, ∏ i ∈ T, v i ω ∂P)
    (T : Finset ι) (z w : ℝ≥0∞) :
    (∫⁻ ω, ∏ i ∈ T, (w * u i ω + z) ∂P) = ∫⁻ ω, ∏ i ∈ T, (w * v i ω + z) ∂P := by
  classical
  let C (S : Finset ι) := w ^ S.card * z ^ (T \ S).card
  have compute (f : ι → Ω → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
      (∫⁻ ω, ∏ i ∈ T, (w * f i ω + z) ∂P) =
        ∑ S ∈ T.powerset, C S * ∫⁻ ω, ∏ i ∈ S, f i ω ∂P := by
    have he (ω) : ∏ i ∈ T, (w * f i ω + z) = ∑ S ∈ T.powerset, C S * ∏ i ∈ S, f i ω := by
      rw [Finset.prod_add]
      apply Finset.sum_congr rfl; intro S _
      simp [C, Finset.prod_mul_distrib, mul_assoc, mul_comm, mul_left_comm]
    simp_rw [he]
    rw [lintegral_finsetSum T.powerset (f := fun S ω ↦ C S * ∏ i ∈ S, f i ω)
      fun S _ ↦ measurable_const.mul (Finset.measurable_prod _ fun i _ ↦ hf i)]
    exact Finset.sum_congr rfl fun S _ ↦ lintegral_const_mul _ (Finset.measurable_prod _ fun i _ ↦
        hf i)
  rw [compute u hu, compute v hv]
  simp_rw [h]

private noncomputable def cell (n : ℕ) (b : Fin n → Bool) := bucket n ⁻¹' {b}

private noncomputable def cellCount (n : ℕ) (μ : FiniteMeasure ℝ) : ℕ :=
  (Finset.univ.filter (fun b ↦ 0 < μ (cell n b))).card

private lemma cellCount_occupied (n : ℕ) (μ : FiniteMeasure ℝ) : (cellCount n μ : ℝ≥0∞) = occupied
    n μ := by
  classical
  rw [occupied, Finset.sum_boole]
  unfold cellCount
  apply congrArg (fun t : Finset (Fin n → Bool) ↦ (t.card : ℝ≥0∞))
  ext b
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  change 0 < ((μ : Measure ℝ) (cell n b)).toNNReal ↔ 0 < (μ : Measure ℝ) (cell n b)
  rw [ENNReal.toNNReal_pos_iff]
  simp [measure_lt_top]

private lemma finite_cell_pgf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P]
    {X : Ω → ℝ≥0} {F : Ω → FiniteMeasure ℝ} {α x₀ r s : ℝ} (h : IsFellerFamilyLaw P X F α x₀ r s)
    (hs : 0 < s) (n : ℕ) (z w : ℝ≥0∞) (hzw : w + z = 1) :
    (∫⁻ ω, z ^ cellCount n (F ω) ∂P) =
      ∫⁻ ω, ∏ b, (w * ENNReal.ofReal (exp (-(fellerMu α s *
        volume.real (Ioc 0 (X ω : ℝ) ∩ cell n b)))) + z) ∂P := by
  classical
  let u (b : Fin n → Bool) (ω : Ω) : ℝ≥0∞ := if F ω (cell n b) = 0 then 1 else 0
  let v (b : Fin n → Bool) (ω : Ω) := ENNReal.ofReal (exp (-(fellerMu α s *
    volume.real (Ioc 0 (X ω : ℝ) ∩ cell n b))))
  have hm (b) : MeasurableSet (cell n b) := measurable_bucket n (measurableSet_singleton b)
  have hd : Pairwise (fun i j ↦ Disjoint (cell n i) (cell n j)) := fun i j hij ↦
    Disjoint.preimage _ (Set.disjoint_singleton.mpr hij)
  have hu (b) : Measurable (u b) := by
    have hfm : Measurable (fun ω ↦ F ω (cell n b)) :=
      ((Measure.measurable_coe (hm b)).comp (measurable_subtype_coe.comp h.2.1)).ennreal_toNNReal
    apply Measurable.ite (measurableSet_eq_fun hfm measurable_const) measurable_const
        measurable_const
  have hv (b) : Measurable (v b) := ENNReal.measurable_ofReal.comp
    (((cell_length_measurable _).comp h.1).const_mul _).neg.exp
  have hh (ω : Ω) : (∏ i, (w * u i ω + z)) = z ^ cellCount n (F ω) := by
    have he (i) : w * u i ω + z = if 0 < F ω (cell n i) then z else 1 := by
      by_cases hi : F ω (cell n i) = 0
      · simp only [u, hi, ite_true, lt_irrefl, ite_false, mul_one, hzw]
      · simp only [u, ite_eq_right hi, pos_iff_ne_zero.mpr hi, ite_true, mul_zero, zero_add]
    simp_rw [he]
    rw [Finset.prod_ite]
    simp [cellCount]
  simpa only [hh] using integral_multiaffine P u v hu hv (void_products h hs _ hm hd) Finset.univ
      z w

-- Two independent diffuse labels eventually fall in different cells.
private lemma cell_real_length_sq_tendsto_zero (x : ℝ≥0) :
    Filter.Tendsto (fun n ↦ ∑ b, (volume.real (Ioc 0 (x : ℝ) ∩ cell n b)) ^ 2)
      Filter.atTop (𝓝 0) := by
  classical
  let I := Ioc 0 (x : ℝ)
  let m := volume.restrict I
  have hm n (b : Fin n → Bool) : MeasurableSet (cell n b) := measurable_bucket n
      (measurableSet_singleton b)
  have hmR n b : m.real (cell n b) = volume.real (I ∩ cell n b) := by
    simp only [m, measureReal_def, Measure.restrict_apply (hm n b), inter_comm]
  let f (n : ℕ) (y : ℝ) := m.real (cell n (bucket n y))
  have hf n : Measurable (f n) := (measurable_of_finite (fun b ↦ m.real (cell n b))).comp
      (measurable_bucket n)
  have hanti y : Antitone (fun n ↦ cell n (bucket n y)) := by
    intro n k hnk u hu
    change bucket k u = bucket k y at hu
    funext i
    exact congrFun hu ⟨i, lt_of_lt_of_le i.isLt hnk⟩
  have hcap y : (⋂ n, cell n (bucket n y)) = {y} := by
    ext u; simp only [mem_iInter, mem_singleton_iff]; constructor
    · intro hall; by_contra hne
      obtain ⟨n, hn⟩ := (bucket_eventually_distinct hne).exists
      exact hn (hall n)
    · rintro rfl n; exact rfl
  have hpoint y : Filter.Tendsto (fun n ↦ f n y) Filter.atTop (𝓝 0) := by
    have H := tendsto_measure_iInter_atTop (μ := m) (fun n ↦ (hm n _).nullMeasurableSet) (hanti y)
    rw [hcap, measure_singleton] at H
    exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (H ⟨0, measure_ne_top _ _⟩)
  have HI (n : ℕ) : (∫ y, f n y ∂m) = ∑ b, m.real (cell n b) ^ 2 := by
    have hrepr y : f n y = ∑ b, (cell n b).indicator (fun _ ↦ m.real (cell n b)) y := by
      rw [Finset.sum_eq_single (bucket n y)]
      · exact (indicator_of_mem (show y ∈ cell n (bucket n y) from rfl) _).symm
      · intro b _ hb; exact indicator_of_notMem (fun he ↦ hb (Eq.symm he)) _
      · simp
    simp_rw [hrepr]
    rw [integral_finsetSum _ fun b _ ↦ (integrable_const _).indicator (hm n b)]
    simp only [integral_indicator (hm n _), setIntegral_const, smul_eq_mul, sq]
  have H := tendsto_integral_of_dominated_convergence (μ := m) (F := f) (f := fun _ ↦ 0)
    (fun _ ↦ m.real univ) (fun n ↦ (hf n).aestronglyMeasurable) (integrable_const _)
    (fun n ↦ .of_forall fun y ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ f n y from measureReal_nonneg)]
      exact measureReal_mono (subset_univ _)) (.of_forall hpoint)
  simpa only [HI, hmR, integral_zero] using H

private lemma exp_neg_quadratic {a : ℝ} (ha : 0 ≤ a) :
    1 - a ≤ exp (-a) ∧ exp (-a) ≤ 1 - a + a ^ 2 := by
  refine ⟨by linarith [add_one_le_exp (-a)], ?_⟩
  rw [exp_neg]
  calc (exp a)⁻¹ ≤ (1 + a)⁻¹ := inv_anti₀ (by positivity) (by linarith [add_one_le_exp a])
    _ ≤ _ := by rw [inv_le_iff_one_le_mul₀ (by positivity)]; nlinarith [pow_nonneg ha 3]

private lemma pgf_factor_error {a w : ℝ} (ha : 0 ≤ a) (hw : w ∈ Icc 0 1) :
    |(w * exp (-a) + (1 - w)) - exp (-(w * a))| ≤ a ^ 2 := by
  have h := exp_neg_quadratic ha
  have h' := exp_neg_quadratic (mul_nonneg hw.1 ha)
  have hw2 : w ^ 2 ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hw.2) (add_nonneg hw.1
      zero_le_one)]
  apply abs_le.mpr
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left h.1 hw.1, mul_le_mul_of_nonneg_right hw2 (sq_nonneg a)]
  · nlinarith [mul_le_mul_of_nonneg_left h.2 hw.1, mul_le_mul_of_nonneg_right hw.2 (sq_nonneg a)]

private lemma cell_length_sum (x : ℝ≥0) (n : ℕ) :
    (∑ b, volume.real (Ioc 0 (x : ℝ) ∩ cell n b)) = x := by
  let I := Ioc 0 (x : ℝ)
  have hm (b) := (measurable_bucket n) (measurableSet_singleton b)
  have hd : Pairwise fun i j ↦ Disjoint (I ∩ cell n i) (I ∩ cell n j) := fun i j hij ↦
    (Disjoint.preimage (bucket n) (disjoint_singleton.mpr hij)).mono inter_subset_right
        inter_subset_right
  have hU : (⋃ b, I ∩ cell n b) = I := by ext; simp [cell]
  have H := measure_iUnion (μ := volume) hd (fun b ↦ measurableSet_Ioc.inter (hm b))
  simp only [hU, tsum_fintype] at H
  have Hr := congrArg ENNReal.toReal H.symm
  rw [ENNReal.toReal_sum (fun b _ ↦ ((measure_mono inter_subset_left).trans_lt
    (show volume I < ⊤ by simp [I, Real.volume_Ioc])).ne)] at Hr
  exact Hr.trans ((Real.volume_real_Ioc_of_le (a := (0 : ℝ)) (b := (x : ℝ)) x.coe_nonneg).trans
      (sub_zero _))

private lemma cell_pgf_limit (x : ℝ≥0) {c w : ℝ} (hc : 0 ≤ c) (hw : w ∈ Icc 0 1) :
    Filter.Tendsto (fun n ↦ ∏ b, (w * exp (-(c * volume.real (Ioc 0 (x : ℝ) ∩ cell n b))) +
        (1 - w)))
      Filter.atTop (𝓝 (exp (-(w * c * x)))) := by
  let a n (b : Fin n → Bool) := c * volume.real (Ioc 0 (x : ℝ) ∩ cell n b)
  have ha n b : 0 ≤ a n b := mul_nonneg hc measureReal_nonneg
  have hprod n : (∏ b, exp (-(w * a n b))) = exp (-(w * c * x)) := by
    rw [← Real.exp_sum, Finset.sum_neg_distrib, ← Finset.mul_sum]
    simp only [a, ← Finset.mul_sum, cell_length_sum, mul_assoc]
  have herr n : |(∏ b, (w * exp (-(a n b)) + (1 - w))) - exp (-(w * c * x))| ≤
      c ^ 2 * ∑ b, (volume.real (Ioc 0 (x : ℝ) ∩ cell n b)) ^ 2 := by
    rw [← hprod n]
    apply (Finset.abs_prod_sub_prod_le_sum_of_mem_Icc Finset.univ
      (f := fun b ↦ w * exp (-(a n b)) + (1 - w)) (g := fun b ↦ exp (-(w * a n b)))
      (fun b _ ↦ ⟨by positivity [hw.1, sub_nonneg.mpr hw.2], by
        have := mul_le_of_le_one_right hw.1 (exp_le_one_iff.mpr (neg_nonpos.mpr (ha n b)))
        linarith⟩)
      (fun b _ ↦ ⟨(exp_pos _).le,
        exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hw.1 (ha n b)))⟩)).trans
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun b _ ↦ by simpa only [a, mul_pow] using pgf_factor_error (ha n b) hw
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simp only [Real.norm_eq_abs]
  apply squeeze_zero (fun _ ↦ abs_nonneg _) herr
  simpa only [mul_zero] using (cell_real_length_sq_tendsto_zero x).const_mul (c ^ 2)

private lemma measurable_cellCount (n : ℕ) : Measurable (cellCount n) := by
  have he : MeasurableEmbedding (Nat.cast : ℕ → ℝ≥0∞) :=
    (measurable_of_countable _).measurableEmbedding Nat.cast_injective
  apply he.measurable_comp_iff.mp
  simpa only [Function.comp_def, cellCount_occupied] using measurable_occupied n

private lemma aeMeasurable_count {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P]
    {X : Ω → ℝ≥0} {F : Ω → FiniteMeasure ℝ} {α x₀ r s : ℝ} (h : IsFellerFamilyLaw P X F α x₀ r s)
    (hs : 0 < s) : AEMeasurable (fun ω ↦ wholeAncestorCount (F ω)) P := by
  have he : MeasurableEmbedding (Nat.cast : ℕ → ℝ≥0∞) :=
    (measurable_of_countable _).measurableEmbedding Nat.cast_injective
  apply he.aemeasurable_comp_iff.mp
  exact (Measurable.liminf (fun n ↦ (measurable_occupied n).comp h.2.1)).aemeasurable.congr
    (count_liminf_ae h hs)

private theorem whole_pgf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ≥0} {F : Ω → FiniteMeasure ℝ} {α x₀ r s : ℝ} (h : IsFellerFamilyLaw P X F α x₀ r s)
    (hs : 0 < s) (hr : 0 ≤ r) {z : ℝ} (hz : z ∈ Icc 0 1) :
    (∫ ω, z ^ wholeAncestorCount (F ω) ∂P) = exp (-x₀ *
      (fellerMu α (r + s) * (1 - z) / (1 - fellerP α s (r + s) * z))) := by
  let w := 1 - z
  let c := fellerMu α s
  have hc : 0 ≤ c := by rw [show c = clusterMean (1 / 2) α s from mu_eq_clusterMean ..];
                         have := growth_pos α hs; unfold clusterMean; positivity
  have hw : w ∈ Icc 0 1 := ⟨sub_nonneg.mpr hz.2, sub_le_self _ hz.1⟩
  let v n (b : Fin n → Bool) (ω : Ω) := exp (-(c * volume.real (Ioc 0 (X ω : ℝ) ∩ cell n b)))
  let G n (ω : Ω) := ∏ b, (w * v n b ω + z)
  let N n (ω : Ω) := cellCount n (F ω)
  have hmG n : Measurable (G n) := by
    apply Finset.measurable_prod; intro b _
    exact ((((cell_length_measurable _).comp h.1).const_mul c).neg.exp.const_mul w).add_const z
  have hfactor n b ω : w * v n b ω + z ∈ Icc 0 1 := by
    have hv : 0 < v n b ω := exp_pos _
    have hv1 : v n b ω ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hc
        measureReal_nonneg))
    exact ⟨add_nonneg (mul_nonneg hw.1 hv.le) hz.1, by
      have := mul_le_of_le_one_right hw.1 hv1; dsimp [w] at *; linarith⟩
  have hG n ω : G n ω ∈ Icc 0 1 := ⟨Finset.prod_nonneg fun b _ ↦ (hfactor n b ω).1,
    Finset.prod_le_one₀ (fun b _ ↦ (hfactor n b ω).1) (fun b _ ↦ (hfactor n b ω).2)⟩
  have hmN n : Measurable (N n) := (measurable_cellCount n).comp h.2.1
  have hzN n : Measurable (fun ω ↦ z ^ N n ω) := (measurable_of_countable (z ^ ·)).comp (hmN n)
  have heq n : (∫ ω, z ^ N n ω ∂P) = ∫ ω, G n ω ∂P := by
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun ω ↦ pow_nonneg hz.1 _)
        (hzN n).aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae (.of_forall fun ω ↦ (hG n ω).1)
          (hmG n).aestronglyMeasurable]
    congr 1
    have hzw : ENNReal.ofReal w + ENNReal.ofReal z = 1 := by
      rw [← ENNReal.ofReal_add hw.1 hz.1]; simp [w]
    have hF := finite_cell_pgf h hs n _ _ hzw
    simpa only [N, G, v, c, ENNReal.ofReal_pow hz.1,
      ENNReal.ofReal_prod_of_nonneg (fun b _ ↦ (hfactor n b _).1),
      ENNReal.ofReal_add (mul_nonneg hw.1 (exp_pos _).le) hz.1, ENNReal.ofReal_mul hw.1] using hF
  have hlimN : Filter.Tendsto (fun n ↦ ∫ ω, z ^ N n ω ∂P) Filter.atTop
      (𝓝 (∫ ω, z ^ wholeAncestorCount (F ω) ∂P)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ ↦ 1) (fun n ↦
        (hzN n).aestronglyMeasurable)
      (integrable_const _) (fun n ↦ .of_forall fun ω ↦ ?_)
    · filter_upwards [ae_pure_atomic h hs] with ω hω
      apply tendsto_const_nhds.congr'
      filter_upwards [occupied_eventually_count _ hω.1 hω.2] with n hn
      rw [← cellCount_occupied] at hn
      rw [show N n ω = _ from (Nat.cast_inj (R := ℝ≥0∞)).mp hn]
    · rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hz.1 _)]
      exact pow_le_one₀ hz.1 hz.2
  have hlimG : Filter.Tendsto (fun n ↦ ∫ ω, G n ω ∂P) Filter.atTop (𝓝 (∫ ω, exp (-(w * c * X ω))
      ∂P)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ ↦ 1) (fun n ↦
        (hmG n).aestronglyMeasurable)
      (integrable_const _) (fun n ↦ .of_forall fun ω ↦ ?_)
    · exact .of_forall fun ω ↦ by simpa only [w, sub_sub_cancel] using cell_pgf_limit (X ω) hc hw
    · rw [Real.norm_eq_abs, abs_of_nonneg (hG n ω).1]; exact (hG n ω).2
  simp_rw [heq] at hlimN
  rw [tendsto_nhds_unique hlimN hlimG]
  have H := h.2.2.1 ⟨c * w, mul_nonneg hc hw.1⟩
  change (∫ ω, exp (-(c * w) * X ω) ∂P) = exp (-x₀ * fellerLaplaceExponent α r (c * w)) at H
  rw [pgf_exponent α hr hs hz] at H
  simpa only [neg_mul, mul_comm w c] using H

private lemma shifted_geometric_pgf (p : unitInterval) (hp : (p : ℝ) < 1) {z : ℝ} (hz : z ∈ Icc 0
    1) :
    (∫ m : ℕ, z ^ (m + 1) ∂geometricMeasure (unitInterval.symm p)) = (1 - p) * z / (1 - p * z) :=
        by
  have hps : unitInterval.symm p ≠ 0 := fun H ↦ hp.ne (congrArg Subtype.val
      (unitInterval.symm_eq_zero.mp H))
  have hpz : (p : ℝ) * z < 1 := (mul_le_of_le_one_right p.2.1 hz.2).trans_lt hp
  rw [integral_geometricMeasure hps]
  simp only [unitInterval.coe_symm_eq, sub_sub_cancel, smul_eq_mul]
  have H := (hasSum_geometric_of_lt_one (mul_nonneg p.2.1 hz.1) hpz).mul_left ((1 - (p:ℝ)) * z)
  rw [div_eq_mul_inv, ← H.tsum_eq]
  apply tsum_congr; intro n; rw [pow_succ, mul_pow]; ring

private lemma polya_probability (ν : ℝ≥0) (p : unitInterval) : IsProbabilityMeasure
    (polyaAeppliMeasure ν p) := by
  constructor
  rw [polyaAeppliMeasure, Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply, smul_eq_mul, Measure.map_apply (measurable_of_countable _)
      MeasurableSet.univ,
    preimage_univ, measure_univ, mul_one]
  simpa only [lintegral_countable', one_mul, lintegral_one] using
    (show (∫⁻ _ : ℕ, 1 ∂poissonMeasure ν) = 1 from by simp)

private lemma polya_pgf (ν : ℝ≥0) (p : unitInterval) (hp : (p : ℝ) < 1) {z : ℝ} (hz : z ∈ Icc 0
    1) :
    (∫ n : ℕ, z ^ n ∂polyaAeppliMeasure ν p) = exp (-(ν : ℝ) * ((1 - z) / (1 - p * z))) := by
  let g := (1 - (p:ℝ)) * z / (1 - p * z)
  have hprob := polya_probability ν p
  have hint : Integrable (fun n : ℕ ↦ z ^ n) (polyaAeppliMeasure ν p) :=
    (integrable_const (1 : ℝ)).mono' (measurable_of_countable _).aestronglyMeasurable
      (.of_forall fun n ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hz.1 _)]
        exact pow_le_one₀ hz.1 hz.2)
  have hf (l : ℕ) : (∫ n, z ^ n ∂(Measure.pi fun _ : Fin l ↦ geometricMeasure (unitInterval.symm
      p)).map
      (fun m ↦ ∑ i, (m i + 1))) = g ^ l := by
    rw [integral_map (measurable_of_countable _).aemeasurable (measurable_of_countable
        _).aestronglyMeasurable]
    simp_rw [← Finset.prod_pow_eq_pow_sum]
    rw [integral_fintype_prod_eq_pow (fun m : ℕ ↦ z ^ (m + 1)), shifted_geometric_pgf p hp hz,
        Fintype.card_fin]
  rw [polyaAeppliMeasure, integral_sum_measure hint]
  simp_rw [integral_smul_measure, smul_eq_mul, hf, ← measureReal_def,
      poissonMeasure_real_singleton]
  have H := (NormedSpace.expSeries_div_hasSum_exp ((ν : ℝ) * g)).mul_left (exp (-(ν:ℝ)))
  calc
    _ = exp (-(ν:ℝ)) * exp ((ν:ℝ) * g) := by
      rw [← Real.exp_eq_exp_ℝ] at H
      rw [← H.tsum_eq]; apply tsum_congr; intro n; rw [mul_pow]; ring
    _ = _ := by
      rw [← exp_add]; congr 1; dsimp [g]
      have hd : 1 - (p:ℝ) * z ≠ 0 := (sub_pos.mpr ((mul_le_of_le_one_right p.2.1 hz.2).trans_lt
          hp)).ne'
      field_simp [hd]; ring

private lemma ext_nat_pgf {μ ν : Measure ℕ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ z ∈ Icc (0 : ℝ) 1, (∫ j, z ^ j ∂μ) = ∫ j, z ^ j ∂ν) : μ = ν := by
  have he : MeasurableEmbedding (Nat.cast : ℕ → ℝ≥0) :=
    (measurable_of_countable _).measurableEmbedding Nat.cast_injective
  apply he.map_injective
  apply ext_laplace_nat
  intro n
  rw [he.integral_map, he.integral_map]
  have H := h (exp (-(n:ℝ))) ⟨(exp_pos _).le, exp_le_one_iff.mpr (by simp)⟩
  simpa only [← Real.exp_nat_mul, NNReal.coe_natCast, mul_comm] using H

private theorem whole_count_law {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P]
    {X : Ω → ℝ≥0} {F : Ω → FiniteMeasure ℝ} {α x₀ s t : ℝ} (h : IsFellerFamilyLaw P X F α x₀
        (t - s) s)
    (hx : 0 < x₀) (hs : 0 < s) (hst : s ≤ t) :
    ∃ p : unitInterval, (p : ℝ) = fellerP α s t ∧ HasLaw (fun ω ↦ wholeAncestorCount (F ω))
      (polyaAeppliMeasure (x₀ * fellerMu α t).toNNReal p) P := by
  have hp := geometric_tail_parameter α hs hst
  let p : unitInterval := ⟨_, hp.1, hp.2.le⟩
  let ν := (x₀ * fellerMu α t).toNNReal
  have hν : 0 ≤ x₀ * fellerMu α t := by
    rw [mu_eq_clusterMean]; have := growth_pos α (hs.trans_le hst); unfold clusterMean; positivity
  have hprob := polya_probability ν p
  have hm := aeMeasurable_count h hs
  refine ⟨p, rfl, hm, ext_nat_pgf fun z hz ↦ ?_⟩
  rw [integral_map hm (measurable_of_countable _).aestronglyMeasurable, polya_pgf ν p hp.2 hz,
    whole_pgf h hs (sub_nonneg.mpr hst) hz, sub_add_cancel]
  rw [show (ν : ℝ) = x₀ * fellerMu α t from Real.coe_toNNReal _ hν]
  change exp _ = exp (- (x₀ * fellerMu α t) * ((1 - z) / (1 - fellerP α s t * z)))
  congr 1; ring

private theorem first_three {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure
    P]
    (X : Ω → ℝ≥0) (F : Ω → FiniteMeasure ℝ) (α x₀ s t : ℝ) (hx₀ : 0 < x₀) (hs : 0 < s)
    (hst : s ≤ t) (hfeller : IsFellerFamilyLaw P X F α x₀ (t - s) s) :
    (∀ᵐ ω ∂P, (ancestorLabels (F ω)).Finite) ∧
    (∃ p : unitInterval, (p : ℝ) = fellerP α s t ∧
      HasLaw (fun ω => wholeAncestorCount (F ω))
        (polyaAeppliMeasure (Real.toNNReal (x₀ * fellerMu α t)) p) P) ∧
    (s = t → HasLaw (fun ω => wholeAncestorCount (F ω))
      (poissonMeasure (Real.toNNReal (x₀ * fellerMu α t))) P) := by
  obtain ⟨p, hp, hlaw⟩ := whole_count_law hfeller hx₀ hs hst
  refine ⟨(ae_pure_atomic hfeller hs).mono (fun _ h ↦ h.1), ⟨p, hp, hlaw⟩, ?_⟩
  rintro rfl
  exact founders_from_whole_law hs hp hlaw

private lemma survival_iff_count {μ : FiniteMeasure ℝ} (hf : (ancestorLabels μ).Finite)
    (hae : ∀ᵐ x ∂(μ : Measure ℝ), x ∈ ancestorLabels μ) :
    0 < μ.mass ↔ 0 < wholeAncestorCount μ := by
  rw [wholeAncestorCount, ncard_pos hf]
  constructor
  · intro hpos
    by_contra he
    have hd : ancestorLabels μ = ∅ := not_nonempty_iff_eq_empty.mp he
    have hzero : (μ : Measure ℝ) (ancestorLabels μ)ᶜ = 0 := ae_iff.mp hae
    rw [hd, compl_empty] at hzero
    change 0 < ((μ : Measure ℝ) univ).toNNReal at hpos
    simp only [hzero, ENNReal.toNNReal_zero, lt_self_iff_false] at hpos
  · rintro ⟨a, ha⟩
    change 0 < ((μ : Measure ℝ) univ).toNNReal
    exact ENNReal.toNNReal_pos (lt_of_lt_of_le ha (measure_mono (subset_univ _))).ne'
        (measure_ne_top _ _)

private lemma survival_cond_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P]
    {X : Ω → ℝ≥0} {F : Ω → FiniteMeasure ℝ} {α x₀ r s : ℝ} (h : IsFellerFamilyLaw P X F α x₀ r s)
    (hs : 0 < s) : cond P {ω | 0 < (F ω).mass} = cond P {ω | 0 < wholeAncestorCount (F ω)} := by
  have he : {ω | 0 < (F ω).mass} =ᵐ[P] {ω | 0 < wholeAncestorCount (F ω)} := by
    filter_upwards [ae_pure_atomic h hs] with ω hω
    exact survival_iff_count hω.1 hω.2
  simp only [ProbabilityTheory.cond, measure_congr he, Measure.restrict_congr_set he]

-- Bucketed and real labels eventually induce the same partition of every finite sample.
private lemma sample_bucket_eventual {n : ℕ} (a : Fin n → ℝ) :
    ∀ᶠ k in Filter.atTop, (range (bucket k ∘ a)).ncard = (range a).ncard := by
  classical
  let E := range a
  have hf : E.Finite := finite_range a
  have hsep : ∀ᶠ k in Filter.atTop, E.InjOn (bucket k) := by
    have hpair (i j : E) : ∀ᶠ k in Filter.atTop, bucket k i = bucket k j → i = j := by
      by_cases h : i = j
      · simp [h]
      · exact (bucket_eventually_distinct (Subtype.val_injective.ne h)).mono fun _ hi he ↦
          (hi he).elim
    filter_upwards [Filter.eventually_all.mpr (fun i ↦ Filter.eventually_all.mpr (hpair i))] with
        k hk i hi j hj he
    exact congrArg Subtype.val (hk ⟨i, hi⟩ ⟨j, hj⟩ he)
  filter_upwards [hsep] with k hk
  rw [range_comp]; exact hk.ncard_image

private lemma measurable_sample_bucket (n k j : ℕ) :
    MeasurableSet {a : Fin n → ℝ | (range (bucket k ∘ a)).ncard = j} := by
  let f (a : Fin n → ℝ) : Fin n → Fin k → Bool := bucket k ∘ a
  have hm : Measurable f := Measurable.of_eval fun i ↦ (measurable_bucket k).comp
      (measurable_pi_apply i)
  exact hm (t := {v : Fin n → Fin k → Bool | (range v).ncard = j}) (Set.toFinite _).measurableSet

private lemma sample_mesh_limit {n j : ℕ} (ρ : Measure (Fin n → ℝ)) [IsFiniteMeasure ρ] :
    Filter.Tendsto (fun k ↦ ρ {a | (range (bucket k ∘ a)).ncard = j}) Filter.atTop
      (𝓝 (ρ {a | (range a).ncard = j})) := by
  let B k := {a : Fin n → ℝ | (range (bucket k ∘ a)).ncard = j}
  let A := {a : Fin n → ℝ | (range a).ncard = j}
  have hb (a : Fin n → ℝ) : ∀ᶠ k in Filter.atTop, a ∈ B k ↔ a ∈ A := by
    filter_upwards [sample_bucket_eventual a] with k h
    exact (h.congr_left : _)
  have hA : MeasurableSet A := by
    have hset : A = ⋃ m : ℕ, ⋂ k ≥ m, B k := by
      ext a; simp only [mem_iUnion, mem_iInter]
      obtain ⟨m, hm⟩ := Filter.eventually_atTop.mp (hb a)
      constructor
      · exact fun ha ↦ ⟨m, fun k hk ↦ (hm k hk).mpr ha⟩
      · rintro ⟨l, hl⟩; exact (hm (max l m) (le_max_right ..)).mp (hl _ (le_max_left ..))
    rw [hset]; exact .iUnion fun m ↦ .iInter fun k ↦ .iInter fun _ ↦ measurable_sample_bucket n k j
  have hh := tendsto_lintegral_of_dominated_convergence (μ := ρ) (bound := fun _ ↦ 1)
    (F := fun k ↦ (B k).indicator (fun _ ↦ (1 : ℝ≥0∞))) (f := A.indicator (fun _ ↦ 1))
    (fun k ↦ measurable_const.indicator (measurable_sample_bucket n k j))
    (fun k ↦ .of_forall fun a ↦ by by_cases h : a ∈ B k <;> simp [h]) (by simp)
    (.of_forall fun a ↦ tendsto_const_nhds.congr' (by
      filter_upwards [hb a] with k h; simp only [indicator_apply, h]))
  have hB (k) : MeasurableSet (B k) := measurable_sample_bucket n k j
  simpa only [lintegral_indicator (hB _),
    lintegral_indicator hA, lintegral_const, Measure.restrict_apply_univ, one_mul] using hh

private abbrev CountsOn {k : ℕ} (S : Finset (Fin k)) (n : ℕ) :=
  {c : Fin k → ℕ // (∑ i, c i) = n ∧ ∀ i, (i ∈ S ↔ 0 < c i)}

private noncomputable def countsOnEquiv {k n : ℕ} (S : Finset (Fin k)) (hle : S.card ≤ n) :
    CountsOn S n ≃ Sym S (n - S.card) := by
  classical
  apply Equiv.trans _ (Sym.equivNatSumOfFintype S (n - S.card)).symm
  let put (d : S → ℕ) (i : Fin k) := if hi : i ∈ S then d ⟨i, hi⟩ + 1 else 0
  have hput (d : S → ℕ) : (∑ i, put d i) = (∑ i, d i) + S.card := by
    have h₁ : (∑ i ∈ S, put d i) = ∑ i, put d i := Finset.sum_subset (Finset.subset_univ _)
      fun i _ hi ↦ by simp [put, hi]
    rw [← h₁, ← Finset.sum_coe_sort S]
    simp [put, Finset.sum_add_distrib]
  let take (c : CountsOn S n) (i : S) := c.val i - 1
  have htk (c : CountsOn S n) : put (take c) = c.val := by
    funext i
    by_cases hi : i ∈ S
    · simp only [put, hi, dite_true, take]; have := (c.property.2 i).mp hi; omega
    · simp [put, hi, Nat.eq_zero_of_not_pos (mt (c.property.2 i).mpr hi)]
  refine ⟨(fun c ↦ ⟨take c, ?_⟩), (fun d ↦ ⟨put d.val, ?_, ?_⟩), ?_, ?_⟩
  · have H := hput (take c); rw [htk, c.property.1] at H; omega
  · rw [hput, d.property]; omega
  · intro i; by_cases hi : i ∈ S <;> simp [put, hi]
  · intro c; exact Subtype.ext (htk c)
  · intro d; apply Subtype.ext; funext i; simp [take, put]

-- Sum the flat-Dirichlet count masses over each possible support and positive composition.
private lemma flat_occupancy_coefficient {k n j : ℕ} (hj : 1 ≤ j) (hjn : j ≤ n) :
    (∑ S ∈ Finset.univ.powersetCard j, ∑' v : CountsOn S n,
      ∫⁻ w, ENNReal.ofReal (multinomialReal n w v.val) ∂dirichletMeasure (fun _ : Fin (k + 1) ↦
          (1 : ℝ))) =
      (n.factorial : ℝ≥0∞) * ((n - 1).choose (j - 1) : ℝ≥0∞) *
        ((k + 1).choose j : ℝ≥0∞) / ((k + 1).ascFactorial n : ℝ≥0∞) := by
  classical
  have hl (S : Finset (Fin (k + 1))) (hS : S ∈ Finset.univ.powersetCard j) : S.card = j :=
    (Finset.mem_powersetCard.mp hS).2
  have hterm (S : Finset (Fin (k + 1))) (hS : S ∈ Finset.univ.powersetCard j) :
      (∑' v : CountsOn S n, ∫⁻ w, ENNReal.ofReal (multinomialReal n w v.val)
          ∂dirichletMeasure (fun _ ↦ (1 : ℝ))) =
      ((n - 1).choose (j - 1) : ℝ≥0∞) * (n.factorial / ((k + 1).ascFactorial n : ℝ≥0∞)) := by
    let e := countsOnEquiv S (show S.card ≤ n by rw [hl S hS]; exact hjn)
    let finCounts : Fintype (CountsOn S n) := Fintype.ofEquiv _ e.symm
    have hc : Fintype.card (CountsOn S n) = (n - 1).choose (j - 1) := by
      rw [Fintype.card_congr e, Sym.card_sym_eq_choose, Fintype.card_coe, hl S hS,
        show j + (n - j) - 1 = n - 1 by omega, show n - j = n - 1 - (j - 1) by omega,
            Nat.choose_symm (by omega)]
    have hver (v : CountsOn S n) := flat_count_mass v.val v.property.1
    simp only [hver, tsum_fintype, Finset.sum_const, Finset.card_univ, hc, nsmul_eq_mul]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  simp only [div_eq_mul_inv]
  ring

private noncomputable def ltFactor (q : ℕ) (x : ℝ≥0) : ℝ≥0∞ := ENNReal.ofReal (exp (-(q : ℝ) * x))

private lemma ltFactor_bdd (q : ℕ) (x : ℝ≥0) : ltFactor q x ≤ 1 := by
  rw [ltFactor, ENNReal.ofReal_le_one]; exact exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr q.cast_nonneg) x.2)

private lemma measurable_ltFactor (q : ℕ) : Measurable (ltFactor q) := by unfold ltFactor; fun_prop

-- Replace one coordinate exponential at a time by an arbitrary bounded measurable factor.
private lemma ext_laplace_product {ι : Type*} [Fintype ι] {μ ν : Measure (ι → ℝ≥0)}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ q : ι → ℕ, (∫⁻ x, ∏ i, ltFactor (q i) (x i) ∂μ) = ∫⁻ x, ∏ i, ltFactor (q i) (x i) ∂ν) :
        μ = ν := by
  classical
  have expand (S : Finset ι) : ∀ f : ι → ℝ≥0 → ℝ≥0∞, (∀ j, Measurable (f j)) →
      (∀ j x, f j x ≤ 1) → (∀ j ∉ S, ∃ q, f j = ltFactor q) →
      (∫⁻ x, ∏ j, f j (x j) ∂μ) = ∫⁻ x, ∏ j, f j (x j) ∂ν := by
    induction S using Finset.induction_on with
    | empty =>
      intro f _ _ hq
      choose q hq using (fun i ↦ hq i (Finset.notMem_empty i))
      simpa only [hq] using h q
    | @insert i S hi ih =>
      intro f hf hb hq
      let T := Finset.univ \ {i}
      let d (x : ι → ℝ≥0) := ∏ j ∈ T, f j (x j)
      have hd : Measurable d := Finset.measurable_prod _ fun j _ ↦ (hf j).comp
          (measurable_pi_apply j)
      have hfin (ρ : Measure (ι → ℝ≥0)) [IsFiniteMeasure ρ] : IsFiniteMeasure (ρ.withDensity d) :=
          by
        constructor
        rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
        exact (lintegral_mono (g := fun _ ↦ 1) fun x ↦ Finset.prod_le_one (fun j _ ↦ hb j
            (x j))).trans_lt (by simp)
      let M (ρ : Measure (ι → ℝ≥0)) := (ρ.withDensity d).map (fun x ↦ x i)
      have hμd := hfin μ
      have hνd := hfin ν
      have transform (ρ : Measure (ι → ℝ≥0)) (g : ℝ≥0 → ℝ≥0∞) (hg : Measurable g) :
          (∫⁻ t, g t ∂M ρ) = ∫⁻ x, ∏ j, (Function.update f i g j) (x j) ∂ρ := by
        dsimp only [M]; rw [lintegral_map (μ := ρ.withDensity d) hg (measurable_pi_apply i),
            lintegral_withDensity_eq_lintegral_mul (g := fun x ↦ g (x i)) _ hd (hg.comp
            (measurable_pi_apply i))]
        apply lintegral_congr; intro x
        rw [Finset.prod_eq_prod_sdiff_singleton_mul (Finset.mem_univ i) (f := fun j ↦
            (Function.update f i g j) (x j)), Function.update_self]
        change (∏ j ∈ T, f j (x j)) * g (x i) = _
        apply congrArg (fun v ↦ v * g (x i))
        apply Finset.prod_congr rfl; intro j hj
        rw [Function.update_of_ne (fun he ↦ (Finset.mem_sdiff.mp hj).2 (Finset.mem_singleton.mpr
            he))]
      have hMN : M μ = M ν := by
        apply ext_laplace_nat
        intro n
        have heq := ih (Function.update f i (ltFactor n)) (fun j ↦ by
          by_cases hij : j = i <;> simp [hij, hf, measurable_ltFactor, Function.update_of_ne])
          (fun j x ↦ by by_cases hij : j = i <;> simp [hij, hb, ltFactor_bdd,
              Function.update_of_ne])
          (fun j hj ↦ by
            by_cases hij : j = i
            · subst j; exact ⟨n, Function.update_self ..⟩
            · rw [Function.update_of_ne hij]; exact hq j (by simp [hij, hj]))
        rw [← transform μ _ (measurable_ltFactor n),
          ← transform ν _ (measurable_ltFactor n)] at heq
        have hc : Continuous (fun x : ℝ≥0 ↦ exp (-(n:ℝ) * x)) := by fun_prop
        rw [integral_eq_lintegral_of_nonneg_ae (μ := M μ) (.of_forall fun _ ↦ (exp_pos _).le)
            hc.aestronglyMeasurable,
          integral_eq_lintegral_of_nonneg_ae (μ := M ν) (.of_forall fun _ ↦ (exp_pos _).le)
              hc.aestronglyMeasurable]
        exact congrArg ENNReal.toReal heq
      have hv := congrArg (fun ρ : Measure ℝ≥0 ↦ ∫⁻ t, f i t ∂ρ) hMN
      simpa only [transform _ _ (hf i), Function.update_eq_self] using hv
  apply Measure.ext_of_generateFrom_of_iUnion (univ.pi '' univ.pi (fun _ : ι ↦ {s : Set ℝ≥0 |
      MeasurableSet s}))
    (fun _ : ℕ ↦ (univ : Set (ι → ℝ≥0))) generateFrom_pi.symm isPiSystem_pi
    (iUnion_const _) (fun _ ↦ ⟨fun _ : ι ↦ (univ : Set ℝ≥0),
        (by intro j _; exact (MeasurableSet.univ : MeasurableSet (univ : Set ℝ≥0))),
        by simp⟩) (fun _ ↦ measure_ne_top _ _)
  rintro _ ⟨A, hA, rfl⟩
  have hm j : MeasurableSet (A j) := hA j (mem_univ _)
  have H := expand Finset.univ (fun j ↦ (A j).indicator (fun _ ↦ 1))
    (fun j ↦ measurable_const.indicator (hm j)) (fun j x ↦ by by_cases hx : x ∈ A j <;> simp [hx])
        (by simp)
  have he x : (∏ j, (A j).indicator (fun _ ↦ (1 : ℝ≥0∞)) (x j)) =
      (univ.pi A).indicator (fun _ ↦ 1) x := by simp only [indicator_apply, Finset.prod_boole,
          mem_univ_pi, Finset.mem_univ, true_implies]
  simpa only [he, lintegral_indicator (MeasurableSet.univ_pi hm), lintegral_const,
      Measure.restrict_apply_univ, one_mul] using H

private lemma measurable_pi_kernel {Ω ι E : Type*} [MeasurableSpace Ω] [Fintype ι]
    [MeasurableSpace E]
    (K : ι → Ω → Measure E) (hm : ∀ i, Measurable (K i)) [∀ i ω, IsProbabilityMeasure (K i ω)] :
    Measurable fun ω ↦ Measure.pi (fun i ↦ K i ω) := by
  apply Measurable.measure_of_isPiSystem generateFrom_pi.symm isPiSystem_pi
  · rintro _ ⟨A, hA, rfl⟩
    simp_rw [Measure.pi_pi]
    exact Finset.measurable_prod _ fun i _ ↦ (Measure.measurable_coe (hA i (mem_univ i))).comp
        (hm i)
  · simp only [measure_univ, measurable_const]

private lemma integral_ltFactor_prod {ι : Type*} [Fintype ι] (q : ι → ℕ) (μ : Measure (ι → ℝ≥0))
    [IsFiniteMeasure μ] :
    (∫⁻ x, ∏ i, ltFactor (q i) (x i) ∂μ) = ENNReal.ofReal (∫ x, ∏ i, exp (-(q i : ℝ) * x i) ∂μ) :=
        by
  let f (x : ι → ℝ≥0) := ∏ i, exp (-(q i : ℝ) * x i)
  have hm : Measurable f := Finset.measurable_prod _ fun i _ ↦ by fun_prop
  have h0 x : 0 ≤ f x := Finset.prod_nonneg fun i _ ↦ (exp_pos _).le
  have h1 x : f x ≤ 1 := Finset.prod_le_one₀ (fun i _ ↦ (exp_pos _).le) (fun i _ ↦
      exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (q i).cast_nonneg) (x i).2))
  have hint : Integrable f μ := (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable
    (.of_forall fun x ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (h0 x)]; exact h1 x)
  rw [ofReal_integral_eq_lintegral_ofReal hint (.of_forall h0)]
  exact lintegral_congr fun x ↦ (ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ (exp_pos _).le)).symm

-- The vector of masses on any finite disjoint family has the mixture of independent transition
-- laws.
private lemma mass_vector_law {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ≥0} {F : Ω → FiniteMeasure ℝ} {α x₀ r s : ℝ}
    (h : IsFellerFamilyLaw P X F α x₀ r s) (hs : 0 < s) (A : ι → Set ℝ) (hA : ∀ i,
        MeasurableSet (A i))
    (hd : Pairwise fun i j ↦ Disjoint (A i) (A j)) :
    P.map (fun ω i ↦ F ω (A i)) = P.bind (fun ω ↦ Measure.pi (fun i ↦ transitionKernel (1 / 2) α s
      (volume.real (Ioc 0 (X ω : ℝ) ∩ A i)).toNNReal)) := by
  let V (ω : Ω) (i : ι) := F ω (A i)
  let L (ω : Ω) (i : ι) := volume.real (Ioc 0 (X ω : ℝ) ∩ A i)
  let K i (ω : Ω) := transitionKernel (1 / 2) α s (L ω i).toNNReal
  have hmV : Measurable V := Measurable.of_eval fun i ↦
    ((Measure.measurable_coe (hA i)).comp (measurable_subtype_coe.comp h.2.1)).ennreal_toNNReal
  have hmL i : Measurable (fun ω ↦ L ω i) := (cell_length_measurable _).comp h.1
  have hmK i : Measurable (K i) := (measurable_transition α s hs).comp ((by fun_prop : Measurable
      Real.toNNReal).comp (hmL i))
  have hprob i ω : IsProbabilityMeasure (K i ω) := isProbabilityMeasure_transitionKernel
      (by norm_num) ..
  have hprod := measurable_pi_kernel K hmK
  have hmix : IsProbabilityMeasure (P.bind (fun ω ↦ Measure.pi (fun i ↦ K i ω))) := by
    constructor; rw [Measure.bind_apply MeasurableSet.univ hprod.aemeasurable]; simp
  change P.map V = P.bind (fun ω ↦ Measure.pi (fun i ↦ K i ω))
  apply ext_laplace_product; intro q
  have hm : Measurable (fun x : ι → ℝ≥0 ↦ ∏ i, ltFactor (q i) (x i)) :=
    Finset.measurable_prod _ fun i _ ↦ (measurable_ltFactor _).comp (measurable_pi_apply i)
  rw [integral_ltFactor_prod, integral_map hmV.aemeasurable
    (show Measurable (fun x : ι → ℝ≥0 ↦ ∏ i, exp (-(q i : ℝ) * x i))
        by fun_prop).aestronglyMeasurable,
    Measure.lintegral_bind hprod.aemeasurable hm.aemeasurable]
  let ψ i := fellerLaplaceExponent α s (q i)
  have hψ i : 0 ≤ ψ i := (exponent_bounds α hs (q i)).1
  have hval (ω : Ω) : (∫⁻ x, ∏ i, ltFactor (q i) (x i) ∂Measure.pi (fun i ↦ K i ω)) =
      ENNReal.ofReal (exp (-(∑ i, L ω i * ψ i))) := by
    rw [integral_ltFactor_prod, integral_fintype_prod_eq_prod (fun i (x : ℝ≥0) ↦ exp (-(q i : ℝ) *
        x))]
    have hI i : (∫ x : ℝ≥0, exp (-(q i : ℝ) * x) ∂K i ω) = exp (-(L ω i * ψ i)) := by
      simpa only [K, ψ, neg_mul, Real.coe_toNNReal _ (show 0 ≤ L ω i from measureReal_nonneg),
          ← exponent_eq] using
        integral_exp_neg_mul_transitionKernel (b := 1 / 2) (r := α) (by norm_num) hs.le
            (L ω i).toNNReal (u := q i) (by positivity)
    simp_rw [hI, ← Finset.sum_neg_distrib, Real.exp_sum]
  simp_rw [hval]
  have hmR : Measurable (fun ω ↦ exp (-(∑ i, L ω i * ψ i))) :=
    (Finset.measurable_sum _ fun i _ ↦ (hmL i).mul_const _).neg.exp
  have hIR : Integrable (fun ω ↦ exp (-(∑ i, L ω i * ψ i))) P :=
    (integrable_const (1 : ℝ)).mono' hmR.aestronglyMeasurable (.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), exp_le_one_iff]; exact neg_nonpos.mpr
          (Finset.sum_nonneg fun i _ ↦ mul_nonneg measureReal_nonneg (hψ i)))
  rw [← ofReal_integral_eq_lintegral_ofReal hIR (.of_forall fun _ ↦ (exp_pos _).le)]
  congr 1
  have H := joint_mass_transform h A hA hd (B := univ) MeasurableSet.univ (fun i ↦ (q i : ℝ≥0))
  simp only [preimage_univ, Measure.restrict_univ, NNReal.coe_natCast] at H
  simp_rw [← Real.exp_sum, neg_mul, ← Finset.sum_neg_distrib] at *
  have hV (ω i) : (V ω i : ℝ) = (F ω : Measure ℝ).real (A i) := rfl
  simpa only [hV, L, ψ, mul_comm] using H

private lemma erlang_pow_lap {a : ℕ} (ha : 0 < a) {θ : ℝ} (hθ : 0 < θ) (d q : ℕ) :
    let f := fun x : ℝ≥0 ↦ (x : ℝ) ^ d * exp (-(q : ℝ) * x)
    Integrable f (erlang a θ) ∧ (∫ x, f x ∂erlang a θ) =
      (a.ascFactorial d : ℝ) * θ ^ a / (θ + q) ^ (a + d) := by
  intro f
  have hm : Measurable f := by dsimp [f]; fun_prop
  have h0 : (0 : ℝ) < a := by exact_mod_cast ha
  have he : (f ∘ Real.toNNReal) =ᵐ[gammaMeasure a θ] (fun x ↦ x ^ d * exp (-((q:ℝ) * x))) := by
    filter_upwards [ae_nonneg_gammaMeasure (a:ℝ) θ] with x hx
    simp only [f, Function.comp_apply, Real.coe_toNNReal _ hx, neg_mul]
  rw [erlang, ite_eq_right ha.ne', integrable_map_measure hm.aestronglyMeasurable (by fun_prop),
    integral_map (by fun_prop) hm.aestronglyMeasurable]
  have hi := integrable_pow_mul_exp_neg_mul_gammaMeasure (c := (q:ℝ)) h0 hθ (by positivity) d
  refine ⟨hi.congr he.symm, (integral_congr_ae he).trans ?_⟩
  rw [integral_pow_mul_exp_neg_mul_gammaMeasure h0 hθ (by positivity),
    ascPochhammer_nat_eq_natCast_ascFactorial, ← Nat.cast_add, Real.rpow_natCast,
        Real.rpow_natCast]

private lemma gamma_product_transform {ι : Type*} [Fintype ι] (a d : ι → ℕ) (ha : ∀ i, 0 < a i)
    {θ : ℝ} (hθ : 0 < θ) (q : ℕ) :
    (∫⁻ x, (∏ i, (x i : ℝ≥0∞) ^ (d i)) * ltFactor q (∑ i, x i)
      ∂Measure.pi (fun i ↦ erlang (a i) θ)) =
      ENNReal.ofReal ((∏ i, ((a i).ascFactorial (d i) : ℝ)) * θ ^ (∑ i, a i) /
        (θ + q) ^ ((∑ i, a i) + ∑ i, d i)) := by
  let f (i : ι) (x : ℝ≥0) := (x : ℝ) ^ (d i) * exp (-(q:ℝ) * x)
  have hp i : IsProbabilityMeasure (erlang (a i) θ) := by
    rw [erlang, ite_eq_right (ha i).ne']
    have hγ := isProbabilityMeasure_gammaMeasure (show 0 < (a i : ℝ) by exact_mod_cast ha i) hθ
    exact (Measure.isProbabilityMeasure_map_iff (by fun_prop : AEMeasurable Real.toNNReal
        (gammaMeasure (a i) θ))).mpr hγ
  have hn i x : 0 ≤ f i x := by dsimp [f]; positivity
  have hi := Integrable.fintype_prod (fun i ↦ (erlang_pow_lap (ha i) hθ (d i) q).1)
  have he (x : ι → ℝ≥0) : (∏ i, (x i : ℝ≥0∞) ^ (d i)) * ltFactor q (∑ i, x i) =
      ENNReal.ofReal (∏ i, f i (x i)) := by
    have hh : 0 ≤ ∏ i, (x i : ℝ) ^ d i := Finset.prod_nonneg fun i _ ↦ pow_nonneg (x i).2 _
    rw [Finset.prod_mul_distrib, ← Real.exp_sum, ← Finset.mul_sum, ENNReal.ofReal_mul hh,
      ENNReal.ofReal_prod_of_nonneg (s := Finset.univ) (f := fun i ↦ (x i : ℝ) ^ d i) (fun i _ ↦
          pow_nonneg (x i).2 _)]
    simp only [ltFactor, NNReal.coe_sum, ENNReal.ofReal_pow (NNReal.coe_nonneg _),
        ENNReal.ofReal_coe_nnreal]
  simp_rw [he]
  rw [← ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun x ↦ Finset.prod_nonneg fun i _ ↦
      hn i (x i)),
    integral_fintype_prod_eq_prod f]
  simp only [f, (erlang_pow_lap (ha _) hθ _ _).2, Finset.prod_div_distrib,
      Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, Finset.sum_add_distrib]

private noncomputable def tiltedTotal {ι : Type*} [Fintype ι] (a d : ι → ℕ) (θ : ℝ) : Measure
    ℝ≥0 :=
  ((Measure.pi fun i ↦ erlang (a i) θ).withDensity (fun x ↦ ∏ i, (x i : ℝ≥0∞) ^ (d i))).map
      (fun x ↦ ∑ i, x i)

private lemma tiltedTotal_integral {ι : Type*} [Fintype ι] (a d : ι → ℕ) (θ : ℝ)
    (f : ℝ≥0 → ℝ≥0∞) (hf : Measurable f) : (∫⁻ t, f t ∂tiltedTotal a d θ) =
      ∫⁻ x, (∏ i, (x i : ℝ≥0∞) ^ (d i)) * f (∑ i, x i) ∂(Measure.pi fun i ↦ erlang (a i) θ) := by
  rw [tiltedTotal, lintegral_map hf (by fun_prop), lintegral_withDensity_eq_lintegral_mul _
    (by fun_prop) (g := fun x : ι → ℝ≥0 ↦ f (∑ i, x i)) (by fun_prop)]
  rfl

private lemma tiltedTotal_lt {ι : Type*} [Fintype ι] (a d : ι → ℕ) (ha : ∀ i, 0 < a i)
    {θ : ℝ} (hθ : 0 < θ) (q : ℕ) :
    (∫⁻ t, ltFactor q t ∂tiltedTotal a d θ) = ENNReal.ofReal ((∏ i, ((a i).ascFactorial (d i) :
        ℝ)) *
      θ ^ (∑ i, a i) / (θ + q) ^ ((∑ i, a i) + ∑ i, d i)) := by
  rw [tiltedTotal_integral _ _ _ _ (measurable_ltFactor _), gamma_product_transform a d ha hθ]

private lemma tiltedTotal_finite {ι : Type*} [Fintype ι] (a d : ι → ℕ) (ha : ∀ i, 0 < a i)
    {θ : ℝ} (hθ : 0 < θ) : IsFiniteMeasure (tiltedTotal a d θ) := by
  constructor
  have hlt := (tiltedTotal_lt a d ha hθ 0).trans_lt ENNReal.ofReal_lt_top
  simpa [ltFactor] using hlt

-- The tilted total of exponential masses is a constant times the tilted total of a single
-- Erlang variable.
private lemma exponential_tilt_eq {k n : ℕ} (c : Fin (k + 1) → ℕ) (hc : ∑ i, c i = n)
    {θ : ℝ} (hθ : 0 < θ) :
    tiltedTotal (fun _ ↦ 1) c θ = ENNReal.ofReal ((∏ i, ((c i).factorial : ℝ)) / ((k +
        1).ascFactorial n : ℝ)) •
      tiltedTotal (fun _ : Fin 1 ↦ k + 1) (fun _ ↦ n) θ := by
  let C := (∏ i, ((c i).factorial : ℝ)) / ((k + 1).ascFactorial n : ℝ)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hC' : ENNReal.ofReal C ≠ ⊤ := ENNReal.ofReal_ne_top
  have hμ := tiltedTotal_finite _ c (fun _ ↦ Nat.zero_lt_one) hθ
  have hν := tiltedTotal_finite (fun _ : Fin 1 ↦ k + 1) (fun _ ↦ n) (fun _ ↦ Nat.succ_pos _) hθ
  let ν := tiltedTotal (fun _ : Fin 1 ↦ k + 1) (fun _ ↦ n) θ
  have hf : IsFiniteMeasure (ENNReal.ofReal C • ν) := ⟨by
    rw [smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _
        _)⟩
  change _ = ENNReal.ofReal C • ν
  apply ext_laplace_nat; intro q
  have heq : (∫⁻ t, ltFactor q t ∂tiltedTotal (fun _ ↦ 1) c θ) = ∫⁻ t,
      ltFactor q t ∂(ENNReal.ofReal C • ν) := by
    rw [tiltedTotal_lt _ c (fun _ ↦ Nat.zero_lt_one) hθ, lintegral_smul_measure, smul_eq_mul]
    simp only [ν, tiltedTotal_lt _ _ (fun _ ↦ Nat.succ_pos _) hθ, Nat.one_ascFactorial, hc,
      Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, mul_one,
      Fin.prod_univ_one, ← ENNReal.ofReal_mul hC]
    congr 1; dsimp [C]
    have hdf : 0 < (k + 1).ascFactorial n := Nat.ascFactorial_pos _ _
    field_simp [show ((k + 1).ascFactorial n : ℝ) ≠ 0 by exact_mod_cast hdf.ne']
    simp [mul_comm]
  have hme : Continuous (fun t : ℝ≥0 ↦ exp (-(q:ℝ) * t)) := by fun_prop
  simpa only [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ (exp_pos _).le)
      hme.aestronglyMeasurable, ltFactor] using congrArg ENNReal.toReal heq

private lemma exponential_proportions_moment {k n : ℕ} (c : Fin (k + 1) → ℕ) (hc : ∑ i, c i = n)
    {θ : ℝ} (hθ : 0 < θ) :
    (∫⁻ x : Fin (k + 1) → ℝ≥0, ∏ i, ((x i : ℝ≥0∞) / ((∑ i, x i : ℝ≥0) : ℝ≥0∞)) ^ (c i)
       ∂Measure.pi (fun _ ↦ erlang 1 θ)) =
      ENNReal.ofReal ((∏ i, ((c i).factorial : ℝ)) / ((k + 1).ascFactorial n : ℝ)) := by
  let f (t : ℝ≥0) : ℝ≥0∞ := ((t : ℝ≥0∞) ^ n)⁻¹
  have hf : Measurable f := by dsimp [f]; fun_prop
  have hH := congrArg (fun ρ : Measure ℝ≥0 ↦ ∫⁻ t, f t ∂ρ) (exponential_tilt_eq c hc hθ)
  rw [tiltedTotal_integral _ _ _ f hf, lintegral_smul_measure, smul_eq_mul,
    tiltedTotal_integral _ _ _ f hf] at hH
  simp only [Fin.prod_univ_one, Fin.sum_univ_one] at hH
  have hEr : IsProbabilityMeasure (erlang (k + 1) θ) := by
    rw [erlang, ite_eq_right (Nat.succ_ne_zero k)]
    exact (Measure.isProbabilityMeasure_map_iff (by fun_prop : AEMeasurable Real.toNNReal
        (gammaMeasure (k + 1 : ℕ) θ))).mpr
      (isProbabilityMeasure_gammaMeasure (by positivity) hθ)
  have hpos : ∀ᵐ t ∂erlang (k + 1) θ, t ≠ 0 := by
    rw [erlang, ite_eq_right (Nat.succ_ne_zero k), ae_map_iff (by fun_prop : AEMeasurable
        Real.toNNReal (gammaMeasure (k + 1 : ℕ) θ)) (by measurability)]
    have h0 : ∀ᵐ t ∂gammaMeasure ((k + 1 : ℕ) : ℝ) θ, t ≠ 0 :=
      (withDensity_absolutelyContinuous ..).ae_le (measure_eq_zero_iff_ae_notMem.mp
          (measure_singleton (μ := (volume : Measure ℝ)) 0))
    filter_upwards [ae_nonneg_gammaMeasure ((k + 1 : ℕ):ℝ) θ, h0] with t ht hne
    exact ne_of_gt (Real.toNNReal_pos.mpr (lt_of_le_of_ne ht hne.symm))
  have hI : (∫⁻ x : Fin 1 → ℝ≥0, (x 0 : ℝ≥0∞) ^ n * f (x 0) ∂Measure.pi (fun _ ↦ erlang (k + 1)
      θ)) = 1 := by
    have ha := (measurePreserving_eval (fun _ : Fin 1 ↦ erlang (k + 1) θ)
        0).quasiMeasurePreserving.ae hpos
    rw [lintegral_congr_ae (g := fun _ ↦ 1)]; · simp
    filter_upwards [ha] with x hx
    exact ENNReal.mul_inv_cancel (pow_ne_zero _ (by exact_mod_cast hx)) (ENNReal.pow_ne_top
        (by simp))
  rw [hI, mul_one] at hH
  rw [← hH]; apply lintegral_congr; intro x
  simp only [div_eq_mul_inv, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hc, f]
  congr 1
  rw [← ENNReal.rpow_natCast, ENNReal.inv_rpow, ENNReal.rpow_natCast]

private noncomputable def draw {ι : Type*} [Fintype ι] (n j : ℕ) (v : ι → ℝ≥0) : ℝ≥0∞ :=
  ∑ w : Fin n → ι, if (range w).ncard = j then
    ∏ r, ((v (w r) : ℝ≥0∞) / ((∑ i, v i : ℝ≥0) : ℝ≥0∞)) else 0

private lemma measurable_draw {ι : Type*} [Fintype ι] (n j : ℕ) : Measurable (draw (ι :=
    ι) n j) := by
  classical
  apply Finset.measurable_sum; intro w _
  by_cases h : (range w).ncard = j <;> simp only [h, ite_true, ite_false]
  · fun_prop
  · exact measurable_const

private lemma draw_le_one {ι : Type*} [Fintype ι] (n j : ℕ) (v : ι → ℝ≥0) : draw n j v ≤ 1 := by
  classical
  let W (i : ι) := (v i : ℝ≥0∞) / ((∑ i, v i : ℝ≥0) : ℝ≥0∞)
  have hW : (∑ i, W i) ≤ 1 := by
    dsimp only [W]; simp only [div_eq_mul_inv, ← Finset.sum_mul]
    norm_cast
    exact ENNReal.mul_inv_le_one _
  calc _ ≤ ∑ w : Fin n → ι, ∏ r, W (w r) := Finset.sum_le_sum fun w _ ↦ by split_ifs <;> simp [W]
       _ = (∑ i, W i) ^ n := by
         simpa using (Fintype.prod_sum (fun (_ : Fin n) i ↦ W i)).symm
       _ ≤ 1 := pow_le_one₀ (by positivity) hW

private lemma word_multiplicity {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} (w : Fin n → ι)
    (f : ι → ℝ≥0∞) :
    (∏ r, f (w r)) = ∏ i, f i ^ (Finset.univ.filter (fun r ↦ w r = i)).card := by
  classical
  rw [← Finset.prod_fiberwise (s := Finset.univ) w (fun r ↦ f (w r))]
  apply Finset.prod_congr rfl; intro i _
  rw [← Finset.prod_const]; apply Finset.prod_congr rfl; intro r hr
  rw [(Finset.mem_filter.mp hr).2]

private lemma count_word_sum {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} (w : Fin n → ι) :
    ∑ i, (Finset.univ.filter (fun r ↦ w r = i)).card = n := by
  simpa using Finset.sum_card_fiberwise_eq_card_filter
    (s := Finset.univ) (t := Finset.univ) w

private lemma sum_by_word_counts {k n j : ℕ} (hjn : j ≤ n) (g : (Fin (k + 1) → ℕ) → ℝ≥0∞) :
    (∑ w : Fin n → Fin (k + 1), if (range w).ncard = j then
      g (fun i ↦ (Finset.univ.filter (fun r ↦ w r = i)).card) else 0) =
      ∑ S ∈ Finset.univ.powersetCard j, ∑' v : CountsOn S n, (Nat.multinomial Finset.univ v.val :
          ℝ≥0∞) * g v.val := by
  classical
  let C (w : Fin n → Fin (k + 1)) (i : Fin (k + 1)) := (Finset.univ.filter (fun r ↦ w r = i)).card
  let B (w : Fin n → Fin (k + 1)) := Finset.univ.image w
  have hmem w i : i ∈ B w ↔ 0 < C w i := by simp [B, C, Finset.card_pos,
      Finset.filter_nonempty_iff]
  have hcard w : (range w).ncard = (B w).card := by
    have hB : (B w : Set (Fin (k + 1))) = range w := by simp [B]
    rw [← hB, Set.ncard_coe_finset]
  have hS (S : Finset (Fin (k + 1))) (hS : S ∈ Finset.univ.powersetCard j) :
      (∑' v : CountsOn S n, (Nat.multinomial Finset.univ v.val : ℝ≥0∞) * g v.val) =
      ∑ w : Fin n → Fin (k + 1), if B w = S then g (C w) else 0 := by
    have hcS := (Finset.mem_powersetCard.mp hS).2
    let fi : Fintype (CountsOn S n) := Fintype.ofEquiv _ (countsOnEquiv S (by omega)).symm
    have hrow (v : CountsOn S n) : (Nat.multinomial Finset.univ v.val : ℝ≥0∞) * g v.val =
        ∑ w : Fin n → Fin (k + 1), if C w = v.val then g v.val else 0 := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      rw [show (Finset.univ.filter (fun w : Fin n → Fin (k + 1) ↦ C w = v.val)).card = _ from
        (card_filter_counts_eq n v.val).trans (ite_eq_left v.property.1)]
    simp only [tsum_fintype, hrow]; rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro w _
    by_cases he : B w = S
    · let v : CountsOn S n := ⟨C w, count_word_sum w, he ▸ hmem w⟩
      rw [ite_eq_left he, Finset.sum_eq_single v]
      · simp [v]
      · intro u _ hu; exact ite_eq_right (fun hv ↦ hu (Subtype.ext hv.symm))
      · simp
    · rw [ite_eq_right he]; apply Finset.sum_eq_zero; intro u _
      apply ite_eq_right; intro hv; apply he; ext i; rw [hmem, hv, u.property.2]
  rw [Finset.sum_congr rfl hS, Finset.sum_comm]; apply Finset.sum_congr rfl; intro w _
  simp only [hcard, Finset.sum_ite_eq, Finset.mem_powersetCard, Finset.subset_univ, true_and, C]

private noncomputable def occupancyCoeff (n j k : ℕ) : ℝ≥0∞ :=
  (n.factorial : ℝ≥0∞) * ((n - 1).choose (j - 1) : ℝ≥0∞) * (k.choose j : ℝ≥0∞) / (k.ascFactorial
      n : ℝ≥0∞)

private lemma draw_iid_exp {k n j : ℕ} (hj : 1 ≤ j) (hjn : j ≤ n) {θ : ℝ} (hθ : 0 < θ) :
    (∫⁻ y : Fin (k + 1) → ℝ≥0, draw n j y ∂Measure.pi (fun _ ↦ erlang 1 θ)) = occupancyCoeff n j
        (k + 1) := by
  classical
  let C (w : Fin n → Fin (k + 1)) (i : Fin (k + 1)) := (Finset.univ.filter (fun r ↦ w r = i)).card
  let g (c : Fin (k + 1) → ℕ) := ENNReal.ofReal ((∏ i, ((c i).factorial : ℝ)) / ((k +
      1).ascFactorial n : ℝ))
  let W (y : Fin (k + 1) → ℝ≥0) i := (y i : ℝ≥0∞) / ((∑ i, y i : ℝ≥0) : ℝ≥0∞)
  have hm (w : Fin n → Fin (k + 1)) : Measurable (fun y ↦ if (range w).ncard = j then ∏ r,
      W y (w r) else 0) := by
    split_ifs <;> first | exact measurable_const | (dsimp only [W]; fun_prop)
  unfold draw
  rw [lintegral_finsetSum (f := fun w y ↦ if (range w).ncard = j then ∏ r, W y (w r) else 0) _
      (fun w _ ↦ hm w)]
  have hterm w : (∫⁻ y : Fin (k + 1) → ℝ≥0, (if (range w).ncard = j then ∏ r, W y (w r) else 0)
      ∂Measure.pi (fun _ ↦ erlang 1 θ)) =
      if (range w).ncard = j then g (C w) else 0 := by
    split_ifs with h
    · simp_rw [word_multiplicity w]; exact exponential_proportions_moment (C w) (count_word_sum w)
        hθ
    · simp
  simp_rw [hterm]
  rw [sum_by_word_counts hjn g, occupancyCoeff, ← flat_occupancy_coefficient hj hjn (k := k)]
  apply Finset.sum_congr rfl; intro S _; apply tsum_congr; intro v
  rw [flat_count_mass _ v.property.1]
  dsimp only [g]
  rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast Nat.ascFactorial_pos k n),
    ← Nat.cast_prod, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast,
    ← mul_div_assoc, ← Nat.cast_mul, Nat.mul_comm (Nat.multinomial _ _), Nat.multinomial_spec,
        v.property.1]

private noncomputable def pad {ι : Type*} [DecidableEq ι] {m : ℕ} (S : Finset ι)
    (e : Fin m ≃ S) (y : Fin m → ℝ≥0) (i : ι) : ℝ≥0 := if hi : i ∈ S then y (e.symm ⟨i, hi⟩) else 0

private lemma sum_pad {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ} (S : Finset ι)
    (e : Fin m ≃ S) (y : Fin m → ℝ≥0) : (∑ i, pad S e y i) = ∑ i, y i := by
  rw [← Finset.sum_subset (Finset.subset_univ S) (fun i _ hi ↦ by simp [pad, hi]),
      ← Finset.sum_coe_sort]
  simpa [pad] using e.symm.sum_comp y

private lemma draw_pad {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ} (S : Finset ι)
    (e : Fin m ≃ S) (y : Fin m → ℝ≥0) (n j : ℕ) : draw n j (pad S e y) = draw n j y := by
  classical
  let E (i : Fin m) : ι := (e i).val
  have he : Function.Injective E := Subtype.val_injective.comp e.injective
  let I (w : Fin n → Fin m) := E ∘ w
  have hi : Function.Injective I := fun _ _ h ↦ funext fun r ↦ he (congrFun h r)
  let term (w : Fin n → ι) := if (range w).ncard = j then
    ∏ r, ((pad S e y (w r) : ℝ≥0∞) / ((∑ i, y i : ℝ≥0) : ℝ≥0∞)) else 0
  have hterm w (hw : w ∉ Finset.univ.image I) : term w = 0 := by
    have hnot : ¬∀ r, w r ∈ S := by
      intro h; apply hw
      exact Finset.mem_image.mpr ⟨fun r ↦ e.symm ⟨w r, h r⟩, Finset.mem_univ _, funext fun r ↦
          by simp [I, E]⟩
    obtain ⟨r, hr⟩ := not_forall.mp hnot
    dsimp only [term]; split_ifs
    · exact Finset.prod_eq_zero (Finset.mem_univ r) (by simp [pad, hr])
    · rfl
  simp only [draw, sum_pad]
  change (∑ w, term w) = _
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image I)) (fun i _ hi ↦ hterm i hi),
    Finset.sum_image (fun _ _ _ _ h ↦ hi h)]
  apply Finset.sum_congr rfl; intro w _
  have hcard : (range (I w)).ncard = (range w).ncard := by rw [show I w = E ∘ w from rfl,
      range_comp, he.injOn.ncard_image]
  simp only [term, hcard]; split_ifs <;> simp [I, E, pad]

private lemma erlang_prob (a : ℕ) {θ : ℝ} (hθ : 0 < θ) : IsProbabilityMeasure (erlang a θ) := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp only [erlang, ite_true]; infer_instance
  · rw [erlang, ite_eq_right ha.ne']; apply (Measure.isProbabilityMeasure_map_iff
      (by fun_prop)).mpr
    exact isProbabilityMeasure_gammaMeasure (by exact_mod_cast ha) hθ

private lemma erlang_pos (a : ℕ) (ha : 0 < a) (θ : ℝ) : ∀ᵐ t ∂erlang a θ, t ≠ 0 := by
  rw [erlang, ite_eq_right ha.ne', ae_map_iff (by fun_prop : AEMeasurable Real.toNNReal
      (gammaMeasure a θ)) (by measurability)]
  have h0 : ∀ᵐ t ∂gammaMeasure a θ, t ≠ 0 := (withDensity_absolutelyContinuous ..).ae_le
    (measure_eq_zero_iff_ae_notMem.mp (measure_singleton (μ := (volume : Measure ℝ)) 0))
  filter_upwards [ae_nonneg_gammaMeasure (a : ℝ) θ, h0] with t ht hne
  exact ne_of_gt (Real.toNNReal_pos.mpr (lt_of_le_of_ne ht hne.symm))

private lemma erlang_good_map {ι : Type*} [Fintype ι] [DecidableEq ι] (l : ι → ℕ) (hl : ∀ i,
    l i ≤ 1)
    {θ : ℝ} (hθ : 0 < θ) : let S := Finset.univ.filter (fun i ↦ 0 < l i)
    ∀ e : Fin S.card ≃ S, Measure.pi (fun i ↦ erlang (l i) θ) =
      (Measure.pi fun _ : Fin S.card ↦ erlang 1 θ).map (pad S e) := by
  intro S e
  classical
  have hp i := erlang_prob (l i) hθ
  have hp1 := erlang_prob 1 hθ
  have hm : Measurable (pad S e) := Measurable.of_eval fun i ↦ by by_cases hi : i ∈ S <;> simp
      [pad, hi, measurable_pi_apply, measurable_const]
  apply Measure.pi_eq
  intro A hA
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hA)]
  have hgood i : i ∈ S ↔ 0 < l i := by simp [S]
  by_cases hpass : ∀ i ∉ S, (0 : ℝ≥0) ∈ A i
  · have hpre : pad S e ⁻¹' univ.pi A = univ.pi (fun j : Fin S.card ↦ A (e j).val) := by
      ext y; simp only [mem_preimage, mem_univ_pi]; constructor
      · intro H j; simpa [pad] using H (e j).val
      · intro H i; by_cases hi : i ∈ S
        · have H' := H (e.symm ⟨i, hi⟩)
          rw [e.apply_symm_apply] at H'; simpa only [pad, dite_eq_left hi] using H'
        · simpa [pad, hi] using hpass i hi
    rw [hpre, Measure.pi_pi, ← Finset.prod_subset (Finset.subset_univ S) (fun i _ hi ↦ by
      have hl0 : l i = 0 := Nat.eq_zero_of_not_pos (mt (hgood i).mpr hi)
      simp [hl0, erlang, Measure.dirac_apply' _ (hA i), hpass i hi]), ← Finset.prod_coe_sort S]
    rw [e.prod_comp (fun j : S ↦ erlang 1 θ (A j.val))]
    apply Finset.prod_congr rfl; intro j _; have := (hgood j.val).mp j.property; have := hl j.val
    rw [show l j.val = 1 by omega]
  · obtain ⟨i, hi⟩ := not_forall.mp hpass
    obtain ⟨hi, h0⟩ := not_imp.mp hi
    have hl0 : l i = 0 := Nat.eq_zero_of_not_pos (mt (hgood i).mpr hi)
    have hpre : pad S e ⁻¹' univ.pi A = ∅ := eq_empty_iff_forall_notMem.mpr fun y hy ↦
      h0 (by simpa [pad, hi] using hy i (mem_univ _))
    rw [hpre, measure_empty, Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hl0, erlang,
        Measure.dirac_apply' _ (hA i), h0])]

private noncomputable def numPos {ι : Type*} [Fintype ι] (y : ι → ℝ≥0) : ℕ :=
  (Finset.univ.filter (fun i ↦ 0 < y i)).card

private lemma meas_numPos {ι : Type*} [Fintype ι] : Measurable (numPos (ι := ι)) := by
  classical
  change Measurable (fun y : ι → ℝ≥0 ↦ (Finset.univ.filter (fun i ↦ 0 < y i)).card)
  simp_rw [Finset.card_filter]; apply Finset.measurable_sum; intro i _
  exact Measurable.ite (measurableSet_lt measurable_const (measurable_pi_apply i))
      measurable_const measurable_const

private lemma coeff_zero {n j : ℕ} (hj : 0 < j) : occupancyCoeff n j 0 = 0 :=
    by simp [occupancyCoeff, Nat.choose_eq_zero_of_lt hj]

private lemma coeff_bdd {n j : ℕ} (hj : 1 ≤ j) (hjn : j ≤ n) (k : ℕ) : occupancyCoeff n j k ≤ 1 :=
    by
  cases k with
  | zero => simp [coeff_zero (by omega : 0 < j)]
  | succ k =>
    have hp := erlang_prob 1 (by norm_num : (0 : ℝ) < 1)
    rw [← draw_iid_exp hj hjn (by norm_num : (0 : ℝ) < 1)]
    exact (lintegral_mono (g := fun _ ↦ 1) fun y ↦ draw_le_one n j y).trans (by simp)

-- A cell containing just one family carries one exponential mass; empty cells add no labels.
private lemma good_cell_sampling {ι : Type*} [Fintype ι] (l : ι → ℕ) (hl : ∀ i, l i ≤ 1) {θ : ℝ}
    (hθ : 0 < θ)
    {n j : ℕ} (hj : 1 ≤ j) (hjn : j ≤ n) :
    (∫⁻ y, draw n j y ∂Measure.pi (fun i ↦ erlang (l i) θ)) =
    ∫⁻ y, occupancyCoeff n j (numPos y) ∂Measure.pi (fun i ↦ erlang (l i) θ) := by
  classical
  let S := Finset.univ.filter (fun i ↦ 0 < l i)
  let e : Fin S.card ≃ S := S.equivFin.symm
  have hm : Measurable (pad S e) := Measurable.of_eval fun i ↦ by by_cases hi : i ∈ S <;> simp
      [pad, hi, measurable_pi_apply, measurable_const]
  have hμ := erlang_prob 1 hθ
  rw [erlang_good_map l hl hθ e, lintegral_map (measurable_draw ..) hm,
    lintegral_map (f := fun y : ι → ℝ≥0 ↦ occupancyCoeff n j (numPos y)) ((measurable_of_countable
        (occupancyCoeff n j)).comp meas_numPos) hm]
  simp_rw [draw_pad]
  have hea : ∀ᵐ y ∂Measure.pi (fun _ : Fin S.card ↦ erlang 1 θ), numPos (pad S e y) = S.card := by
    have ha := ae_all_iff.mpr fun i : Fin S.card ↦ (measurePreserving_eval (fun _ : Fin S.card ↦
        erlang 1 θ) i).quasiMeasurePreserving.ae (erlang_pos 1 one_pos θ)
    filter_upwards [ha] with y hy; unfold numPos; congr 1; ext i
    by_cases hi : i ∈ S <;> simp [pad, hi, pos_iff_ne_zero, hy]
  rw [lintegral_congr_ae (hea.mono fun y hy ↦ congrArg (occupancyCoeff n j) hy), lintegral_const,
      measure_univ, mul_one]
  have H (m : ℕ) : (∫⁻ y : Fin m → ℝ≥0, draw n j y ∂Measure.pi (fun _ ↦ erlang 1 θ)) =
      occupancyCoeff n j m := by
    cases m with
    | zero =>
      have h0 (w : Fin n → Fin 0) : False := (w ⟨0, by omega⟩).elim0
      simp [draw, Finset.sum_eq_zero (fun w _ ↦ (h0 w).elim), coeff_zero (by omega : 0 < j)]
    | succ k => exact draw_iid_exp hj hjn hθ
  exact H _

private lemma pi_kernel_mix {ι : Type*} [Fintype ι] (rates : ι → ℝ≥0) {θ : ℝ} (hθ : 0 < θ) :
    Measure.pi (fun i ↦ (poissonMeasure (rates i)).bind (fun l ↦ erlang l θ)) =
      (Measure.pi fun i ↦ poissonMeasure (rates i)).bind (fun l ↦ Measure.pi (fun i ↦ erlang (l i)
          θ)) := by
  classical
  have hp (l : ℕ) := erlang_prob l hθ
  have hK : Measurable (fun l : ι → ℕ ↦ Measure.pi (fun i ↦ erlang (l i) θ)) :=
      measurable_of_countable _
  have hprob i : IsProbabilityMeasure ((poissonMeasure (rates i)).bind (fun l ↦ erlang l θ)) := by
    constructor; rw [Measure.bind_apply MeasurableSet.univ (measurable_of_countable
        _).aemeasurable]; simp
  apply Measure.pi_eq; intro A hA
  rw [Measure.bind_apply (MeasurableSet.univ_pi hA) hK.aemeasurable]
  simp_rw [Measure.pi_pi, Measure.bind_apply (hA _) (measurable_of_countable _).aemeasurable]
  exact lintegral_fintype_prod_eq_prod (g := fun i l ↦ erlang l θ (A i))
    (fun _ ↦ measurable_of_countable _)

private lemma poisson_double_bound (rates : ℝ≥0) : poissonMeasure rates {l | 1 < l} ≤
    ENNReal.ofReal ((rates : ℝ) ^ 2) := by
  have hh : {l : ℕ | 1 < l} = ({0, 1} : Set ℕ)ᶜ := by ext l; simp; omega
  rw [hh, measure_compl (by measurability) (measure_ne_top _ _), measure_univ,
    show ({0, 1} : Set ℕ) = {0} ∪ {1} by ext; simp [or_comm],
    measure_union (disjoint_singleton.mpr (by decide : (0 : ℕ) ≠ 1)) (measurableSet_singleton _),
    poissonMeasure_singleton, poissonMeasure_singleton]
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one, pow_one,
      Nat.factorial_one]
  rw [tsub_le_iff_right, ← ENNReal.ofReal_add (exp_pos _).le (by positivity), ← ENNReal.ofReal_add
      (sq_nonneg _) (by positivity), ← ENNReal.ofReal_one]
  apply ENNReal.ofReal_le_ofReal
  let a : ℝ := rates
  change 1 ≤ a ^ 2 + (exp (-a) + exp (-a) * a)
  have H : 1 - a ≤ exp (-a) := (exp_neg_quadratic (a := a) rates.coe_nonneg).1
  calc 1 = a ^ 2 + ((1 - a) + (1 - a) * a) := by ring
       _ ≤ _ := add_le_add le_rfl (add_le_add H (mul_le_mul_of_nonneg_right H rates.coe_nonneg))

private lemma collision_bound {ι : Type*} [Fintype ι] (rates : ι → ℝ≥0) :
    (Measure.pi fun i ↦ poissonMeasure (rates i)) {l | ¬∀ i, l i ≤ 1} ≤ ENNReal.ofReal (∑ i,
        (rates i : ℝ) ^ 2) := by
  classical
  have hu : {l : ι → ℕ | ¬∀ i, l i ≤ 1} = ⋃ i, (fun l : ι → ℕ ↦ l i) ⁻¹' {m | 1 < m} :=
      by ext; simp
  rw [hu]; apply (measure_iUnion_le _).trans
  rw [tsum_fintype, ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  apply Finset.sum_le_sum; intro i _
  rw [(measurePreserving_eval (fun i ↦ poissonMeasure (rates i)) i).measure_preimage
      (by measurability)]
  exact poisson_double_bound _

private lemma bound_lint_one {E : Type*} [MeasurableSpace E] (μ : Measure E) [IsProbabilityMeasure
    μ]
    {f : E → ℝ≥0∞} (hf : ∀ x, f x ≤ 1) : (∫⁻ x, f x ∂μ) ≤ 1 :=
  (lintegral_mono (g := fun _ ↦ 1) hf).trans (by simp)

private lemma mixture_error {ι : Type*} [Fintype ι] (rates : ι → ℝ≥0) {θ : ℝ} (hθ : 0 < θ)
    (f g : (ι → ℝ≥0) → ℝ≥0∞) (hf : Measurable f) (hg : Measurable g) (hb : ∀ v, f v ≤ 1)
    (he : ∀ l : ι → ℕ, (∀ i, l i ≤ 1) → (∫⁻ v, f v ∂Measure.pi (fun i ↦ erlang (l i) θ)) =
      ∫⁻ v, g v ∂Measure.pi (fun i ↦ erlang (l i) θ)) :
    let M := Measure.pi fun i ↦ (poissonMeasure (rates i)).bind (fun l ↦ erlang l θ)
    (∫⁻ v, f v ∂M) ≤ (∫⁻ v, g v ∂M) + min 1 (ENNReal.ofReal (∑ i, (rates i : ℝ) ^ 2)) := by
  classical
  dsimp only
  let D := Measure.pi fun i ↦ poissonMeasure (rates i)
  let K (l : ι → ℕ) := Measure.pi fun i ↦ erlang (l i) θ
  let B := {l : ι → ℕ | ¬∀ i, l i ≤ 1}
  have hB : MeasurableSet B := Set.to_countable _ |>.measurableSet
  have hK : Measurable K := measurable_of_countable _
  have hbad : D B ≤ min 1 (ENNReal.ofReal (∑ i, (rates i : ℝ) ^ 2)) := le_min prob_le_one
      (collision_bound rates)
  have hp a := erlang_prob a hθ
  rw [pi_kernel_mix rates hθ]; change (∫⁻ v, f v ∂D.bind K) ≤ (∫⁻ v, g v ∂D.bind K) + _
  rw [Measure.lintegral_bind hK.aemeasurable hf.aemeasurable, Measure.lintegral_bind
      hK.aemeasurable hg.aemeasurable]
  calc
    _ ≤ ∫⁻ l, (∫⁻ v, g v ∂K l) + B.indicator (fun _ ↦ (1 : ℝ≥0∞)) l ∂D := by
      apply lintegral_mono; intro l
      change (∫⁻ v, f v ∂K l) ≤ (∫⁻ v, g v ∂K l) + B.indicator (fun _ ↦ 1) l
      by_cases hl : ∀ i, l i ≤ 1
      · rw [indicator_of_notMem (show l ∉ B from not_not.mpr hl), add_zero]; exact (he l hl).le
      · rw [indicator_of_mem (show l ∈ B from hl)]; exact (bound_lint_one (K l) hb).trans
          le_add_self
    _ ≤ _ := by
      rw [lintegral_add_right _ (measurable_const.indicator hB), lintegral_indicator hB,
          lintegral_const,
        Measure.restrict_apply_univ, one_mul]; exact add_le_add le_rfl hbad

private noncomputable def evalCells (n : ℕ) (μ : FiniteMeasure ℝ) (b : Fin n → Bool) := μ (cell n
    b)

private lemma meas_evalCells (n : ℕ) : Measurable (evalCells n) := Measurable.of_eval fun b ↦
  ((Measure.measurable_coe (measurable_bucket n (measurableSet_singleton b))).comp
      measurable_subtype_coe).ennreal_toNNReal

-- Discarding partitions with a multiple hit costs at most the sum of squared cell intensities.
private lemma mesh_compare {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ≥0} {F : Ω → FiniteMeasure ℝ} {α x₀ r s : ℝ} (h : IsFellerFamilyLaw P X F α x₀ r s)
        (hs : 0 < s)
    (f g : (m : ℕ) → ((Fin m → Bool) → ℝ≥0) → ℝ≥0∞) (hf : ∀ m, Measurable (f m)) (hg : ∀ m,
        Measurable (g m))
    (hb : ∀ m v, f m v ≤ 1)
    (he : ∀ m (l : (Fin m → Bool) → ℕ), (∀ i, l i ≤ 1) →
      (∫⁻ v, f m v ∂Measure.pi (fun i ↦ erlang (l i) (clusterRate (1 / 2) α s))) =
      ∫⁻ v, g m v ∂Measure.pi (fun i ↦ erlang (l i) (clusterRate (1 / 2) α s))) :
    ∃ ε : ℕ → ℝ≥0∞, Filter.Tendsto ε Filter.atTop (𝓝 0) ∧ ∀ m,
      (∫⁻ ω, f m (evalCells m (F ω)) ∂P) ≤ (∫⁻ ω, g m (evalCells m (F ω)) ∂P) + ε m := by
  classical
  let L (m : ℕ) (ω : Ω) (b : Fin m → Bool) := volume.real (Ioc 0 (X ω : ℝ) ∩ cell m b)
  let c := clusterMean (1 / 2) α s
  have hgr := growth_pos α hs
  have hc : 0 < c := by dsimp [c, clusterMean]; positivity
  have hθ : 0 < clusterRate (1 / 2) α s := by unfold clusterRate; positivity
  let rates m ω (b : Fin m → Bool) := (c * L m ω b).toNNReal
  let err m (ω : Ω) := min 1 (ENNReal.ofReal (c ^ 2 * ∑ b, (L m ω b) ^ 2))
  have hmL m b : Measurable (fun ω ↦ L m ω b) := (cell_length_measurable _).comp h.1
  have hmerr m : Measurable (err m) := measurable_const.min (ENNReal.measurable_ofReal.comp
    ((Finset.measurable_sum _ fun b _ ↦ (hmL m b).pow_const 2).const_mul _))
  refine ⟨fun m ↦ ∫⁻ ω, err m ω ∂P, ?_, ?_⟩
  · have hh := tendsto_lintegral_of_dominated_convergence (μ := P) (F := err) (f := fun _ ↦ 0)
      (fun _ ↦ 1)
      hmerr (fun m ↦ .of_forall fun ω ↦ min_le_left ..) (by simp) (.of_forall fun ω ↦ by
        have ht := (cell_real_length_sq_tendsto_zero (X ω)).const_mul (c ^ 2)
        simpa [err, L] using tendsto_const_nhds.min
            (ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht))
    simpa using hh
  · intro m
    let K (b : Fin m → Bool) (ω : Ω) := transitionKernel (1 / 2) α s (L m ω b).toNNReal
    have hp b ω : IsProbabilityMeasure (K b ω) := isProbabilityMeasure_transitionKernel
        (by norm_num) ..
    have hmK b : Measurable (K b) := (measurable_transition α s hs).comp ((by fun_prop :
        Measurable Real.toNNReal).comp (hmL m b))
    have hv := mass_vector_law h hs (cell m) (fun b ↦ measurable_bucket m (measurableSet_singleton
        b))
      (fun i j hij ↦ Disjoint.preimage _ (disjoint_singleton.mpr hij))
    have hh (H : ((Fin m → Bool) → ℝ≥0) → ℝ≥0∞) (hm : Measurable H) :
        (∫⁻ ω, H (evalCells m (F ω)) ∂P) = ∫⁻ ω, ∫⁻ v, H v ∂Measure.pi (fun b ↦ K b ω) ∂P := by
      change P.map (fun ω ↦ evalCells m (F ω)) = P.bind (fun ω ↦ Measure.pi (fun b ↦ K b ω)) at hv
      rw [← lintegral_map hm (show Measurable (fun ω ↦ evalCells m (F ω)) from (meas_evalCells
          m).comp h.2.1), hv,
        Measure.lintegral_bind (measurable_pi_kernel K hmK).aemeasurable hm.aemeasurable]
    rw [hh _ (hf m), hh _ (hg m), ← lintegral_add_right _ (hmerr m)]
    apply lintegral_mono; intro ω
    have heq b : K b ω = (poissonMeasure (rates m ω b)).bind (fun l ↦ erlang l (clusterRate
        (1 / 2) α s)) := by
      simp only [K, transitionKernel, hs, ↓reduceIte, Real.coe_toNNReal _ (show 0 ≤ L m ω b from
          measureReal_nonneg), rates, c]
    simp_rw [heq]
    have hr b : (rates m ω b : ℝ) = c * L m ω b := Real.coe_toNNReal _ (mul_nonneg hc.le
        measureReal_nonneg)
    simpa only [hr, mul_pow, ← Finset.mul_sum, err] using mixture_error (rates m ω) hθ _ _ (hf m)
        (hg m) (hb m) (he m)

private noncomputable def normalFamily (μ : FiniteMeasure ℝ) : Measure ℝ := ((μ : Measure ℝ)
    univ)⁻¹ • (μ : Measure ℝ)

private lemma normalFamily_le_one (μ : FiniteMeasure ℝ) : normalFamily μ univ ≤ 1 := by
  rw [normalFamily, smul_apply, smul_eq_mul, mul_comm]; exact ENNReal.mul_inv_le_one _

private noncomputable def sampleValue (μ : FiniteMeasure ℝ) (n j : ℕ) : ℝ≥0∞ :=
  (Measure.pi fun _ : Fin n ↦ normalFamily μ) {a : Fin n → ℝ | (range a).ncard = j}

private lemma draw_cells_measure (M : FiniteMeasure ℝ) (n j m : ℕ) :
    draw n j (evalCells m M) = (Measure.pi fun _ : Fin n ↦ normalFamily M)
      {a : Fin n → ℝ | (range (bucket m ∘ a)).ncard = j} := by
  classical
  have hν : IsFiniteMeasure (normalFamily M) := ⟨(normalFamily_le_one M).trans_lt
      ENNReal.one_lt_top⟩
  let V := evalCells m M
  let D := {w : Fin n → (Fin m → Bool) | (range w).ncard = j}
  have hb (b : Fin m → Bool) : MeasurableSet (cell m b) := measurable_bucket m
      (measurableSet_singleton b)
  have hsum : ((∑ b, V b : ℝ≥0) : ℝ≥0∞) = (M : Measure ℝ) univ := by
    have hu : (⋃ b, cell m b) = univ := by ext; simp [cell]
    have hd : Pairwise fun i j ↦ Disjoint (cell m i) (cell m j) := fun i j hij ↦ Disjoint.preimage
        _ (disjoint_singleton.mpr hij)
    rw [← hu, measure_iUnion hd hb, tsum_fintype]; simp [V, evalCells]
  have hme : Measurable (fun (a : Fin n → ℝ) (i : Fin n) ↦ bucket m (a i)) := Measurable.of_eval
      fun i ↦
    (measurable_bucket m).comp (measurable_pi_apply i)
  have hmap := Measure.pi_map_pi (μ := fun _ : Fin n ↦ normalFamily M) (fun _ ↦ (measurable_bucket
      m).aemeasurable)
  have hD : MeasurableSet D := (Set.toFinite _).measurableSet
  have hm := congrArg (fun ρ : Measure (Fin n → Fin m → Bool) ↦ ρ D) hmap
  rw [Measure.map_apply hme hD] at hm
  change _ = (Measure.pi fun _ : Fin n ↦ normalFamily M) ((fun (a : Fin n → ℝ) (i : Fin n) ↦
      bucket m (a i)) ⁻¹' D)
  rw [hm]
  rw [← setLIntegral_one, ← lintegral_indicator hD, lintegral_fintype]
  change (∑ w, if (range w).ncard = j then ∏ i, (V (w i) : ℝ≥0∞) / ((∑ b, V b : ℝ≥0) : ℝ≥0∞) else
      0) = _
  apply Finset.sum_congr rfl; intro w _
  rw [Measure.pi_singleton]; by_cases hw : w ∈ D
  · rw [indicator_of_mem hw, one_mul, ite_eq_left (show (range w).ncard = j from hw),
      hsum]; apply Finset.prod_congr rfl; intro i _
    rw [Measure.map_apply (measurable_bucket m) (measurableSet_singleton _), normalFamily,
        smul_apply, smul_eq_mul]
    simp [V, evalCells, cell, div_eq_mul_inv, mul_comm]
  · rw [indicator_of_notMem hw, zero_mul, ite_eq_right (show (range w).ncard ≠ j from hw)]

private lemma sampleValue_limit (M : FiniteMeasure ℝ) (n j : ℕ) :
    Filter.Tendsto (fun m ↦ draw n j (evalCells m M)) Filter.atTop (𝓝 (sampleValue M n j)) := by
  have hν : IsFiniteMeasure (normalFamily M) := ⟨(normalFamily_le_one M).trans_lt
      ENNReal.one_lt_top⟩
  simpa only [draw_cells_measure, sampleValue] using sample_mesh_limit (n := n) (j := j)
      (Measure.pi fun _ : Fin n ↦ normalFamily M)

private theorem unconditional_sample {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P]
    {X : Ω → ℝ≥0} {F : Ω → FiniteMeasure ℝ} {α x₀ r s : ℝ} (h : IsFellerFamilyLaw P X F α x₀ r s)
        (hs : 0 < s)
    {n j : ℕ} (hj : 1 ≤ j) (hjn : j ≤ n) :
    (∫⁻ ω, sampleValue (F ω) n j ∂P) = ∫⁻ ω, occupancyCoeff n j (wholeAncestorCount (F ω)) ∂P := by
  let f (m : ℕ) := draw (ι := Fin m → Bool) n j
  let g (m : ℕ) (v : (Fin m → Bool) → ℝ≥0) := occupancyCoeff n j (numPos v)
  have hf m : Measurable (f m) := measurable_draw ..
  have hg m : Measurable (g m) := (measurable_of_countable (occupancyCoeff n j)).comp (meas_numPos
      (ι := Fin m → Bool))
  have hpθ : 0 < clusterRate (1 / 2) α s := by
    have := growth_pos α hs
    unfold clusterRate
    positivity
  have he m l (hl : ∀ i, l i ≤ 1) := good_cell_sampling (ι := Fin m → Bool) l hl hpθ hj hjn
  obtain ⟨ε, hε, hle⟩ := mesh_compare h hs f g hf hg (fun _ v ↦ draw_le_one n j v) he
  obtain ⟨δ, hδ, hge⟩ := mesh_compare h hs g f hg hf (fun _ _ ↦ coeff_bdd hj hjn _) (fun m l hl ↦
      (he m l hl).symm)
  have hV m := (meas_evalCells m).comp h.2.1
  have hlimf := tendsto_lintegral_of_dominated_convergence (μ := P) (fun _ ↦ 1)
    (fun m ↦ (hf m).comp (hV m)) (fun m ↦ .of_forall fun _ ↦ draw_le_one n j _)
    (by simp) (.of_forall fun ω ↦ sampleValue_limit (F ω) n j)
  have hlimg := tendsto_lintegral_of_dominated_convergence (μ := P) (fun _ ↦ 1)
    (fun m ↦ (hg m).comp (hV m)) (fun m ↦ .of_forall fun _ ↦ coeff_bdd hj hjn _)
    (by simp) (f := fun ω ↦ occupancyCoeff n j (wholeAncestorCount (F ω))) (by
      filter_upwards [ae_pure_atomic h hs] with ω hω
      apply tendsto_const_nhds.congr'; filter_upwards [occupied_eventually_count _ hω.1 hω.2] with
          m hm
      rw [← cellCount_occupied] at hm
      exact congrArg (occupancyCoeff n j) ((Nat.cast_inj (R := ℝ≥0∞)).mp hm).symm)
  exact le_antisymm (by simpa using le_of_tendsto_of_tendsto' hlimf (hlimg.add hε) hle)
    (by simpa using le_of_tendsto_of_tendsto' hlimg (hlimf.add hδ) hge)

private lemma sampleValue_of_zero_mass (M : FiniteMeasure ℝ) (hM : ¬0 < M.mass) {n j : ℕ} (hn : 0
    < n) :
    sampleValue M n j = 0 := by
  have h0 : M.mass = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hM)
  have hz : (M : Measure ℝ) univ = 0 := by
    change ((M : Measure ℝ) univ).toNNReal = 0 at h0
    simpa only [ENNReal.toNNReal_eq_zero_iff, measure_ne_top, or_false] using h0
  have hnu : IsFiniteMeasure (normalFamily M) := ⟨(normalFamily_le_one M).trans_lt
      ENNReal.one_lt_top⟩
  have hp : normalFamily M univ = 0 := by simp [normalFamily, smul_apply, smul_eq_mul, hz]
  apply nonpos_iff_eq_zero.mp
  apply (measure_mono (subset_univ _)).trans
  rw [Measure.pi_univ, Finset.prod_eq_zero (Finset.mem_univ (⟨0, hn⟩ : Fin n)) hp]

private theorem sample_law {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ≥0} {F : Ω → FiniteMeasure ℝ} {α x₀ r s : ℝ} (h : IsFellerFamilyLaw P X F α x₀ r s)
        (hs : 0 < s)
    (n : ℕ) (hn : 0 < n) (j : ℕ) (hj : 1 ≤ j) (hjn : j ≤ n) :
    sampleAncestorProb P F n j = (n.factorial : ℝ≥0∞) * ((n - 1).choose (j - 1) : ℝ≥0∞) *
      ∑' k : ℕ, if j ≤ k then (k.choose j : ℝ≥0∞) / (k.ascFactorial n : ℝ≥0∞) *
        (cond P {ω | 0 < wholeAncestorCount (F ω)}) {ω | wholeAncestorCount (F ω) = k} else 0 := by
  let N (ω : Ω) := wholeAncestorCount (F ω)
  let A := {ω | 0 < (F ω).mass}
  let Q := cond P {ω | 0 < N ω}
  let f ω := sampleValue (F ω) n j
  let g ω := occupancyCoeff n j (N ω)
  have hmass : Measurable (fun ω ↦ (F ω).mass) :=
    ((Measure.measurable_coe MeasurableSet.univ).comp (measurable_subtype_coe.comp
        h.2.1)).ennreal_toNNReal
  have hA : MeasurableSet A := measurableSet_lt measurable_const hmass
  have h1 : (∫⁻ ω in A, f ω ∂P) = ∫⁻ ω, f ω ∂P := by
    rw [← lintegral_indicator hA]; apply lintegral_congr; intro ω; by_cases ha : ω ∈ A
    · exact indicator_of_mem ha _
    · rw [indicator_of_notMem ha]; exact (sampleValue_of_zero_mass (F ω) ha hn).symm
  have h2 : (∫⁻ ω in A, g ω ∂P) = ∫⁻ ω, g ω ∂P := by
    rw [← lintegral_indicator hA]; apply lintegral_congr_ae
    filter_upwards [ae_pure_atomic h hs] with ω hω; by_cases ha : ω ∈ A
    · exact indicator_of_mem ha _
    · rw [indicator_of_notMem ha]; have hN : N ω = 0 := Nat.eq_zero_of_not_pos (mt
        (survival_iff_count hω.1 hω.2).mpr ha)
      simp only [g, hN, coeff_zero (by omega : 0 < j)]
  have H := unconditional_sample h hs hj hjn
  have heq : sampleAncestorProb P F n j = ∫⁻ ω, g ω ∂Q := by
    change (∫⁻ ω, f ω ∂ProbabilityTheory.cond P A) = _
    rw [show Q = ProbabilityTheory.cond P A from (survival_cond_eq h hs).symm]
    simp only [ProbabilityTheory.cond, lintegral_smul_measure, h1, h2, smul_eq_mul]
    exact congrArg (fun v ↦ (P A)⁻¹ * v) H
  rw [heq]
  have hNQ : AEMeasurable N Q := (aeMeasurable_count h hs).mono_ac cond_absolutelyContinuous
  have hmC := measurable_of_countable (occupancyCoeff n j)
  change (∫⁻ ω, occupancyCoeff n j (N ω) ∂Q) = _
  rw [← lintegral_map' hmC.aemeasurable hNQ, lintegral_countable', ← ENNReal.tsum_mul_left]
  apply tsum_congr; intro k
  rw [Measure.map_apply_of_aemeasurable hNQ (measurableSet_singleton k)]
  have hpre : N ⁻¹' {k} = {ω | wholeAncestorCount (F ω) = k} := by ext; simp [N]
  rw [hpre]; by_cases hk : j ≤ k
  · rw [ite_eq_left hk, occupancyCoeff]; dsimp only [Q, N]; simp only [div_eq_mul_inv]; ring
  · simp [hk, occupancyCoeff, Nat.choose_eq_zero_of_lt (lt_of_not_ge hk)]

public section

/-- **Pólya–Aeppli law of Feller ancestors.** For every real drift `α`, initial mass `x₀ > 0`,
and `0 < s ≤ t`, the whole-population ancestor count at time `t - s` is almost surely finite
and has the geometric compound Poisson law with parameters `ν = x₀ μ(t; α)` and
`p = (exp(α s) - exp(α t)) / (1 - exp(α t))`. At `α = 0` the parameters are `2 x₀ / t`
and `1 - s / t`. At `s = t` the founders count is Poisson with rate `x₀ μ(t; α)`.
Conditional on survival to time `t` (positive total descendant mass), for a positive
sample size `n` and `1 ≤ j ≤ n`, the sample ancestor probability is
`n! * choose(n - 1, j - 1)` times the sum over all `k ≥ j` of
`choose(k, j) / k.ascFactorial n * P(A∞ = k | A∞ > 0)`.

The sampling argument uses Dirichlet–multinomial conjugacy as formalized by
`ProbabilityTheory.withDensity_prod_pow_dirichletMeasure`.

Source: Conrad J. Burden and Robert C. Griffiths, "Coalescence and sampling distributions for
Feller diffusions", Theoretical Population Biology 155 (2024), 67–76,
https://doi.org/10.1016/j.tpb.2023.12.001. Numbering follows arXiv:2210.12894v2,
https://arxiv.org/abs/2210.12894v2, Definition 1, Theorem 1, Lemma 1 and Theorem 2. -/
theorem feller_ancestor_laws {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → ℝ≥0) (F : Ω → FiniteMeasure ℝ)
    (α x₀ s t : ℝ) (hx₀ : 0 < x₀) (hs : 0 < s) (hst : s ≤ t)
    (hfeller : IsFellerFamilyLaw P X F α x₀ (t - s) s) :
    (∀ᵐ ω ∂P, (ancestorLabels (F ω)).Finite) ∧
    (∃ p : unitInterval, (p : ℝ) = fellerP α s t ∧
      HasLaw (fun ω => wholeAncestorCount (F ω))
        (polyaAeppliMeasure (Real.toNNReal (x₀ * fellerMu α t)) p) P) ∧
    (s = t → HasLaw (fun ω => wholeAncestorCount (F ω))
      (poissonMeasure (Real.toNNReal (x₀ * fellerMu α t))) P) ∧
    (∀ n : ℕ, 0 < n → ∀ j : ℕ, 1 ≤ j → j ≤ n →
      sampleAncestorProb P F n j =
        (n.factorial : ℝ≥0∞) * ((n - 1).choose (j - 1) : ℝ≥0∞) *
          ∑' k : ℕ, if j ≤ k then
            (k.choose j : ℝ≥0∞) / (k.ascFactorial n : ℝ≥0∞) *
              (cond P {ω | 0 < wholeAncestorCount (F ω)})
                {ω | wholeAncestorCount (F ω) = k}
          else 0) := by
  obtain ⟨hfinite, hcount, hfounders⟩ := first_three P X F α x₀ s t hx₀ hs hst hfeller
  exact ⟨hfinite, hcount, hfounders, fun n hn j hj hjn ↦ sample_law hfeller hs n hn j hj hjn⟩

end

end WantedExt.Biology.PolyaAeppliFellerWanted
