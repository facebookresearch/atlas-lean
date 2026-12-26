/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.HellingerDistance
public import Mathlib.Probability.ProductMeasure
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Independence.InfinitePi
import MathlibExt.Probability.Distributions.GaussianL2Limit
import Mathlib.Tactic

/-!
# Kakutani's dichotomy for countable products

The square roots of the finite likelihoods have unit norm. Their inner products are the
products of the intervening affinities. When these products tend to one, completeness gives
a density on the full product; when the initial products tend to zero, the likelihoods
separate the measures. No reverse absolute continuity is needed on the factors.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Real Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace ProbabilityTheory.Kakutani

variable {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)] (μ ν : (i : ℕ) → Measure (X i))
  [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)]

private abbrev P := Measure.infinitePi μ
private abbrev z (i : ℕ) (x : X i) := √(((ν i).rnDeriv (μ i) x).toReal)
private abbrev aff (i : ℕ) := ∫ x, z μ ν i x ∂μ i
private abbrev p (n : ℕ) := ∏ i ∈ Finset.range n, aff μ ν i
private abbrev u (n : ℕ) (x : Π i, X i) := ∏ i ∈ Finset.range n, z μ ν i (x i)

omit [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)] in
private lemma zm (i : ℕ) : Measurable (z μ ν i) :=
  Real.continuous_sqrt.measurable.comp (Measure.measurable_rnDeriv _ _).ennreal_toReal

omit [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)] in
private lemma umeas (n) : Measurable (u μ ν n) := Finset.measurable_prod _ fun i _ ↦
  (zm μ ν i).comp (measurable_pi_apply i)

private lemma product (s : Finset ℕ) (f : (i : ℕ) → X i → ℝ) (hm : ∀ i, Measurable (f i)) :
    (∫ x, ∏ i ∈ s, f i (x i) ∂P μ) = ∏ i ∈ s, ∫ y, f i y ∂μ i := by
  let g (x : (i : s) → X i) := ∏ i : s, f i.val (x i)
  have hg : Measurable g := Finset.measurable_prod _ fun i _ ↦ (hm _).comp (measurable_pi_apply i)
  have h := integral_restrict_infinitePi μ hg.aestronglyMeasurable
  dsimp only [g] at h
  rw [integral_fintype_prod_eq_prod (fun i : s ↦ f i.val)] at h
  simp only [Finset.restrict_def] at h
  have he (x : Π i, X i) := Finset.prod_coe_sort s (fun i ↦ f i (x i))
  rw [← Finset.prod_coe_sort s (fun i ↦ ∫ y, f i y ∂μ i)]; simp_rw [← he]; exact h

variable (hac : ∀ i, ν i ≪ μ i)
include hac

private lemma ez2 (i) : (∫ x, (z μ ν i x) ^ 2 ∂μ i) = 1 := by
  simp only [z, Real.sq_sqrt ENNReal.toReal_nonneg,
    Measure.integral_toReal_rnDeriv (hac i), probReal_univ]

private lemma zLp (i) : MemLp (z μ ν i) 2 (μ i) :=
  (memLp_two_iff_integrable_sq (zm μ ν i).aestronglyMeasurable).2
    (integrable_of_integral_eq_one (ez2 μ ν hac i))

private lemma aff_le (i) : aff μ ν i ≤ 1 := by
  have h := variance_nonneg (z μ ν i) (μ i)
  rw [variance_eq_sub (zLp μ ν hac i)] at h
  change 0 ≤ (∫ x, (z μ ν i x) ^ 2 ∂μ i) - (aff μ ν i) ^ 2 at h
  rw [ez2 μ ν hac i] at h; nlinarith

omit hac [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)] in
private lemma pnon (n) : 0 ≤ p μ ν n :=
  Finset.prod_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ Real.sqrt_nonneg _
private lemma panti : Antitone (p μ ν) := antitone_nat_of_succ_le fun n ↦ by
  rw [p, Finset.prod_range_succ]; exact mul_le_of_le_one_right (pnon μ ν n) (aff_le μ ν hac n)

private lemma sq_mean (n) : (∫ x, (u μ ν n x) ^ 2 ∂P μ) = 1 := by
  have h := product μ (Finset.range n) (fun i x ↦ (z μ ν i x) ^ 2) (fun i ↦ (zm μ ν i).pow_const 2)
  simpa only [u, Finset.prod_pow, ez2 μ ν hac, Finset.prod_const_one] using h

private lemma uLp (n) : MemLp (u μ ν n) 2 (P μ) :=
  (memLp_two_iff_integrable_sq (umeas μ ν n).aestronglyMeasurable).2
    (integrable_of_integral_eq_one (sq_mean μ ν hac n))

private abbrev U (n) := (uLp μ ν hac n).toLp _

private lemma mixed {n m : ℕ} (hnm : n ≤ m) :
    ⟪U μ ν hac n, U μ ν hac m⟫ = ∏ i ∈ Finset.Ico n m, aff μ ν i := by
  classical
  let f (i : ℕ) (x : X i) := if i < n then (z μ ν i x) ^ 2 else z μ ν i x
  have hf i : Measurable (f i) := by dsimp only [f]; split <;> fun_prop (disch := exact zm μ ν _)
  have he (x : Π i, X i) : u μ ν n x * u μ ν m x = ∏ i ∈ Finset.range m, f i (x i) := by
    have split (g : ℕ → ℝ) := Finset.prod_range_mul_prod_Ico g hnm
    unfold u; rw [← split (fun i ↦ f i (x i)), ← split (fun i ↦ z μ ν i (x i))]
    have h1 : (∏ i ∈ Finset.range n, f i (x i)) = (∏ i ∈ Finset.range n, z μ ν i (x i)) ^ 2 := by
      rw [← Finset.prod_pow]; apply Finset.prod_congr rfl
      intro i hi; simp [f, Finset.mem_range.1 hi]
    have h2 : (∏ i ∈ Finset.Ico n m, f i (x i)) = _ :=
      Finset.prod_congr rfl (g := fun i ↦ z μ ν i (x i)) fun i hi ↦ by
        simp [f, not_lt.mpr (Finset.mem_Ico.1 hi).1]
    rw [h1, h2]; ring
  rw [L2.inner_def]; calc
    _ = ∫ x, ∏ i ∈ Finset.range m, f i (x i) ∂P μ := integral_congr_ae <| by
      filter_upwards [(uLp μ ν hac n).coeFn_toLp, (uLp μ ν hac m).coeFn_toLp] with x hn hm
      simpa only [RCLike.inner_apply, conj_trivial, hn, hm, mul_comm (u μ ν m x)] using he x
    _ = _ := by
      rw [product μ _ f hf, ← Finset.prod_range_mul_prod_Ico _ hnm]
      have h1 : (∏ i ∈ Finset.range n, ∫ y, f i y ∂μ i) = 1 := Finset.prod_eq_one fun i hi ↦ by
        simp only [f, Finset.mem_range.mp hi, ite_true, ez2 μ ν hac]
      rw [h1, one_mul]; apply Finset.prod_congr rfl
      intro i hi; simp [f, not_lt.mpr (Finset.mem_Ico.1 hi).1]

private abbrev lim := ⨅ n, p μ ν n
omit hac [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)] in
private lemma lower (n) : lim μ ν ≤ p μ ν n :=
  ciInf_le ⟨0, by rintro _ ⟨k, rfl⟩; exact pnon μ ν _⟩ n
private lemma plim : Tendsto (p μ ν) atTop (𝓝 (lim μ ν)) := tendsto_atTop_ciInf (panti μ ν hac)
  ⟨0, by rintro _ ⟨k, rfl⟩; exact pnon μ ν _⟩

private lemma converge (hp : 0 < lim μ ν) :
    ∃ G : Lp ℝ 2 (P μ), Tendsto (U μ ν hac) atTop (𝓝 G) := by
  have hnorm (n) : ‖U μ ν hac n‖^2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, mixed μ ν hac le_rfl]; simp
  -- A positive lower bound makes the tail affinities uniformly close to one.
  let a := lim μ ν
  have hpos n := lt_of_lt_of_le hp (lower μ ν n)
  apply cauchySeq_tendsto_of_complete
  apply cauchySeq_of_le_tendsto_0' (fun n ↦ √(2 - 2 * (a / p μ ν n)))
  · intro n m hnm
    have hr := Finset.prod_range_mul_prod_Ico (aff μ ν) hnm
    have hq : a / p μ ν n ≤ ∏ i ∈ Finset.Ico n m, aff μ ν i := by
      apply (div_le_iff₀ (hpos _)).2; rw [mul_comm, hr]; exact lower μ ν m
    rw [← Real.sqrt_sq (dist_nonneg : 0 ≤ dist (U μ ν hac n) (U μ ν hac m))]
    apply Real.sqrt_le_sqrt
    rw [dist_eq_norm, norm_sub_sq_real, hnorm, hnorm, mixed μ ν hac hnm]; linarith
  · have h := Real.continuous_sqrt.continuousAt.tendsto.comp
      ((tendsto_const_nhds (x := (2 : ℝ))).sub
        (((tendsto_const_nhds (x := a)).div (plim μ ν hac) hp.ne').const_mul 2))
    simpa [a, hp.ne', Function.comp_def] using h

private lemma rectangle (s : Finset ℕ) (t : (i : ℕ) → Set (X i))
    (ht : ∀ i ∈ s, MeasurableSet (t i)) {n : ℕ} (hs : s ⊆ Finset.range n) :
    (∫ x in (s : Set ℕ).pi t, (u μ ν n x) ^ 2 ∂P μ) = ∏ i ∈ s, (ν i).real (t i) := by
  classical
  let S := (s : Set ℕ).pi t
  have hS : MeasurableSet S := MeasurableSet.pi s.countable_toSet (fun i hi ↦ ht i hi)
  let f (i : ℕ) :=
    if i ∈ s then (t i).indicator (fun x ↦ (z μ ν i x) ^ 2) else fun x ↦ (z μ ν i x) ^ 2
  have hf i : Measurable (f i) := by
    by_cases hi : i ∈ s <;> simp only [f, hi, ite_true, ite_false] <;>
      fun_prop (disch := first | exact ht i hi | exact zm μ ν _)
  have he (x) : S.indicator (fun x ↦ (u μ ν n x) ^ 2) x = ∏ i ∈ Finset.range n, f i (x i) := by
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx]; unfold u; rw [← Finset.prod_pow]; apply Finset.prod_congr rfl
      intro i _; by_cases hi : i ∈ s
      · simp only [f, hi, ite_true, Set.indicator_of_mem (hx i hi)]
      · simp [f, hi]
    · rw [Set.indicator_of_notMem hx]; symm; change ¬ ∀ i ∈ s, x i ∈ t i at hx
      push Not at hx; obtain ⟨i, hi, hout⟩ := hx
      apply Finset.prod_eq_zero (hs hi); simp [f, hi, hout]
  rw [← integral_indicator hS]; simp_rw [he]; rw [product μ _ f hf]
  have hmean i : (∫ y, f i y ∂μ i) = if i ∈ s then (ν i).real (t i) else 1 := by
    by_cases hi : i ∈ s
    · simp only [f, hi, ite_true, integral_indicator (ht i hi), z, Real.sq_sqrt ENNReal.toReal_nonneg,
        Measure.setIntegral_toReal_rnDeriv (hac i)]
    · simp only [f, hi, ite_false, ez2 μ ν hac i]
  simp_rw [hmean]; rw [Finset.prod_ite]
  simp [Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hs]

private lemma density (hp : 0 < lim μ ν) :
    ∃ G : Lp ℝ 2 (P μ), Tendsto (U μ ν hac) atTop (𝓝 G) ∧
      P ν = (P μ).withDensity (fun x ↦ ENNReal.ofReal (G x ^ 2)) := by
  obtain ⟨G, hG⟩ := converge μ ν hac hp
  refine ⟨G, hG, Eq.symm (Measure.eq_infinitePi ν fun s t ht ↦ ?_)⟩
  let S := (s : Set ℕ).pi t
  have hS : MeasurableSet S := MeasurableSet.pi s.countable_toSet (fun i hi ↦ ht i hi)
  have normlim : Tendsto (fun n ↦ eLpNorm (u μ ν n - ⇑G) 2 ((P μ).restrict S)) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds _ (fun _ ↦ zero_le)
      (fun n ↦ eLpNorm_mono_measure _ Measure.restrict_le_self)
    apply ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1 hG).congr; intro n
    exact eLpNorm_congr_ae ((uLp μ ν hac n).coeFn_toLp.sub .rfl)
  -- The finite densities already give the correct mass on a rectangle once it is observed.
  have hlim := tendsto_integral_mul_of_tendsto_eLpNorm
    (fun n ↦ (uLp μ ν hac n).restrict (s := S)) (fun n ↦ (uLp μ ν hac n).restrict (s := S))
    ((Lp.memLp G).restrict (s := S)) ((Lp.memLp G).restrict (s := S)) normlim normlim
  have he : (∫ x in S, G x ^ 2 ∂P μ) = ∏ i ∈ s, (ν i).real (t i) := by
    apply tendsto_nhds_unique (by simpa only [sq] using hlim)
    apply tendsto_const_nhds.congr'; filter_upwards [eventually_gt_atTop (s.sup id)] with n hn
    have hs : s ⊆ Finset.range n := fun i hi ↦
      Finset.mem_range.2 (lt_of_le_of_lt (Finset.le_sup (f := id) hi) hn)
    simpa only [← sq] using (rectangle μ ν hac s t ht hs).symm
  rw [withDensity_apply _ hS, ← ofReal_integral_eq_lintegral_ofReal
    (Lp.memLp G).integrable_sq.restrict (ae_of_all _ fun x ↦ sq_nonneg _),
    he, ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ measureReal_nonneg)]
  exact Finset.prod_congr rfl fun i _ ↦ ENNReal.ofReal_toReal (measure_ne_top _ _)

private lemma aff_pos (i) : 0 < aff μ ν i := by
  refine lt_of_le_of_ne (integral_nonneg fun _ ↦ Real.sqrt_nonneg _) ?_
  intro h
  have he := (integral_eq_zero_iff_of_nonneg (fun _ ↦ Real.sqrt_nonneg _)
    ((zLp μ ν hac i).integrable one_le_two)).1 h.symm
  have hh : (∫ x, (z μ ν i x) ^ 2 ∂μ i) = 0 := by
    trans ∫ _ : X i, (0 : ℝ) ∂μ i
    · apply integral_congr_ae; filter_upwards [he] with x hx
      change z μ ν i x = 0 at hx; rw [hx]; norm_num
    · simp
  rw [ez2 μ ν hac] at hh; exact one_ne_zero hh

private lemma inv_mean (i) : (∫ x, (z μ ν i x)⁻¹ ∂ν i) = aff μ ν i := by
  rw [← integral_toReal_rnDeriv_mul (hac i)]; apply integral_congr_ae
  exact ae_of_all _ fun x ↦ by
    change ((ν i).rnDeriv (μ i) x).toReal * (z μ ν i x)⁻¹ = z μ ν i x
    rw [← Real.sq_sqrt (ENNReal.toReal_nonneg (a := (ν i).rnDeriv (μ i) x))]
    dsimp only [z]; field_simp

private lemma singular (hzero : lim μ ν = 0) : P ν ⟂ₘ P μ := by
  apply Measure.mutuallySingular_iff_disjoint.2
  intro ρ hν hμ
  have : IsFiniteMeasure ρ := isFiniteMeasure_of_le (P μ) hμ
  suffices he : ρ.real univ = 0 from
    (Measure.measure_univ_eq_zero.1 ((measureReal_eq_zero_iff (measure_ne_top ρ univ)).1 he)).le
  have hp := plim μ ν hac; rw [hzero] at hp
  apply le_antisymm _ measureReal_nonneg
  apply le_of_tendsto_of_tendsto tendsto_const_nhds (by simpa using hp.add hp)
  refine .of_forall fun n ↦ ?_
  have hnon (x) : 0 ≤ u μ ν n x := Finset.prod_nonneg fun _ _ ↦ Real.sqrt_nonneg _
  have hmean := product μ (Finset.range n) (z μ ν) (zm μ ν)
  have hinv : (∫ x, (u μ ν n x)⁻¹ ∂P ν) = p μ ν n := by
    simpa only [u, ← Finset.prod_inv_distrib, inv_mean μ ν hac, p] using
      product ν (Finset.range n) (fun i y ↦ (z μ ν i y)⁻¹) (fun i ↦ (zm μ ν i).inv)
  have hi : Integrable (fun x ↦ (u μ ν n x)⁻¹) (P ν) := by
    by_contra hn; rw [integral_undef hn] at hinv
    exact (Finset.prod_pos (fun i (_ : i ∈ Finset.range n) ↦ aff_pos μ ν hac i)).ne hinv
  have hu := (uLp μ ν hac n).integrable one_le_two
  have hpos (i) : ∀ᵐ x ∂ν i, 0 < z μ ν i x := by
    filter_upwards [Measure.rnDeriv_pos (hac i),
      (hac i).ae_le (Measure.rnDeriv_lt_top (ν i) (μ i))] with x ha hb
    exact Real.sqrt_pos.2 (ENNReal.toReal_pos ha.ne' hb.ne)
  have hpos' : ∀ᵐ x ∂P ν, 0 < u μ ν n x := by
    have all := ae_all_iff.2 fun i ↦
      (measurePreserving_eval_infinitePi ν i).quasiMeasurePreserving.ae (hpos i)
    filter_upwards [all] with x hx; exact Finset.prod_pos fun i _ ↦ hx i
  -- A common submeasure is bounded by both products. Its mass is at most twice the affinity.
  have hsum := integral_mono_ae (integrable_const (1 : ℝ) (μ := ρ))
    ((hu.mono_measure hμ).add (hi.mono_measure hν))
    (show ∀ᵐ x ∂ρ, (1 : ℝ) ≤ u μ ν n x + (u μ ν n x)⁻¹ from by
      filter_upwards [(Measure.absolutelyContinuous_of_le hν).ae_le hpos'] with x hx
      by_cases h : 1 ≤ u μ ν n x
      · linarith [inv_pos.2 hx]
      · have : 1 ≤ (u μ ν n x)⁻¹ := (one_le_inv₀ hx).2 (le_of_not_ge h); linarith)
  simp only [Pi.add_apply] at hsum
  rw [integral_add (hu.mono_measure hμ) (hi.mono_measure hν), integral_const,
    smul_eq_mul, mul_one] at hsum
  apply hsum.trans
  apply add_le_add
  · exact (integral_mono_measure hμ (ae_of_all _ hnon) hu).trans_eq hmean
  · exact (integral_mono_measure hν (ae_of_all _ fun x ↦ inv_nonneg.2 (hnon x)) hi).trans_eq hinv

private lemma sum_criterion : 0 < lim μ ν ↔ Summable (fun i ↦ 1 - aff μ ν i) := by
  let d (i : ℕ) := 1 - aff μ ν i
  have hd i : 0 ≤ d i := sub_nonneg.2 (aff_le μ ν hac i)
  have pa (n : ℕ) : p μ ν (n + 1) = p μ ν n * aff μ ν n := Finset.prod_range_succ ..
  constructor
  · intro hp; apply summable_of_sum_range_le hd (c := 1 / lim μ ν)
    intro n; apply (le_div_iff₀ hp).2; rw [Finset.sum_mul]
    have h (i : ℕ) : d i * lim μ ν ≤ p μ ν i - p μ ν (i + 1) := by
      rw [pa]; have hh := mul_le_mul_of_nonneg_left (lower μ ν i) (hd i); dsimp [d] at *; linarith
    apply (Finset.sum_le_sum fun i _ ↦ h i).trans
    rw [Finset.sum_range_sub' (p μ ν)]
    simpa only [p, Finset.range_zero, Finset.prod_empty, sub_le_self_iff] using pnon μ ν n
  · intro hs
    have hlog : Summable (fun i ↦ Real.log (aff μ ν i)) :=
      (Real.summable_log_one_add_of_summable hs.neg).congr fun i ↦ by simp
    have hprod := (Real.hasProd_of_hasSum_log (aff_pos μ ν hac) hlog.hasSum).tendsto_prod_nat
    rw [tendsto_nhds_unique (plim μ ν hac) hprod]; exact Real.exp_pos _

open MathlibExt.Probability.HellingerDistance in
private lemma hell (i) : hellingerDist (μ i) (ν i) ^ 2 = 1 - aff μ ν i := by
  have h := hellingerDist_withDensity (ρ := μ i) (f := 1) measurable_one
    (Measure.measurable_rnDeriv (ν i) (μ i)) (ae_of_all _ fun _ ↦ ENNReal.one_ne_top)
    ((Measure.rnDeriv_lt_top (ν i) (μ i)).mono fun _ hx ↦ hx.ne)
  rw [withDensity_one, Measure.withDensity_rnDeriv_eq _ _ (hac i)] at h
  rw [h, Real.sq_sqrt (mul_nonneg (by norm_num) (integral_nonneg fun x ↦ sq_nonneg _))]
  simp only [Pi.one_apply, ENNReal.toReal_one, Real.sqrt_one]
  have he (x : X i) : (1 - z μ ν i x) ^ 2 = 1 - 2 * z μ ν i x + (z μ ν i x) ^ 2 := by ring
  change (1 / 2 : ℝ) * (∫ x, (1 - z μ ν i x) ^ 2 ∂μ i) = _
  simp_rw [he]
  have hi := (zLp μ ν hac i).integrable one_le_two
  have hi1 : Integrable (fun x ↦ 1 - 2 * z μ ν i x) (μ i) :=
    (integrable_const 1).sub (hi.const_mul 2)
  rw [integral_add hi1 (zLp μ ν hac i).integrable_sq,
    integral_sub (integrable_const 1) (hi.const_mul 2), integral_const_mul, integral_const,
    probReal_univ, one_smul, ez2 μ ν hac]; unfold aff; ring

/-- **Kakutani's dichotomy for product measures.** Let $Q_i\ll P_i$ for every coordinate of
a countable product of probability spaces. The partial products of the affinities
$\int\sqrt{dQ_i/dP_i}\,dP_i$ converge to $a\in[0,1]$. The product of the $Q_i$ is absolutely
continuous with respect to the product of the $P_i$ exactly when $a>0$, and the two products
are mutually singular exactly when $a=0$.

Source: S. Kakutani, *On equivalence of infinite product measures* (1948), in the one-sided
form stated by G. Ritter, *On Kakutani's dichotomy theorem for infinite products of not
necessarily independent functions*, [§1.1, p. 35](https://www.fim.uni-passau.de/fileadmin/dokumente/fakultaeten/fim/lehrstuhl/ritter/publications/ritter79a.pdf#page=1). -/
public theorem _root_.ProbabilityTheory.kakutani_product_dichotomy :
    let A (n : ℕ) := ∏ i ∈ Finset.range n, ∫ x, √(((ν i).rnDeriv (μ i) x).toReal) ∂μ i
    ∃ a ∈ Icc (0 : ℝ) 1, Tendsto A atTop (𝓝 a) ∧
      (Measure.infinitePi ν ≪ Measure.infinitePi μ ↔ 0 < a) ∧
      (Measure.infinitePi ν ⟂ₘ Measure.infinitePi μ ↔ a = 0) := by
  have hn : 0 ≤ lim μ ν := le_ciInf (pnon μ ν)
  have hle := lower μ ν 0
  have pos (ha : 0 < lim μ ν) : P ν ≪ P μ := by
    obtain ⟨G, _, he⟩ := density μ ν hac ha; rw [he]; exact withDensity_absolutelyContinuous ..
  have inc (h : P ν ≪ P μ) (hs : P ν ⟂ₘ P μ) : False :=
    (NeZero.ne (P ν)) (Measure.eq_zero_of_absolutelyContinuous_of_mutuallySingular h hs)
  refine ⟨lim μ ν, ⟨hn, by simpa [p] using hle⟩, plim μ ν hac, ⟨?_, pos⟩, ⟨?_, singular μ ν hac⟩⟩
  · intro ha; by_contra! h; exact inc ha (singular μ ν hac (le_antisymm h hn))
  · intro hs; by_contra h; exact inc (pos (lt_of_le_of_ne hn (Ne.symm h))) hs

open MathlibExt.Probability.HellingerDistance in
private lemma core :
    (P ν ≪ P μ ↔ Summable fun i ↦ hellingerDist (μ i) (ν i) ^ 2) ∧
    (P ν ⟂ₘ P μ ↔ ¬ Summable fun i ↦ hellingerDist (μ i) (ν i) ^ 2) := by
  obtain ⟨a, ha, ht, hd, hs⟩ := kakutani_product_dichotomy μ ν hac
  have he := tendsto_nhds_unique ht (plim μ ν hac); subst a
  simp_rw [hell μ ν hac]; exact ⟨hd.trans (sum_criterion μ ν hac), hs.trans (by
    rw [← sum_criterion μ ν hac]; constructor <;> intro h' <;> linarith [ha.1])⟩

open MathlibExt.Probability.HellingerDistance in
/-- **Square-summable Hellinger distances characterize product domination.** If $Q_i\ll P_i$
for every $i$, their countable product laws satisfy $Q\ll P$ exactly when the squared
Hellinger distances of their factors have finite sum. If the sum diverges the laws are
mutually singular. If in addition $P_i\ll Q_i$ for every $i$, then $P\ll Q$ exactly when the
same sum is finite.

Sources:
- G. Ritter, [§1.1, p. 35](https://www.fim.uni-passau.de/fileadmin/dokumente/fakultaeten/fim/lehrstuhl/ritter/publications/ritter79a.pdf#page=1),
  states Kakutani's one-sided product criterion.
- S. Bell and O. Rodgers, *A modern exposition of Kakutani's criterion for equivalence of
  product measures*, [Theorem 2.3, p. 3](https://www.math.mcgill.ca/atserunyan/Research_notes/Undergrad.2023S%20-%20Kakutani%20measure%20equivalence.pdf#page=3),
  for equivalent factors; their squared distance is twice the normalized squared distance used
  here. The one-sided formulation in terms of normalized distances is proved here. -/
public theorem _root_.ProbabilityTheory.kakutani_product_hellinger :
    let S := Summable fun i ↦ hellingerDist (μ i) (ν i) ^ 2
    (Measure.infinitePi ν ≪ Measure.infinitePi μ ↔ S) ∧
      (Measure.infinitePi ν ⟂ₘ Measure.infinitePi μ ↔ ¬ S) ∧
      ((∀ i, μ i ≪ ν i) → (Measure.infinitePi μ ≪ Measure.infinitePi ν ↔ S)) := by
  intro S
  refine ⟨(core μ ν hac).1, (core μ ν hac).2, fun h ↦ ?_⟩
  simpa only [S, hellingerDist_comm (ν _) (μ _)] using (core ν μ h).1

private lemma root_limit (hp : 0 < lim μ ν) :
    Tendsto (fun n ↦ eLpNorm (u μ ν n - fun x ↦ √(((P ν).rnDeriv (P μ) x).toReal)) 2 (P μ))
      atTop (𝓝 0) := by
  obtain ⟨G, hG, hd⟩ := density μ ν hac hp
  have hnon : ∀ᵐ x ∂P μ, 0 ≤ G x := by
    obtain ⟨k, _, hk⟩ := (tendstoInMeasure_of_tendsto_Lp hG).exists_seq_tendsto_ae
    filter_upwards [hk, ae_all_iff.2 fun i ↦ (uLp μ ν hac i).coeFn_toLp] with x hx he
    apply ge_of_tendsto hx; refine .of_forall fun n ↦ ?_; change 0 ≤ U μ ν hac (k n) x
    rw [he]; exact Finset.prod_nonneg fun _ _ ↦ Real.sqrt_nonneg _
  have hm : Measurable (fun x ↦ ENNReal.ofReal (G x ^ 2)) :=
    ENNReal.measurable_ofReal.comp ((Lp.stronglyMeasurable G).measurable.pow_const 2)
  have hr := Measure.rnDeriv_withDensity (P μ) hm; rw [← hd] at hr
  have he : ⇑G =ᵐ[P μ] fun x ↦ √(((P ν).rnDeriv (P μ) x).toReal) := by
    filter_upwards [hr, hnon] with x hx hpos
    rw [hx, ENNReal.toReal_ofReal (sq_nonneg _), Real.sqrt_sq hpos]
  apply ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1 hG).congr; intro n
  exact eLpNorm_congr_ae ((uLp μ ν hac n).coeFn_toLp.sub he)

/-- **Product affinity and square-root likelihood convergence.** Suppose $Q_i\ll P_i$ on each
coordinate of a sequence of probability laws. Write $r$ for the density of the absolutely
continuous part of their product $Q$ with respect to the reference product $P$. The partial
products of affinities converge to $\int\sqrt r\,dP$. When $Q\ll P$, the square roots of the
finite likelihoods converge in $L^2(P)$ to $\sqrt r$.

Sources:
- G. Ritter, [§1.1](https://www.fim.uni-passau.de/fileadmin/dokumente/fakultaeten/fim/lehrstuhl/ritter/publications/ritter79a.pdf#page=1),
  states Kakutani's one-sided dichotomy. The [proof of Proposition 3.4(a)](https://www.fim.uni-passau.de/fileadmin/dokumente/fakultaeten/fim/lehrstuhl/ritter/publications/ritter79a.pdf#page=5)
  gives the mean-square Cauchy estimate, and Remark 7.10 specializes the setup to independent
  coordinate densities. The identification of the full-product affinity here allows one-sided
  domination of the factors.
- S. Bell and O. Rodgers, *A modern exposition of Kakutani's criterion for equivalence of
  product measures* (2023), [Lemma 2.8 and Corollary 2.11, pp. 7–10](https://www.math.mcgill.ca/atserunyan/Research_notes/Undergrad.2023S%20-%20Kakutani%20measure%20equivalence.pdf#page=7),
  give the square-root limit and full-product affinity formula for equivalent factors. -/
public theorem _root_.ProbabilityTheory.kakutani_product_likelihood :
    let M := Measure.infinitePi μ
    let Q := Measure.infinitePi ν
    let r (i : ℕ) (x : X i) := √(((ν i).rnDeriv (μ i) x).toReal)
    let R (x : Π i, X i) := √((Q.rnDeriv M x).toReal)
    Tendsto (fun n ↦ ∏ i ∈ Finset.range n, ∫ x, r i x ∂μ i) atTop (𝓝 (∫ x, R x ∂M)) ∧
      (Q ≪ M → Tendsto (fun n ↦ eLpNorm ((fun x ↦ ∏ i ∈ Finset.range n, r i (x i)) - R) 2 M)
        atTop (𝓝 0)) := by
  intro M Q r R
  obtain ⟨a, ha, ht, hd, hs⟩ := kakutani_product_dichotomy μ ν hac
  have he := tendsto_nhds_unique ht (plim μ ν hac); subst a
  have pos (h : Q ≪ M) := root_limit μ ν hac (hd.1 h)
  refine ⟨?_, pos⟩
  by_cases h : Q ≪ M
  · have hlim := pos h
    have hl : Tendsto (fun n ↦ ∫ x, u μ ν n x ∂M) atTop (𝓝 (∫ x, R x ∂M)) := by
      apply tendsto_integral_of_L1' R
        (Eventually.of_forall fun n ↦ (uLp μ ν hac n).integrable one_le_two)
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ zero_le)
        (fun _ ↦ eLpNorm_le_eLpNorm_of_exponent_le (by norm_num))
    exact hl.congr fun n ↦ product μ (Finset.range n) (z μ ν) (zm μ ν)
  · have hz : lim μ ν = 0 := le_antisymm (le_of_not_gt fun h' ↦ h (hd.2 h')) ha.1
    have hh := (hs.2 hz).rnDeriv_ae_eq_zero
    have heq : R =ᵐ[M] 0 := hh.mono fun x hx ↦ by dsimp only [R, Q, M]; rw [hx]; simp
    rw [integral_congr_ae heq]; simp only [Pi.zero_apply, integral_zero]; rwa [hz] at ht

end ProbabilityTheory.Kakutani
