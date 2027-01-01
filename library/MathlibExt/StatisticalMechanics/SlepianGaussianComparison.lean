/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import MathlibExt.StatisticalMechanics.KahaneGaussianInterpolation
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-! # Slepian's Gaussian comparison lemma -/

open Filter MeasureTheory Real Set WithLp
open scoped ContDiff Topology

namespace ProbabilityTheory

noncomputable section

private abbrev V (n : ℕ) := EuclideanSpace ℝ (Fin n)

private def cutoff (k : ℕ) (t x : ℝ) : ℝ :=
  smoothTransition (1 + (k : ℝ) * (t - x))

private lemma cutoff_smooth (k : ℕ) (t : ℝ) : ContDiff ℝ ∞ (cutoff k t) :=
  smoothTransition.contDiff.comp (by fun_prop)

private lemma cutoff_nonneg (k : ℕ) (t x : ℝ) : 0 ≤ cutoff k t x := smoothTransition.nonneg _

private lemma cutoff_le_one (k : ℕ) (t x : ℝ) : cutoff k t x ≤ 1 := smoothTransition.le_one _

private lemma cutoff_of_le (k : ℕ) {t x : ℝ} (h : x ≤ t) : cutoff k t x = 1 :=
  smoothTransition.one_of_one_le <|
    le_add_of_nonneg_right (mul_nonneg (by positivity) (sub_nonneg.mpr h))

private lemma cutoff_of_mul_le (k : ℕ) {t x : ℝ} (h : (1 : ℝ) ≤ (k : ℝ) * (x - t)) :
    cutoff k t x = 0 := by
  apply smoothTransition.zero_of_nonpos
  linarith only [h, mul_sub (k : ℝ) t x, mul_sub (k : ℝ) x t]

private lemma cutoff_deriv_nonpos (k : ℕ) (t x : ℝ) : deriv (cutoff k t) x ≤ 0 := by
  apply Antitone.deriv_nonpos
  intro x y hxy
  exact smoothTransition.monotone (by gcongr)

private lemma cutoff_deriv_compact (k : ℕ) (t : ℝ) : HasCompactSupport (deriv (cutoff k t)) := by
  by_cases hk : k = 0
  · subst k
    have he : cutoff 0 t = fun _ => (1 : ℝ) := by ext; simp [cutoff]
    rw [he, show deriv (fun _ : ℝ => (1 : ℝ)) = 0 by ext; simp]
    exact HasCompactSupport.zero
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := t) (b := t + 1)) ?_
  intro x hx
  by_contra h
  apply hx
  simp only [mem_Icc, not_and_or, not_le] at h
  have hk' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
  rcases h with h | h
  · have hEq : cutoff k t =ᶠ[𝓝 x] fun _ => (1 : ℝ) :=
      (eventually_lt_nhds h).mono fun _ hy => cutoff_of_le k hy.le
    simpa using hEq.deriv_eq
  · have hEq : cutoff k t =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [eventually_gt_nhds h] with y hy
      apply cutoff_of_mul_le
      have hy' : 1 ≤ y - t := by linarith
      exact one_le_mul_of_one_le_of_one_le hk' hy'
    simpa using hEq.deriv_eq

private def tensor {n : ℕ} (g : Fin n → ℝ → ℝ) (x : V n) : ℝ :=
  ∏ i, g i (x i)

private def diffCoord {n : ℕ} (g : Fin n → ℝ → ℝ) (i : Fin n) : Fin n → ℝ → ℝ :=
  Function.update g i (deriv (g i))

private lemma tensor_contDiff {n : ℕ} {r : ℕ∞ω} {g : Fin n → ℝ → ℝ}
    (hg : ∀ i, ContDiff ℝ r (g i)) : ContDiff ℝ r (tensor g) := by
  unfold tensor
  exact contDiff_prod fun i _ => (hg i).comp
    (ContinuousLinearMap.contDiff (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) i))

private lemma tensor_slice {n : ℕ} {g : Fin n → ℝ → ℝ} (i : Fin n) (x : V n) (t : ℝ)
    (hg : DifferentiableAt ℝ (g i) t) :
    HasDerivAt (fun s => tensor g (toLp 2 (Function.update (ofLp x) i s)))
      (tensor (diffCoord g i) (toLp 2 (Function.update (ofLp x) i t))) t := by
  let c : ℝ := ∏ j ∈ Finset.univ.erase i, g j (x j)
  have h (v : Fin n → ℝ → ℝ) (hv : ∀ j, j ≠ i → v j = g j) (s : ℝ) :
      tensor v (toLp 2 (Function.update (ofLp x) i s)) = c * v i s := by
    unfold tensor
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
    congr 1
    · apply Finset.prod_congr rfl
      intro j hj
      have hji := (Finset.mem_erase.mp hj).1
      simp [hv j hji, Function.update_of_ne hji]
    · simp
  have h' (j : Fin n) (hj : j ≠ i) : diffCoord g i j = g j := by simp [diffCoord, hj]
  simp_rw [h g (fun _ _ => rfl)]
  rw [h (diffCoord g i) h']
  simpa [diffCoord] using hg.hasDerivAt.const_mul c

private lemma diffCoord_smooth {n : ℕ} {g : Fin n → ℝ → ℝ}
    (hg : ∀ i, ContDiff ℝ ∞ (g i)) (i j : Fin n) : ContDiff ℝ ∞ (diffCoord g i j) := by
  by_cases h : j = i
  · subst j
    simpa [diffCoord] using (contDiff_infty_iff_deriv.mp (hg i)).2
  · simpa [diffCoord, h] using hg j

private lemma tensor_growth {n : ℕ} {g : Fin n → ℝ → ℝ}
    (hg : ∀ i, ∃ C : ℝ, ∀ x, |g i x| ≤ C) (a : ℝ) (ha : 0 < a) :
    Tendsto (fun x : V n => |tensor g x| * Real.exp (-a * ∑ j, x j ^ 2))
      (cocompact _) (𝓝 0) := by
  choose C hC using hg
  have hC₀ (i : Fin n) : 0 ≤ C i := (abs_nonneg _).trans (hC i 0)
  have h (x : V n) : |tensor g x| ≤ ∏ i, C i := by
    simp only [tensor, Finset.abs_prod]
    exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => hC i _
  have hE : Tendsto (fun x : V n => Real.exp (-(a * ∑ j, x j ^ 2))) (cocompact _) (𝓝 0) := by
    have hn : Tendsto (fun x : V n => a * ‖x‖ ^ 2) (cocompact _) atTop :=
      ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
        (tendsto_norm_cocompact_atTop (E := V n))).const_mul_atTop ha
    simpa only [Function.comp_def, EuclideanSpace.real_norm_sq_eq] using
      Real.tendsto_exp_neg_atTop_nhds_zero.comp hn
  simpa only [neg_mul] using
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hE.const_mul (∏ i, C i))
      (f := fun x : V n => |tensor g x| * Real.exp (-(a * ∑ j, x j ^ 2)))
      (fun x => by positivity) (fun x => mul_le_mul_of_nonneg_right (h x) (Real.exp_pos _).le)

private lemma diffCoord_bounded {n : ℕ} {g : Fin n → ℝ → ℝ}
    (hg : ∀ i, ∃ C : ℝ, ∀ x, |g i x| ≤ C)
    (hd : ∀ i, ∃ C : ℝ, ∀ x, |deriv (g i) x| ≤ C) (i j : Fin n) :
    ∃ C : ℝ, ∀ x, |diffCoord g i j x| ≤ C := by
  by_cases h : j = i
  · subst j
    simpa [diffCoord] using hd i
  · simpa [diffCoord, h] using hg j

private lemma cutoff_integral_le {n : ℕ} (hn : 1 ≤ n)
    {SX SY : Matrix (Fin n) (Fin n) ℝ} (hSX : SX.PosSemidef) (hSY : SY.PosSemidef)
    (hvariance : ∀ i, SX i i = SY i i) (hcovariance : ∀ i j, SY i j ≤ SX i j)
    (k : ℕ) (t : Fin n → ℝ) :
    (∫ x, tensor (fun i => cutoff k (t i)) x ∂multivariateGaussian 0 SY) ≤
      ∫ x, tensor (fun i => cutoff k (t i)) x ∂multivariateGaussian 0 SX := by
  let g := fun i => cutoff k (t i)
  have hgs (i : Fin n) : ContDiff ℝ ∞ (g i) := cutoff_smooth k (t i)
  have hgb (i : Fin n) : ∃ C : ℝ, ∀ x, |g i x| ≤ C :=
    ⟨1, fun x => (abs_of_nonneg (cutoff_nonneg k _ _)).symm ▸ cutoff_le_one k _ _⟩
  have hdb (i : Fin n) : ∃ C : ℝ, ∀ x, |deriv (g i) x| ≤ C := by
    simpa only [Real.norm_eq_abs] using (cutoff_deriv_compact k (t i)).exists_bound_of_continuous
      ((hgs i).continuous_deriv (by simp))
  have hdc (i j : Fin n) : ∃ C : ℝ, ∀ x, |diffCoord g i j x| ≤ C :=
    diffCoord_bounded hgb hdb i j
  have hddc (i j : Fin n) : ∃ C : ℝ, ∀ x, |deriv (diffCoord g i j) x| ≤ C := by
    by_cases h : j = i
    · subst j
      simpa only [diffCoord, Function.update_self, Real.norm_eq_abs] using
        (cutoff_deriv_compact k (t i)).deriv.exists_bound_of_continuous
          (((contDiff_infty_iff_deriv.mp (hgs i)).2).continuous_deriv (by simp))
    · simpa [diffCoord, h] using hdb j
  have h := kahane_gaussian_interpolation n hn SY SX hSY hSX
    (tensor g) (tensor_contDiff fun i => (hgs i).of_le (by simp))
    (fun j => tensor (diffCoord g j))
    (fun j x u => tensor_slice j x u ((hgs j).differentiable (by simp) u))
    (fun i j => tensor (diffCoord (diffCoord g j) i))
    (fun i j x u => tensor_slice i x u ((diffCoord_smooth hgs j i).differentiable (by simp) u))
    (tensor_growth hgb) (fun j => tensor_growth (hdc j))
    (fun i j => tensor_growth (diffCoord_bounded (hdc j) (hddc j) i))
  let A : Set (Fin n × Fin n) := {p | p.1 ≠ p.2}
  refine (h.2.2.2 A ∅ (disjoint_empty _) ?_ (fun i j _ => hcovariance i j) ?_
    (by simp) (by simp)).2
  · intro i j hij
    have he : i = j := by simpa [A] using hij
    subst j
    exact (hvariance i).symm
  · intro i j x hij
    have hne : i ≠ j := hij
    have hji := Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ j⟩
    unfold tensor
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), ← Finset.prod_erase_mul _ _ hji]
    simp only [diffCoord, Function.update_self, Function.update_of_ne hne,
      Function.update_of_ne (Ne.symm hne)]
    refine mul_nonneg_of_nonpos_of_nonpos
      (mul_nonpos_of_nonneg_of_nonpos ?_ (cutoff_deriv_nonpos k _ _))
      (cutoff_deriv_nonpos k _ _)
    refine Finset.prod_nonneg fun l hl => ?_
    have hlj := (Finset.mem_erase.mp hl).1
    have hli := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hl)).1
    simpa [diffCoord, hlj, hli] using cutoff_nonneg k (t l) (x l)

private lemma orthant_measurable {n : ℕ} (t : Fin n → ℝ) :
    MeasurableSet {x : V n | ∀ i, x i ≤ t i} := by
  rw [show {x : V n | ∀ i, x i ≤ t i} = ⋂ i, {x : V n | x i ≤ t i} by ext; simp]
  exact MeasurableSet.iInter fun i => measurableSet_le (EuclideanSpace.proj i).continuous.measurable
    measurable_const

private lemma integral_tensor_cutoff_tendsto {n : ℕ} (μ : Measure (V n)) [IsFiniteMeasure μ]
    (t : Fin n → ℝ) :
    Tendsto (fun k : ℕ => ∫ x, tensor (fun i => cutoff k (t i)) x ∂μ) atTop
      (𝓝 (μ.real {x | ∀ i, x i ≤ t i})) := by
  let s : Set (V n) := {x | ∀ i, x i ≤ t i}
  rw [← integral_indicator_one (orthant_measurable t)]
  refine tendsto_integral_of_dominated_convergence (fun _ => 1)
    (fun k => (tensor_contDiff fun i => cutoff_smooth k (t i)).continuous.aestronglyMeasurable)
    (integrable_const _) (fun k => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
  · unfold tensor
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun i _ => cutoff_nonneg k (t i) (x i))]
    exact Finset.prod_le_one₀ (fun i _ => cutoff_nonneg k _ _) fun i _ => cutoff_le_one k _ _
  · by_cases hx : x ∈ s
    · refine tendsto_atTop_of_eventually_const (i₀ := 0) fun k _ => ?_
      rw [indicator_of_mem hx, Pi.one_apply]
      have h (i : Fin n) : cutoff k (t i) (x i) = 1 := cutoff_of_le k (hx i)
      simp [tensor, h]
    · obtain ⟨i, hi⟩ : ∃ i, t i < x i := by simpa [s, not_forall, not_le] using hx
      obtain ⟨K, hK⟩ := exists_nat_gt (1 / (x i - t i))
      refine tendsto_atTop_of_eventually_const (i₀ := K) fun k hk => ?_
      have hK' : (1 : ℝ) ≤ (k : ℝ) * (x i - t i) := by
        have hle : (K : ℝ) ≤ k := by exact_mod_cast hk
        exact (div_le_iff₀ (sub_pos.mpr hi)).mp (hK.le.trans hle)
      rw [indicator_of_notMem hx]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (cutoff_of_mul_le k hK')

private lemma measure_orthant_le {n : ℕ} (hn : 1 ≤ n)
    {SX SY : Matrix (Fin n) (Fin n) ℝ} (hSX : SX.PosSemidef) (hSY : SY.PosSemidef)
    (hvariance : ∀ i, SX i i = SY i i) (hcovariance : ∀ i j, SY i j ≤ SX i j)
    (t : Fin n → ℝ) :
    (multivariateGaussian 0 SY) {x | ∀ i, x i ≤ t i} ≤
      (multivariateGaussian 0 SX) {x | ∀ i, x i ≤ t i} := by
  apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp
  exact le_of_tendsto_of_tendsto (integral_tensor_cutoff_tendsto (multivariateGaussian 0 SY) t)
    (integral_tensor_cutoff_tendsto (multivariateGaussian 0 SX) t)
    (Eventually.of_forall fun k => cutoff_integral_le hn hSX hSY hvariance hcovariance k t)

private lemma measure_lt_le_of_cdf {Ω : Type*} [MeasurableSpace Ω] {μ ν : Measure Ω}
    {f : Ω → ℝ} (h : ∀ t, ν {x | f x ≤ t} ≤ μ {x | f x ≤ t}) (t : ℝ) :
    ν {x | f x < t} ≤ μ {x | f x < t} := by
  let s (q : Iio t) : Set Ω := {x | f x ≤ q.1}
  have hs : Monotone s := by
    intro a b hab x hx
    exact (show f x ≤ a.1 from hx).trans (show a.1 ≤ b.1 from hab)
  have hu : {x | f x < t} = ⋃ q, s q := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion, s]
    exact ⟨fun hx => let ⟨q, hq₁, hq₂⟩ := exists_between hx; ⟨⟨q, hq₂⟩, hq₁.le⟩,
      fun ⟨q, hq⟩ => hq.trans_lt q.2⟩
  rw [hu, hs.measure_iUnion, hs.measure_iUnion]
  exact iSup_mono fun q => h q.1

private lemma measure_compl_le_compl {Ω : Type*} [MeasurableSpace Ω] {μ ν : Measure Ω}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {s : Set Ω} (hs : MeasurableSet s)
    (h : ν s ≤ μ s) : μ sᶜ ≤ ν sᶜ := by
  rw [measure_compl hs (measure_ne_top _ _), measure_compl hs (measure_ne_top _ _),
    measure_univ, measure_univ]
  exact tsub_le_tsub_left h _

private lemma integral_le_of_pos_tail {Ω : Type*} [MeasurableSpace Ω] {μ ν : Measure Ω}
    {f : Ω → ℝ} (hfμ : Integrable f μ) (hfν : Integrable f ν) (hf₀ : ∀ x, 0 ≤ f x)
    (h : ∀ t > 0, μ {x | t < f x} ≤ ν {x | t < f x}) :
    (∫ x, f x ∂μ) ≤ ∫ x, f x ∂ν := by
  have hm := hfμ.lintegral_lt_top.ne
  have hn := hfν.lintegral_lt_top.ne
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hf₀) hfμ.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hf₀) hfν.aestronglyMeasurable]
  apply (ENNReal.toReal_le_toReal hm hn).mpr
  rw [lintegral_eq_lintegral_meas_lt _ (ae_of_all _ hf₀) hfμ.aemeasurable,
    lintegral_eq_lintegral_meas_lt _ (ae_of_all _ hf₀) hfν.aemeasurable]
  exact setLIntegral_mono' measurableSet_Ioi h

private lemma integral_le_of_cdf {Ω : Type*} [MeasurableSpace Ω] {μ ν : Measure Ω}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : Ω → ℝ} (hf : Measurable f) (hfμ : Integrable f μ) (hfν : Integrable f ν)
    (h : ∀ t, ν {x | f x ≤ t} ≤ μ {x | f x ≤ t}) :
    (∫ x, f x ∂μ) ≤ ∫ x, f x ∂ν := by
  rw [integral_eq_integral_pos_part_sub_integral_neg_part hfμ,
    integral_eq_integral_pos_part_sub_integral_neg_part hfν]
  apply sub_le_sub
  · apply integral_le_of_pos_tail hfμ.pos_part hfν.pos_part (fun _ => le_max_right _ _)
    intro t ht
    have he : {x | t < max (f x) 0} = {x | f x ≤ t}ᶜ := by ext; simp [not_lt.mpr ht.le]
    rw [he]
    exact measure_compl_le_compl (measurableSet_le hf measurable_const) (h t)
  · apply integral_le_of_pos_tail hfν.neg_part hfμ.neg_part (fun _ => le_max_right _ _)
    intro t ht
    have he : {x | t < max (-f x) 0} = {x | f x < -t} := by
      ext x
      simp only [mem_ofPred_eq, lt_max_iff, not_lt.mpr ht.le, or_false]
      constructor <;> intro h' <;> linarith only [h']
    rw [he]
    exact measure_lt_le_of_cdf h (-t)

end

/-- **Slepian's Gaussian comparison lemma.** Let $X$ and $Y$ be centered Gaussian vectors in
$\mathbb{R}^n$, with $n \ge 1$. Their covariance matrices $S_X$ and $S_Y$ are positive
semidefinite (possibly singular). Assume that their diagonals are equal and that
$(S_Y)_{ij} \le (S_X)_{ij}$ for every pair of indices.

For any coordinate thresholds $t_i$, the probability that $Y_i \le t_i$ for all $i$ is at
most the probability that $X_i \le t_i$ for all $i$. Also, for every real $u$,
$\mathbb{P}(\max_i X_i \ge u) \le \mathbb{P}(\max_i Y_i \ge u)$, and
$\mathbb{E}[\max_i X_i] \le \mathbb{E}[\max_i Y_i]$.

Source: [D. Slepian, *The One-Sided Barrier Problem for Gaussian Noise*
(Theorem 1)][slepian1962barrier] (not read; unverified).

Source: [R. Vershynin, *High-Dimensional Probability: An Introduction with Applications in Data
Science* (Theorem 7.2.1)][vershynin2018highdimensional] (not read; unverified). -/
public theorem slepian_gaussian_comparison (n : ℕ) (hn : 1 ≤ n)
    (SX SY : Matrix (Fin n) (Fin n) ℝ) (hSX : SX.PosSemidef) (hSY : SY.PosSemidef)
    (hvariance : ∀ i, SX i i = SY i i) (hcovariance : ∀ i j, SY i j ≤ SX i j) :
    let μX := multivariateGaussian 0 SX
    let μY := multivariateGaussian 0 SY
    let coordinateMax (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn)) (fun i => x i)
    (∀ t : Fin n → ℝ, μY {x | ∀ i, x i ≤ t i} ≤ μX {x | ∀ i, x i ≤ t i}) ∧
      (∀ u : ℝ, μX {x | u ≤ coordinateMax x} ≤ μY {x | u ≤ coordinateMax x}) ∧
      (∫ x, coordinateMax x ∂μX) ≤ ∫ x, coordinateMax x ∂μY := by
  intro μX μY coordinateMax
  have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn)
  have hOrthant := measure_orthant_le hn hSX hSY hvariance hcovariance
  have hCdf (t : ℝ) : μY {x | coordinateMax x ≤ t} ≤ μX {x | coordinateMax x ≤ t} := by
    have he : {x | coordinateMax x ≤ t} = {x | ∀ i : Fin n, x i ≤ t} := by
      ext x
      change (Finset.univ.sup' hne (fun i => x i) ≤ t) ↔ ∀ i, x i ≤ t
      simp
    rw [he]
    exact hOrthant (fun _ => t)
  have hc : Continuous coordinateMax := by
    change Continuous (fun x : V n => Finset.univ.sup' hne (fun i => x i))
    exact Continuous.finset_sup'_apply hne fun i _ =>
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin n) i).continuous
  have hi (μ : Measure (V n)) [IsGaussian μ] : Integrable coordinateMax μ := by
    refine IsGaussian.integrable_id.norm.mono' hc.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' hne (fun i => x i)
    change ‖Finset.univ.sup' hne (fun i => x i)‖ ≤ ‖x‖
    rw [hi]
    exact PiLp.norm_apply_le _ _
  refine ⟨hOrthant, ?_, integral_le_of_cdf hc.measurable (hi μX) (hi μY) hCdf⟩
  intro t
  have he : {x | t ≤ coordinateMax x} = {x | coordinateMax x < t}ᶜ := by ext; simp
  rw [he]
  exact measure_compl_le_compl (measurableSet_lt hc.measurable measurable_const)
    (measure_lt_le_of_cdf hCdf t)

end ProbabilityTheory
