/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Truncating the Laplace integral of a squared share

On a probability space, let `A` and `S` be a.e. measurable and nonnegative, with `A ≤ S²`.
For `0 < c ≤ M`, truncating the Laplace integral for `E[A / S²]` to `(c, M]` incurs an error
of at most `1 - L(c) + 2 L(M / 2)`, where `L(t) = E[exp (-t S)]`.
-/

namespace WantedExt.Biology.GaltonWatsonImmigrationCoalescenceWanted

open MeasureTheory Filter Topology Real Set

private noncomputable def tail (x : ℝ) := (1 + x) * exp (-x)

private theorem tail_bounds {x : ℝ} (hx : 0 ≤ x) : 0 ≤ tail x ∧ tail x ≤ 1 ∧
    exp (-x) ≤ tail x ∧ tail x ≤ 2 * exp (-(x / 2)) := by
  have hh := add_one_le_exp (x / 2)
  have h := add_one_le_exp x
  simp only [tail]
  rw [exp_neg, exp_neg (x / 2)]
  have hp := exp_pos x
  have hp' := exp_pos (x / 2)
  refine ⟨mul_nonneg (by linarith) (inv_nonneg.mpr hp.le), ?_, ?_, ?_⟩
  · rw [← div_eq_mul_inv, div_le_one hp]; linarith
  · nlinarith [mul_nonneg hx (inv_nonneg.mpr hp.le)]
  · rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_le_div_iff₀ hp hp']
    rw [show exp x = exp (x / 2) * exp (x / 2) by rw [← exp_add]; congr 1; ring]
    nlinarith [mul_nonneg (show 0 ≤ 2 * exp (x / 2) - (1 + x) by linarith) hp'.le]

private theorem interval_kernel {b : ℝ} (hb : 0 ≤ b) {a : ℝ} (ha : 0 ≤ a) (hab : a ≤ b ^ 2)
    {c M : ℝ} (hcM : c ≤ M) :
    (∫ t in Ioc c M, t * (a * exp (-(b * t)))) = a / b ^ 2 * (tail (c * b) - tail (M * b)) := by
  rcases eq_or_lt_of_le hb with rfl | hp
  · have hz : a = 0 := le_antisymm (by simpa using hab) ha
    simp [hz]
  · let F (t : ℝ) := -(a / b ^ 2) * tail (t * b)
    have hd (t : ℝ) : HasDerivAt F (t * (a * exp (-(b * t)))) t := by
      have hh := (hasDerivAt_id t).mul_const b
      have hh' := ((hh.const_add 1).mul hh.neg.exp).const_mul (-(a / b ^ 2))
      convert hh' using 1
      · rfl
      · simp only [Pi.neg_apply, id_eq, one_mul, mul_comm b t]
        field_simp
        ring
    rw [← intervalIntegral.integral_of_le hcM,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
        ((by fun_prop : Continuous (fun t : ℝ => t * (a * exp (-(b * t))))).intervalIntegrable ..)]
    dsimp [F]
    ring

private theorem cutoff_error {a b c M : ℝ} (hb : 0 ≤ b) (ha : 0 ≤ a) (hab : a ≤ b ^ 2)
    (hc : 0 ≤ c) (hcM : c ≤ M) :
    |a / b ^ 2 - ∫ t in Ioc c M, t * (a * exp (-(b * t)))| ≤
      1 - exp (-(c * b)) + 2 * exp (-(M / 2 * b)) := by
  rw [interval_kernel hb ha hab hcM]
  have hq : 0 ≤ a / b ^ 2 := div_nonneg ha (sq_nonneg _)
  have hq' : a / b ^ 2 ≤ 1 := div_le_one_of_le₀ hab (sq_nonneg _)
  obtain ⟨_, h1, h2, _⟩ := tail_bounds (mul_nonneg hc hb)
  obtain ⟨h3, _, _, h4⟩ := tail_bounds (mul_nonneg (hc.trans hcM) hb)
  rw [show a / b ^ 2 - a / b ^ 2 * (tail (c * b) - tail (M * b)) =
    a / b ^ 2 * (1 - tail (c * b) + tail (M * b)) by ring,
    abs_of_nonneg (mul_nonneg hq (by linarith))]
  apply (mul_le_of_le_one_left (by linarith : 0 ≤ 1 - tail (c * b) + tail (M * b)) hq').trans
  rw [show M / 2 * b = M * b / 2 by ring]
  linarith

private noncomputable abbrev tilt {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (A S : Ω → ℝ) (t : ℝ) := t * ∫ x, A x * exp (-(S x * t)) ∂P

/-- Compact-interval approximation, uniformly over all nonnegative numerators `A ≤ S²`.
The zero-total-mass samples have zero numerator. -/
public theorem laplace_ratio_cutoff {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {A S : Ω → ℝ} (hA : AEMeasurable A P) (hS : AEMeasurable S P)
    (ha : ∀ x, 0 ≤ A x) (hs : ∀ x, 0 ≤ S x) (has : ∀ x, A x ≤ S x ^ 2)
    {c M : ℝ} (hc : 0 < c) (hcM : c ≤ M) :
    |(∫ x, A x / S x ^ 2 ∂P) - ∫ t in Ioc c M, t * ∫ x, A x * exp (-(S x * t)) ∂P| ≤
      1 - (∫ x, exp (-(c * S x)) ∂P) + 2 * ∫ x, exp (-(M / 2 * S x)) ∂P := by
  let R : Measure ℝ := volume.restrict (Ioc c M)
  let K (t : ℝ) (x : Ω) := t * (A x * exp (-(S x * t)))
  have hR : IsFiniteMeasure R := ⟨by simp [R, Real.volume_Ioc]⟩
  have hK : Integrable (Function.uncurry K) (R.prod P) := by
    have hm : AEMeasurable (Function.uncurry K) (R.prod P) := measurable_fst.aemeasurable.mul
      (hA.comp_snd.mul ((hS.comp_snd.mul measurable_fst.aemeasurable).neg.exp))
    apply Integrable.of_bound hm.aestronglyMeasurable (2 / c)
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem
      (μ := (volume : Measure ℝ)) measurableSet_Ioc)] with z hz
    have ht : 0 < z.1 := hc.trans hz.1
    have h := Real.pow_div_factorial_le_exp (S z.2 * z.1) (mul_nonneg (hs _) ht.le) 2
    norm_num [mul_pow] at h
    change ‖z.1 * (A z.2 * exp (-(S z.2 * z.1)))‖ ≤ _
    rw [Real.norm_of_nonneg (mul_nonneg ht.le (mul_nonneg (ha _) (exp_pos _).le)), exp_neg,
      ← mul_assoc, ← div_eq_mul_inv]
    apply (le_trans _ (div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) hc hz.1.le))
    rw [div_le_div_iff₀ (exp_pos _) ht]
    nlinarith [mul_le_mul_of_nonneg_right (has z.2) (sq_nonneg z.1)]
  have hinter : (∫ t in Ioc c M, tilt P A S t) = ∫ x, (∫ t in Ioc c M, K t x) ∂P := by
    simp only [tilt, ← integral_const_mul]
    exact integral_integral_swap hK
  change |(∫ x, A x / S x ^ 2 ∂P) - ∫ t in Ioc c M, tilt P A S t| ≤ _
  rw [hinter]
  have hq : Integrable (fun x => A x / S x ^ 2) P := Integrable.of_bound
    (hA.div (hS.pow_const 2)).aestronglyMeasurable 1 (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (div_nonneg (ha x) (sq_nonneg _))]
      exact div_le_one_of_le₀ (has x) (sq_nonneg _))
  have hL (u : ℝ) (hu : 0 ≤ u) : Integrable (fun x => exp (-(u * S x))) P := Integrable.of_bound
    (hS.const_mul u).neg.exp.aestronglyMeasurable 1 (ae_of_all _ fun x =>
      (Real.norm_of_nonneg (exp_pos _).le).trans_le
        (exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hu (hs x)))))
  have hbound := ((integrable_const (μ := P) (1 : ℝ)).sub (hL c hc.le)).add
    ((hL (M / 2) (by linarith)).const_mul 2)
  have heq : (∫ x, (1 - exp (-(c * S x))) + 2 * exp (-(M / 2 * S x)) ∂P) = _ :=
    integral_add ((integrable_const _).sub (hL c hc.le)) ((hL (M / 2) (by linarith)).const_mul 2)
  have hinner : Integrable (fun x => ∫ t in Ioc c M, K t x) P := hK.integral_prod_right
  rw [← integral_sub hq hinner, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hbound ?_).trans_eq ?_
  · exact ae_of_all _ fun x => cutoff_error (hs x) (ha x) (has x) hc.le hcM
  · simpa only [Pi.add_apply, Pi.sub_apply, integral_sub (integrable_const _) (hL c hc.le),
      integral_const, probReal_univ,
      one_smul, integral_const_mul] using heq

private theorem tilted_compact {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {A S : ℕ → Ω → ℝ} (hA : ∀ n, AEMeasurable (A n) P)
    (hS : ∀ n, AEMeasurable (S n) P) (ha : ∀ n x, 0 ≤ A n x) (hs : ∀ n x, 0 ≤ S n x)
    (has : ∀ n x, A n x ≤ S n x ^ 2) {f : ℝ → ℝ} {c M : ℝ} (hc : 0 < c)
    (h : ∀ t, 0 < t → Tendsto (fun n => tilt P (A n) (S n) t) atTop (𝓝 (f t))) :
    Tendsto (fun n => ∫ t in Ioc c M, tilt P (A n) (S n) t) atTop (𝓝 (∫ t in Ioc c M, f t)) := by
  let R := (volume : Measure ℝ).restrict (Ioc c M)
  have hR : IsFiniteMeasure R := ⟨by simp [R, Real.volume_Ioc]⟩
  apply tendsto_integral_of_dominated_convergence (fun _ => 2 / c)
  · intro n
    have hm : AEMeasurable (fun z : ℝ × Ω => A n z.2 * exp (-(S n z.2 * z.1))) (R.prod P) :=
      (hA n).comp_snd.mul (((hS n).comp_snd.mul measurable_fst.aemeasurable).neg.exp)
    have hm' := hm.aestronglyMeasurable.integral_prod_right'.aemeasurable
    exact (measurable_id.aemeasurable.mul hm').aestronglyMeasurable
  · exact integrable_const _ (μ := R)
  · intro n
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with t ht
    rw [tilt, ← integral_const_mul]
    refine (norm_integral_le_of_norm_le_const (C := 2 / c) ?_).trans_eq (by simp)
    refine ae_of_all _ fun x => ?_
    have hp := hc.trans ht.1
    have hpow := Real.pow_div_factorial_le_exp (S n x * t) (mul_nonneg (hs ..) hp.le) 2
    norm_num [mul_pow] at hpow
    rw [Real.norm_of_nonneg (mul_nonneg hp.le (mul_nonneg (ha ..) (exp_pos _).le)), exp_neg,
      ← mul_assoc, ← div_eq_mul_inv]
    apply (le_trans _ (div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) hc ht.1.le))
    rw [div_le_div_iff₀ (exp_pos _) hp]
    nlinarith [mul_le_mul_of_nonneg_right (has n x) (sq_nonneg t)]
  · exact (ae_restrict_mem measurableSet_Ioc).mono fun t ht => h t (hc.trans ht.1)

/-- Pointwise convergence of tilted squared masses is enough for convergence of the expected
ratios when the total-mass Laplace transforms have limits continuous at zero and vanishing
at infinity. No global integrable bound on the finite-sample transforms is assumed. -/
public theorem tendsto_ratio_of_tilted {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {A S : ℕ → Ω → ℝ} (hA : ∀ n, AEMeasurable (A n) P)
    (hS : ∀ n, AEMeasurable (S n) P) (ha : ∀ n x, 0 ≤ A n x) (hs : ∀ n x, 0 ≤ S n x)
    (has : ∀ n x, A n x ≤ S n x ^ 2) {L F : ℝ → ℝ} (hF : IntegrableOn F (Ioi 0))
    (hL : ∀ t, 0 < t → Tendsto (fun n => ∫ x, exp (-(t * S n x)) ∂P) atTop (𝓝 (L t)))
    (h0 : Tendsto L (𝓝[>] 0) (𝓝 1)) (htop : Tendsto L atTop (𝓝 0))
    (h : ∀ t, 0 < t → Tendsto (fun n => t * ∫ x, A n x * exp (-(S n x * t)) ∂P) atTop (𝓝 (F t))) :
    Tendsto (fun n => ∫ x, A n x / S n x ^ 2 ∂P) atTop (𝓝 (∫ t in Ioi 0, F t)) := by
  let M (j : ℕ) : ℝ := (j : ℝ) + 1
  let c (j : ℕ) := (M j)⁻¹
  have hp (j) : 0 < M j := by dsimp [M]; positivity
  have hc (j) : 0 < c j := inv_pos.mpr (hp j)
  have hM : Tendsto M atTop atTop := tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hcut : Tendsto c atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2
    ⟨tendsto_inv_atTop_zero.comp hM, .of_forall hc⟩
  have hcM (j) : c j ≤ M j := by
    change (M j)⁻¹ ≤ M j
    rw [inv_le_iff_one_le_mul₀ (hp j)]
    have hj : 1 ≤ M j := by dsimp [M]; linarith [Nat.cast_nonneg (α := ℝ) j]
    nlinarith
  let B (j : ℕ) := Ioc (c j) (M j)
  let I (j : ℕ) := ∫ t in B j, F t
  have hI : Tendsto I atTop (𝓝 (∫ t in Ioi 0, F t)) := by
    have H := tendsto_integral_of_dominated_convergence (μ := (volume : Measure ℝ).restrict (Ioi 0))
      (F := fun j => (B j).indicator F) (f := F) (fun t => ‖F t‖)
      (fun j => hF.aestronglyMeasurable.indicator (measurableSet_Ioc (a := c j) (b := M j))) hF.norm
      (fun j => ae_of_all _ fun x => by by_cases hb : x ∈ B j <;> simp [Set.indicator, hb])
      ((ae_restrict_mem measurableSet_Ioi).mono fun x hx => tendsto_const_nhds.congr'
        (((tendsto_nhds_of_tendsto_nhdsWithin hcut).eventually_lt_const hx).and
          (hM.eventually_ge_atTop x) |>.mono fun j hj => (indicator_of_mem hj F).symm))
    apply H.congr
    intro j
    rw [integral_indicator measurableSet_Ioc,
      Measure.restrict_restrict_of_subset (show B j ⊆ Ioi 0 from fun x hx => (hc j).trans hx.1)]
  have he := ((h0.comp hcut).const_sub 1).add
    ((htop.comp (hM.atTop_div_const (by norm_num : (0 : ℝ)<2))).const_mul 2)
  simp only [sub_self, mul_zero, add_zero] at he
  apply Metric.tendsto_nhds.2
  intro ε hε
  obtain ⟨j, hδ, hIj⟩ := ((he.eventually_lt_const (by linarith : 0 < ε / 4)).and
    (Metric.tendsto_nhds.1 hI (ε / 4) (by linarith))).exists
  have hεj : 1 - L (c j) + 2 * L (M j / 2) < ε / 4 := hδ
  have hR := ((hL (c j) (hc j)).const_sub 1).add ((hL (M j / 2) (half_pos (hp j))).const_mul 2)
  have hsmall := hR.eventually_lt_const (show 1 - L (c j) + 2 * L (M j / 2)<ε / 2 by linarith)
  have hclose := Metric.tendsto_nhds.1 (tilted_compact P hA hS ha hs has (M := M j) (hc j) h)
    (ε / 4) (by linarith)
  filter_upwards [hsmall, hclose] with n hn hn'
  have hbound := laplace_ratio_cutoff P (hA n) (hS n) (ha n) (hs n) (has n) (hc j) (hcM j)
  have hb : dist (∫ x, A n x / S n x ^ 2 ∂P) (∫ t in B j, tilt P (A n) (S n) t) < ε / 2 :=
    hbound.trans_lt hn
  exact (dist_triangle4 _ (∫ t in B j, tilt P (A n) (S n) t) (I j) _).trans_lt
    (by change _ + dist (∫ t in B j, tilt P (A n) (S n) t) (I j) + _ < ε; linarith)

end WantedExt.Biology.GaltonWatsonImmigrationCoalescenceWanted
