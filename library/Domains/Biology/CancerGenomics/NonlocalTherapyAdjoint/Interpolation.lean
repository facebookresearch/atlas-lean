/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.NonlocalTherapyAdjoint.Inward
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Estimates on inward spatial averages

Integrating the gradient on segments that stay inside the domain gives a quadratic
bound on the mean-square error of the averages on a patch. The bound involves only
the gradient inside the domain, even though the averages use the zero extension.
In dimensions at most three the successive differences at scales `64⁻ⁿ` are summable
in `L³`. Combining the local estimates and using density yields interpolation on the
full weak-gradient graph.
-/

open MeasureTheory Filter Set Topology
open scoped RealInnerProductSpace ContDiff
open Domains.Biology.CancerGenomics.NonlocalCahnHilliardTherapy

namespace Domains.Biology.CancerGenomics.NonlocalTherapyAdjoint

noncomputable section

variable {N : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin N)
variable {Ω U : Set (EuclideanSpace ℝ (Fin N))} {u K : EuclideanSpace ℝ (Fin N) → ℝ}

private lemma integral_square {f : ℝ → ℝ} (hf : Continuous f) :
    ‖∫ s in Icc (0 : ℝ) 1, f s‖ ^ 2 ≤ ∫ s in Icc (0 : ℝ) 1, ‖f s‖ ^ 2 := by
  let m := ∫ s in Icc (0 : ℝ) 1, f s
  have h₁ : IntegrableOn (fun s => 2 * m * f s) (Icc (0 : ℝ) 1) :=
    (continuous_const.mul hf).integrableOn_Icc
  have h₂ : IntegrableOn (fun s => ‖f s‖ ^ 2) (Icc (0 : ℝ) 1) := (hf.norm.pow 2).integrableOn_Icc
  have h₃ : IntegrableOn (fun _ : ℝ => m ^ 2) (Icc (0 : ℝ) 1) := integrable_const _
  have h : (∫ s in Icc (0 : ℝ) 1, 2 * m * f s) ≤ ∫ s in Icc (0 : ℝ) 1, m ^ 2 + ‖f s‖ ^ 2 := by
    apply integral_mono h₁ (h₃.add h₂)
    intro s
    change 2 * m * f s ≤ m ^ 2 + ‖f s‖ ^ 2
    rw [Real.norm_eq_abs, sq_abs]
    linarith [sq_nonneg (f s - m)]
  rw [integral_const_mul, integral_add h₃ h₂, setIntegral_const] at h
  simp only [Real.volume_real_Icc, sub_zero, max_eq_left zero_le_one, one_smul] at h
  rw [Real.norm_eq_abs, sq_abs]
  unfold m at h
  linarith

private lemma segment_square (hu : ContDiff ℝ ∞ u) (x v : X) :
    ‖u (x - v) - u x‖ ^ 2 ≤ ‖v‖ ^ 2 * ∫ s in Icc (0 : ℝ) 1, ‖gradient u (x - s • v)‖ ^ 2 := by
  let f (s : ℝ) := u (x - s • v)
  let d (s : ℝ) := -⟪gradient u (x - s • v), v⟫
  have hgc : Continuous (gradient u) :=
    (InnerProductSpace.toDual ℝ X).symm.continuous.comp (hu.continuous_fderiv (by simp))
  have hc : Continuous (fun s : ℝ => gradient u (x - s • v)) := hgc.comp
    (continuous_const.sub (continuous_id.smul continuous_const))
  have hd : Continuous d := (hc.inner continuous_const).neg
  have hf (s : ℝ) : HasDerivAt f (d s) s := by
    have h := (hu.differentiable (by simp) (x - s • v)).hasFDerivAt.comp_hasDerivAt s
      (((hasDerivAt_id' s).smul_const v).const_sub x)
    simp only [one_smul, map_neg] at h
    unfold d
    rw [inner_gradient_left]
    exact h
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => hf s) (hd.intervalIntegrable 0 1)
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc] at he
  simp only [f, one_smul, zero_smul, sub_zero] at he
  rw [← he, ← integral_const_mul]
  apply (integral_square hd).trans
  refine integral_mono (hd.norm.pow 2).integrableOn_Icc
    (continuous_const.mul (hc.norm.pow 2)).integrableOn_Icc ?_
  intro s
  dsimp only [d]
  rw [norm_neg, mul_comm, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2

private lemma spatial_shift (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hU : IsOpen U)
    {g : X → ℝ} (hc : Continuous g) (hn : ∀ x, 0 ≤ g x) (v : X)
    (hv : ∀ x ∈ Ω ∩ U, x - v ∈ Ω) :
    (∫ x in Ω ∩ U, g (x - v)) ≤ ∫ x in Ω, g x := by
  have hi : IntegrableOn g Ω :=
    (hc.continuousOn.integrableOn_compact hb.isCompact_closure).mono_set subset_closure
  have hι : Integrable (Ω.indicator g) := (integrable_indicator_iff ho.measurableSet).mpr hi
  have hs : Integrable (fun x => Ω.indicator g (x - v)) :=
    (measurePreserving_sub_right volume v).integrable_comp_of_integrable hι
  have he : (∫ x in Ω ∩ U, g (x - v)) = ∫ x in Ω ∩ U, Ω.indicator g (x - v) := by
    apply setIntegral_congr_fun
    · exact (ho.inter hU).measurableSet
    · intro x hx
      exact (indicator_of_mem (hv x hx) _).symm
  rw [he, ← integral_indicator ho.measurableSet, ← integral_sub_right_eq_self (Ω.indicator g) v]
  apply setIntegral_le_integral hs
  filter_upwards with x
  by_cases hx : x - v ∈ Ω
  · rw [indicator_of_mem hx]
    exact hn _
  · simp [hx]

private lemma increment_bound (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hU : IsOpen U)
    (hu : ContDiff ℝ ∞ u) (v : X) (hv : ∀ x ∈ Ω ∩ U, ∀ s ∈ Icc (0 : ℝ) 1, x - s • v ∈ Ω) :
    (∫ x in Ω ∩ U, ‖u (x - v) - u x‖ ^ 2) ≤ ‖v‖ ^ 2 * ∫ x in Ω, ‖gradient u x‖ ^ 2 := by
  let g (x : X) := ‖gradient u x‖ ^ 2
  let F (x : X) (s : ℝ) := g (x - s • v)
  have hg : Continuous (gradient u) :=
    (InnerProductSpace.toDual ℝ X).symm.continuous.comp (hu.continuous_fderiv (by simp))
  have hc : Continuous g := hg.norm.pow 2
  have hcF : Continuous (Function.uncurry F) :=
    hc.comp (continuous_fst.sub (continuous_snd.smul continuous_const))
  have hi : Integrable (Function.uncurry F)
      ((volume.restrict (Ω ∩ U)).prod (volume.restrict (Icc (0 : ℝ) 1))) := by
    rw [Measure.prod_restrict]
    exact (hcF.continuousOn.integrableOn_compact
      (hb.isCompact_closure.prod isCompact_Icc)).mono_set
      (Set.prod_mono (inter_subset_left.trans subset_closure) Subset.rfl)
  have hj : IntegrableOn (fun x => ‖v‖ ^ 2 * ∫ s in Icc (0 : ℝ) 1, F x s) (Ω ∩ U) :=
    hi.integral_prod_left.const_mul _
  apply le_trans (integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _) hj
    (Eventually.of_forall fun x => segment_square hu x v))
  rw [integral_const_mul, integral_integral_swap hi]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have hz : (∫ s in Icc (0 : ℝ) 1, ∫ x in Ω ∩ U, F x s) ≤
      ∫ _s in Icc (0 : ℝ) 1, ∫ x in Ω, g x := by
    apply integral_mono_ae hi.integral_prod_right (integrable_const _)
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    exact spatial_shift ho hb hU hc (fun x => sq_nonneg _) (s • v) (fun x hx => hv x hx s hs)
  simpa [setIntegral_const, Real.volume_real_Icc] using hz

/-- On an open patch of a bounded open set with the indicated inward segments, average a
smooth compactly supported test at positive scale against a smooth nonnegative compactly
supported kernel of mass one. The squared `L²` error is at most the squared scale times the
squared bound on the kernel directions times the integral of the squared gradient on the set. -/
public theorem smooth_average_rate (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hU : IsOpen U)
    (hu : IsTestFunction u) (hk : IsTestFunction K) (hn : ∀ w, 0 ≤ K w) (hm : (∫ w, K w) = 1)
    {t C : ℝ} (ht : 0 < t) (hc : ∀ w ∈ tsupport K, ‖w‖ ≤ C)
    (hs : ∀ x ∈ Ω ∩ U, ∀ w ∈ tsupport K, ∀ s ∈ Ioc 0 t, x - s • w ∈ Ω) :
    (∫ x in Ω ∩ U, ‖(∫ y, scaled K t y • Ω.indicator u (x - y)) - u x‖ ^ 2) ≤
      (t * C) ^ 2 * ∫ x in Ω, ‖gradient u x‖ ^ 2 := by
  have hμ := ho.measurableSet
  have hi : Integrable (Ω.indicator u) :=
    (hu.1.continuous.integrable_of_hasCompactSupport hu.2).indicator hμ
  have hp : MemLp (Ω.indicator u) 2 :=
    (hu.1.continuous.memLp_of_hasCompactSupport hu.2).indicator hμ.nullMeasurableSet
  obtain ⟨hk', hn', hm', hs'⟩ := scaled_test hk hn hm ht
  refine le_trans (le_of_eq (integral_congr_ae ?_))
    (average_sq_le (Ω := Ω ∩ U) hp hi hk' hn' hm' ?_)
  · filter_upwards [ae_restrict_mem (ho.inter hU).measurableSet] with x hx
    rw [indicator_of_mem hx.1]
  intro v hv
  obtain ⟨w, hw, rfl⟩ := hs' v hv
  have hs₁ (x : X) (hx : x ∈ Ω ∩ U) (s : ℝ) (hs₀ : s ∈ Icc (0 : ℝ) 1) :
      x - s • t • w ∈ Ω := by
    rcases eq_or_lt_of_le hs₀.1 with he | he
    · simpa [← he] using hx.1
    rw [smul_smul]
    exact hs x hx w hw (s * t) ⟨mul_pos he ht, mul_le_of_le_one_left ht.le hs₀.2⟩
  refine le_trans (le_of_eq (integral_congr_ae ?_))
    ((increment_bound ho hb hU hu.1 (t • w) hs₁).trans ?_)
  · filter_upwards [ae_restrict_mem (ho.inter hU).measurableSet] with x hx
    have hm' : x - t • w ∈ Ω := hs x hx w hw t ⟨ht, le_rfl⟩
    rw [indicator_of_mem hx.1, indicator_of_mem hm']
  apply mul_le_mul_of_nonneg_right _ (integral_nonneg fun _ => sq_nonneg _)
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [norm_smul, Real.norm_of_nonneg ht.le]
  exact mul_le_mul_of_nonneg_left (hc w hw) ht.le

section Geometric

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}

/-- Natural exponent form of `lpNorm_eq_integral_norm_rpow_toReal` for positive exponents. -/
private lemma lp_power {E : Type*} [NormedAddCommGroup E] {v : α → E}
    (hv : AEStronglyMeasurable v μ) {m : ℕ} (hm : m ≠ 0) :
    lpNorm v m μ ^ m = ∫ x, ‖v x‖ ^ m ∂μ := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by positivity) (by simp) hv]
  simp only [ENNReal.toReal_natCast, Real.rpow_natCast]
  exact Real.rpow_inv_natCast_pow (integral_nonneg fun x => by positivity) hm

private lemma cube_estimate (hf : MemLp f 2 μ) {B : ℝ} (hb : ∀ x, ‖f x‖ ≤ B) :
    lpNorm f 3 μ ^ 3 ≤ B * lpNorm f 2 μ ^ 2 := by
  have hi := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  have h₂ : lpNorm f 2 μ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
    simpa using lp_power hf.aestronglyMeasurable (m := 2) (by decide)
  have h₃ : lpNorm f 3 μ ^ 3 = ∫ x, ‖f x‖ ^ 3 ∂μ := by
    simpa using lp_power hf.aestronglyMeasurable (m := 3) (by decide)
  rw [h₃, h₂, ← integral_const_mul]
  apply integral_mono_of_nonneg (Eventually.of_forall fun x => by positivity) (hi.const_mul B)
  filter_upwards with x
  rw [pow_succ']
  exact mul_le_mul_of_nonneg_right (hb x) (sq_nonneg _)

private lemma geometric_step {S : ℕ → α → ℝ} {A : ℝ} (ha : 0 ≤ A) (n : ℕ)
    (hu : MemLp f 2 μ) (hm : ∀ j, MemLp (S j) 2 μ)
    (hs : ∀ j x, ‖S j x‖ ≤ 512 ^ j * A)
    (he : ∀ j ≥ n, lpNorm (S j - f) 2 μ ≤ (1 / 64) ^ j * A) :
    lpNorm (S (n + 1) - S n) 3 μ ≤ 16 * (1 / 2) ^ n * A := by
  have hsup (x : α) : ‖(S (n + 1) - S n) x‖ ≤ 513 * 512 ^ n * A := by
    refine (norm_sub_le _ _).trans ((add_le_add (hs (n + 1) x) (hs n x)).trans ?_)
    rw [pow_succ]
    exact le_of_eq (by ring)
  have hdiff : lpNorm (S (n + 1) - S n) 2 μ ≤ 2 * (1 / 64) ^ n * A := by
    refine (lpNorm_sub_le_lpNorm_sub_add_lpNorm_sub (hm _) hu (by norm_num)).trans ?_
    rw [lpNorm_sub_comm f]
    refine (add_le_add (he (n + 1) (by omega)) (he n le_rfl)).trans ?_
    rw [pow_succ]
    linarith [show 0 ≤ (1 / 64 : ℝ) ^ n * A by positivity]
  apply le_of_pow_le_pow_left₀ (n := 3) (by decide) (by positivity)
  refine (cube_estimate ((hm _).sub (hm _)) hsup).trans ?_
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ lpNorm_nonneg hdiff 2)
    (by positivity : 0 ≤ 513 * (512 : ℝ) ^ n * A)).trans ?_
  calc
    _ = 2052 * (512 * (1 / 64) ^ 2 : ℝ) ^ n * A ^ 3 := by
      rw [mul_pow (512 : ℝ), ← pow_mul (1 / 64 : ℝ) 2 n, Nat.mul_comm 2 n, pow_mul]
      ring
    _ ≤ 4096 * ((1 / 2) ^ 3 : ℝ) ^ n * A ^ 3 := by
      norm_num
      gcongr
      norm_num
    _ = _ := by rw [← pow_mul (1 / 2 : ℝ) 3 n, Nat.mul_comm 3 n, pow_mul]; ring

private lemma geometric_bound [IsFiniteMeasure μ] {S : ℕ → α → ℝ} {B D : ℝ}
    (hb : 0 ≤ B) (hd : 0 ≤ D) (k : ℕ) (hu : MemLp f 2 μ)
    (hm : ∀ j, AEStronglyMeasurable (S j) μ) (hs : ∀ j x, ‖S j x‖ ≤ 512 ^ j * B)
    (he : ∀ j ≥ k, lpNorm (S j - f) 2 μ ≤ (1 / 64) ^ j * D) :
    lpNorm f 3 μ ≤ lpNorm (fun _ => (1 : ℝ)) 3 μ * 512 ^ k * B +
      32 * (1 / 2) ^ k * (B + D) := by
  have hm₂ (n : ℕ) : MemLp (S n) 2 μ :=
    MemLp.of_bound (hm n) _ (Eventually.of_forall (hs n))
  have hm₃ (n : ℕ) : MemLp (S n) 3 μ :=
    MemLp.of_bound (hm n) _ (Eventually.of_forall (hs n))
  let b := lpNorm (fun _ => (1 : ℝ)) 3 μ * 512 ^ k * B
  have h₀ : lpNorm (S k) 3 μ ≤ b := by
    have hm' : MemLp ((512 ^ k * B) • (fun _ : α => (1 : ℝ))) 3 μ :=
      (memLp_const _).const_smul _
    refine (lpNorm_mono_real hm' (fun x => by simpa using hs k x)).trans ?_
    rw [lpNorm_const_smul, coe_nnNorm, Real.norm_of_nonneg (by positivity)]
    exact le_of_eq (by unfold b; ring)
  let a (n : ℕ) := 32 * (1 / 2 : ℝ) ^ n * (B + D)
  have ha (n : ℕ) (hn : k ≤ n) : lpNorm (S n) 3 μ + a n ≤ b + a k := by
    induction n, hn using Nat.le_induction with
    | base => exact add_le_add_left h₀ _
    | succ n hn ih =>
      have hdif := geometric_step (S := S) (add_nonneg hb hd) n hu hm₂
        (fun j x => (hs j x).trans (by gcongr; linarith))
        (fun j hj => (he j (hn.trans hj)).trans (by gcongr; linarith))
      have htri := lpNorm_le_lpNorm_add_lpNorm_sub' (f := S (n + 1)) (hm₃ n) (by norm_num)
      unfold a at ih ⊢
      rw [pow_succ]
      linarith
  have ht : Tendsto (fun n => lpNorm (S n - f) 2 μ) atTop (𝓝 0) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (show (0 : ℝ) ≤ 1 / 64 by norm_num)
      (by norm_num)).mul_const D
    rw [zero_mul] at h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
      (Eventually.of_forall fun _ => lpNorm_nonneg) (eventually_atTop.2 ⟨k, he⟩)
  have ht' := ENNReal.tendsto_ofReal ht
  simp only [ofReal_lpNorm ((hm₂ _).sub hu), ENNReal.ofReal_zero] at ht'
  have hlim := tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ENNReal) ≠ 0) ht'
  have hb' : eLpNorm f 3 μ ≤ ENNReal.ofReal (b + a k) := by
    refine eLpNorm_le_of_tendstoInMeasure ?_ hlim hm
    filter_upwards [eventually_ge_atTop k] with n hn
    rw [← ofReal_lpNorm (hm₃ n)]
    exact ENNReal.ofReal_le_ofReal ((le_add_of_nonneg_right
      (by unfold a; positivity : 0 ≤ a n)).trans (ha n hn))
  have hnn : 0 ≤ b + a k := by
    have : 0 ≤ lpNorm (fun _ => (1 : ℝ)) 3 μ := lpNorm_nonneg
    unfold b a
    positivity
  simpa only [ENNReal.toReal_ofReal hnn, toReal_eLpNorm] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top hb'

end Geometric

local notation "ν" => volume.restrict Ω

private def PatchBound (Ω U : Set X) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ u : X → ℝ, IsTestFunction u →
    lpNorm u 3 (volume.restrict (Ω ∩ U)) ≤ ε * lpNorm (gradient u) 2 (volume.restrict Ω) +
      C * lpNorm u 2 (volume.restrict Ω)

set_option maxHeartbeats 800000 in
-- Specializing the smoothing estimates to the restricted measure and scaled kernel is costly.
private lemma patch_bound [IsFiniteMeasure ν] {ρ : X → ℝ} (hΩ : IsC2Domain Ω ρ)
    (hN : N ≤ 3) {x : X} (hx : x ∈ closure Ω) : ∃ U ∈ 𝓝 x, PatchBound Ω U := by
  have ho : IsOpen Ω := by
    rw [hΩ.2.2.2.1]
    exact isOpen_lt hΩ.2.2.1.continuous continuous_const
  obtain ⟨V, hv, K, hk, hn, hm, d, hd, hs⟩ := inward_kernel hΩ hx
  obtain ⟨U, huV, hU, hxu⟩ := mem_nhds_iff.mp hv
  have : IsFiniteMeasure (volume.restrict (Ω ∩ U)) := by
    rw [inter_comm, ← Measure.restrict_restrict hU.measurableSet]
    infer_instance
  obtain ⟨M, hM⟩ := hk.2.isCompact.exists_bound_of_continuousOn hk.1.continuous.continuousOn
  obtain ⟨C, hC⟩ := hk.2.isCompact.exists_bound_of_continuousOn continuousOn_id
  let A := |M| + |C| + 1
  have ha : 0 < A := by unfold A; positivity
  have hK (w : X) : K w ≤ A ^ 2 := by
    by_cases hw : w ∈ tsupport K
    · have hw' := (le_abs_self _).trans (hM w hw)
      exact (hw'.trans (le_abs_self M)).trans (by
        have h : 1 ≤ A := by unfold A; linarith [abs_nonneg M, abs_nonneg C]
        exact (show |M| ≤ A by unfold A; linarith [abs_nonneg C]).trans (by nlinarith))
    · rw [image_eq_zero_of_notMem_tsupport hw]
      positivity
  have hw (w : X) (h : w ∈ tsupport K) : ‖w‖ ≤ A := by
    refine (hC w h).trans ?_
    unfold A
    linarith [le_abs_self C, abs_nonneg M]
  let t (j : ℕ) := (1 / 64 : ℝ) ^ j
  have ht (j) : 0 < t j := by unfold t; positivity
  refine ⟨U, hU.mem_nhds hxu, fun ε hε => ?_⟩
  have h₁ : Tendsto t atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have h₂ := ((tendsto_pow_atTop_nhds_zero_of_lt_one (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (by norm_num)).const_mul 32).mul_const A
  rw [mul_zero, zero_mul] at h₂
  obtain ⟨k, hk'⟩ := eventually_atTop.1 ((h₁.eventually (gt_mem_nhds hd)).and
    (h₂.eventually (gt_mem_nhds hε)))
  let μ := volume.restrict (Ω ∩ U)
  let m := lpNorm (fun _ : X => (1 : ℝ)) 3 μ
  have hm₀ : 0 ≤ m := lpNorm_nonneg
  refine ⟨m * 512 ^ k * A + ε, by positivity, fun u hu => ?_⟩
  let S (j : ℕ) (x : X) := ∫ y, scaled K (t j) y • Ω.indicator u (x - y)
  have hi : Integrable u ν := (hu.1.continuous.integrable_of_hasCompactSupport hu.2).restrict
  have hι : Integrable (Ω.indicator u) := (integrable_indicator_iff ho.measurableSet).mpr hi
  have hp : MemLp u 2 ν := hu.1.continuous.memLp_of_hasCompactSupport hu.2
  have hS (j : ℕ) : AEStronglyMeasurable (S j) μ := by
    have h := (scaled_test hk hn hm (ht j)).1
    have hi' : Integrable (scaled K (t j)) := h.1.continuous.integrable_of_hasCompactSupport h.2
    have hprod := hi'.convolution_integrand (ContinuousLinearMap.lsmul ℝ ℝ) hι
    exact hprod.integral_prod_left.aestronglyMeasurable.mono_measure Measure.restrict_le_self
  have hG : Continuous (gradient u) :=
    (InnerProductSpace.toDual ℝ X).symm.continuous.comp (hu.1.continuous_fderiv (by simp))
  have hB : 0 ≤ lpNorm u 2 ν := lpNorm_nonneg
  have hD : 0 ≤ lpNorm (gradient u) 2 ν := lpNorm_nonneg
  have hsup (j : ℕ) (x : X) : ‖S j x‖ ≤ 512 ^ j * (A * lpNorm u 2 ν) := by
    have hsc : (t j ^ N)⁻¹ ≤ ((512 : ℝ) ^ j) ^ 2 := by
      calc
        _ ≤ (t j ^ 3)⁻¹ := (inv_le_inv₀ (pow_pos (ht j) _) (pow_pos (ht j) _)).mpr
          (pow_le_pow_of_le_one (ht j).le (pow_le_one₀ (by norm_num) (by norm_num)) hN)
        _ = _ := by
          unfold t
          rw [← pow_mul, Nat.mul_comm j 3, pow_mul, ← inv_pow, ← pow_mul (512 : ℝ),
            Nat.mul_comm j 2, pow_mul]
          norm_num
    apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
    refine (scaled_average_bound ho hk hn hm hK hp hi x (ht j)).trans ?_
    have hv : lpNorm u 2 ν ^ 2 = ∫ y in Ω, ‖u y‖ ^ 2 := by
      simpa using lp_power hp.aestronglyMeasurable (m := 2) (by decide)
    rw [← hv, mul_pow, mul_pow, ← mul_assoc]
    gcongr
  have hrate (j : ℕ) (hj : k ≤ j) : lpNorm (S j - u) 2 μ ≤ t j * (A * lpNorm (gradient u) 2 ν) := by
    apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by have := ht j; positivity)
    have he : lpNorm (S j - u) 2 μ ^ 2 = ∫ x in Ω ∩ U, ‖S j x - u x‖ ^ 2 := by
      simpa using lp_power (μ := μ) ((hS j).sub hu.1.continuous.aestronglyMeasurable)
        (m := 2) (by decide)
    have hg : lpNorm (gradient u) 2 ν ^ 2 = ∫ y in Ω, ‖gradient u y‖ ^ 2 := by
      simpa using lp_power (μ := ν) hG.aestronglyMeasurable (m := 2) (by decide)
    rw [he, ← mul_assoc, mul_pow, hg]
    exact smooth_average_rate ho hΩ.2.1 hU hu hk hn hm (ht j) hw fun y hy w hw' s h =>
      hs y ⟨hy.1, huV hy.2⟩ w hw' s ⟨h.1, h.2.trans (hk' j hj).1.le⟩
  have hu' : MemLp u 2 μ := hu.1.continuous.memLp_of_hasCompactSupport hu.2
  refine (geometric_bound (mul_nonneg ha.le hB) (mul_nonneg ha.le hD) k hu'
    hS hsup hrate).trans ?_
  have he := mul_le_mul_of_nonneg_right (hk' k le_rfl).2.le (add_nonneg hB hD)
  change m * 512 ^ k * _ + _ ≤ _
  linarith

private lemma smooth_bound [IsFiniteMeasure ν] {ρ : X → ℝ} (hΩ : IsC2Domain Ω ρ)
    (hN : N ≤ 3) : PatchBound Ω Ω := by
  have hmono {V W : Set X} (h : V ⊆ W) (hw : PatchBound Ω W) : PatchBound Ω V := by
    intro ε hε
    obtain ⟨C, hc, hC⟩ := hw ε hε
    refine ⟨C, hc, fun u hu => le_trans ?_ (hC u hu)⟩
    have hm : MemLp u 3 (volume.restrict (Ω ∩ W)) :=
      hu.1.continuous.memLp_of_hasCompactSupport hu.2
    exact ENNReal.toReal_mono hm.eLpNorm_ne_top (eLpNorm_mono_measure u
      (Measure.restrict_mono_set _ (inter_subset_inter_right Ω h)))
  apply hmono subset_closure
  apply hΩ.2.1.isCompact_closure.induction_on (p := PatchBound Ω)
  · intro ε hε
    refine ⟨0, le_rfl, fun u _ => ?_⟩
    simpa [lpNorm] using mul_nonneg hε.le (lpNorm_nonneg (f := gradient u) (p := 2) (μ := ν))
  · exact fun _ _ => hmono
  · intro V W hv hw ε hε
    obtain ⟨B, hb, hB⟩ := hv (ε / 2) (half_pos hε)
    obtain ⟨C, hc, hC⟩ := hw (ε / 2) (half_pos hε)
    refine ⟨B + C, add_nonneg hb hc, fun u hu => ?_⟩
    rw [inter_union_distrib_left]
    let norm (s : Set X) := lpNorm u 3 (volume.restrict s)
    have hn (s : Set X) : 0 ≤ norm s := lpNorm_nonneg
    have hcube (s : Set X) : norm s ^ 3 = ∫ x in s, ‖u x‖ ^ 3 := by
      simpa [norm] using lp_power (μ := volume.restrict s) hu.1.continuous.aestronglyMeasurable
        (m := 3) (by decide)
    have hi (s : Set X) : IntegrableOn (fun x => ‖u x‖ ^ 3) s := by
      have hm : MemLp u (↑(3 : ℕ)) (volume.restrict s) :=
        hu.1.continuous.memLp_of_hasCompactSupport hu.2
      exact hm.integrable_norm_pow (by decide)
    let s := Ω ∩ V
    let t := Ω ∩ W
    have hst : norm (s ∪ t) ≤ norm s + norm t := by
      apply le_of_pow_le_pow_left₀ (n := 3) (by decide) (add_nonneg (hn _) (hn _))
      rw [hcube]
      refine (integral_mono_measure (Measure.restrict_union_le s t)
        (Eventually.of_forall fun x => by change 0 ≤ ‖u x‖ ^ 3; positivity)
        (Integrable.add_measure (hi s) (hi t))).trans ?_
      rw [integral_add_measure (hi s) (hi t), ← hcube, ← hcube]
      nlinarith [mul_nonneg (sq_nonneg (norm s)) (hn t), mul_nonneg (hn s) (sq_nonneg (norm t))]
    exact hst.trans ((add_le_add (hB u hu) (hC u hu)).trans (le_of_eq (by ring)))
  · intro x hx
    obtain ⟨U, hu, h⟩ := patch_bound hΩ hN hx
    exact ⟨U, mem_nhdsWithin_of_mem_nhds hu, h⟩

set_option maxHeartbeats 600000 in
-- Comparing both graph projections to the smooth representatives needs extra reductions.
/-- On a bounded domain given by a regular `C²` defining function in dimension at most
three, every element of the weak-gradient graph has an `L³` value. Its `L³` norm is
bounded by any positive multiple of the gradient's `L²` norm plus a fixed multiple of
the value's `L²` norm, uniform over the graph for that choice of multiplier. -/
public theorem energy_interpolation [IsFiniteMeasure ν] {ρ : X → ℝ} (hΩ : IsC2Domain Ω ρ)
    (hN : N ≤ 3) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p : energySpace Ω, MemLp (value Ω p) 3 ν ∧
      lpNorm (value Ω p) 3 ν ≤ ε * ‖slope Ω p‖ + C * ‖value Ω p‖ := by
  obtain ⟨C, hc, h⟩ := smooth_bound hΩ hN ε hε
  rw [inter_self] at h
  refine ⟨C, hc, fun p => ?_⟩
  let good := {q : energySpace Ω | ∃ ψ : X → ℝ, IsTestFunction ψ ∧
    (value Ω q : X → ℝ) =ᵐ[ν] ψ ∧ (slope Ω q : X → X) =ᵐ[ν] gradient ψ}
  have hp : p ∈ closure good := by
    rw [Metric.mem_closure_iff]
    intro δ hδ
    obtain ⟨ψ, q, ht, he, hd, hq⟩ := smooth_dense hΩ p δ hδ
    exact ⟨q, ⟨ψ, ht, he, hd⟩, by rwa [dist_comm, dist_eq_norm]⟩
  obtain ⟨q, hq, hlim⟩ := mem_closure_iff_seq_limit.mp hp
  have hi := ((value Ω).continuous.tendsto p).comp hlim
  have hd := ((slope Ω).continuous.tendsto p).comp hlim
  have ht := (hi.norm.const_mul C)
  have hbound : eLpNorm (value Ω p) 3 ν ≤
      ENNReal.ofReal (ε * ‖slope Ω p‖ + C * ‖value Ω p‖) := by
    apply le_of_forall_gt_imp_ge_of_dense
    intro b hb
    refine eLpNorm_le_of_tendstoInMeasure ?_ (tendstoInMeasure_of_tendsto_Lp hi)
      (fun n => (Lp.memLp _).aestronglyMeasurable)
    have ht' := (ENNReal.continuous_ofReal.tendsto _).comp ((hd.norm.const_mul ε).add ht)
    filter_upwards [ht'.eventually (gt_mem_nhds hb)] with n hn
    obtain ⟨ψ, hψ, he, hg⟩ := hq n
    apply le_trans _ hn.le
    have hm : MemLp ψ 3 ν := hψ.1.continuous.memLp_of_hasCompactSupport hψ.2
    simp only [Function.comp_apply]
    rw [eLpNorm_congr_ae he, ← ofReal_lpNorm hm]
    apply ENNReal.ofReal_le_ofReal
    change lpNorm ψ 3 ν ≤ ε * ‖slope Ω (q n)‖ + C * ‖value Ω (q n)‖
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hg, eLpNorm_congr_ae he]
    exact h ψ hψ
  have hm : MemLp (value Ω p) 3 ν := hbound.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hm, ?_⟩
  simpa only [ENNReal.toReal_ofReal (show 0 ≤ ε * ‖slope Ω p‖ + C * ‖value Ω p‖ by positivity),
    toReal_eLpNorm] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound

end

end Domains.Biology.CancerGenomics.NonlocalTherapyAdjoint
