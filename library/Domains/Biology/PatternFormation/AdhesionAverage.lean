/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PatternFormation.KineticAdhesion
public import MathlibExt.Analysis.PDE.PoissonDirichlet
import MathlibExt.Topology.Connected.Frontier
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Adhesion velocity and the weak gradient

Move translations onto a smooth test function before applying the fundamental theorem
of calculus. This gives an increment identity for each displacement without taking
pointwise derivatives of a Sobolev function.
-/

open MeasureTheory Set Metric Filter
open scoped RealInnerProductSpace ContDiff
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn IsWeakPartialDerivOn)

namespace KineticAdhesion

variable {d : ℕ} {Ω U : Set (E d)} {u : E d → ℝ} {w : E d → E d} {r : ℝ}

local notation "I" => Ioc (0 : ℝ) 1
local notation "σ" => volume.restrict I

private lemma integrable_shift {α V : Type*} [MeasurableSpace α] [NormedAddCommGroup V]
    {μ : Measure α} [IsFiniteMeasure μ] {f : E d → V} (hf : Integrable f)
    {a : α → E d} (ha : Measurable a) :
    Integrable (fun p : α × E d => f (p.2 + a p.1)) (μ.prod volume) := by
  have h : MeasurePreserving (fun p : α × E d => (p.1, p.2 + a p.1))
      (μ.prod volume) (μ.prod volume) :=
    (MeasurePreserving.id μ).skew_product (g := fun s x => x + a s)
      (measurable_snd.add (ha.comp measurable_fst))
      (.of_forall fun s => (measurePreserving_add_right volume (a s)).map_eq)
  exact h.integrable_comp_of_integrable (hf.comp_snd μ)

private lemma weak_direction (ho : IsOpen Ω) (hu : IntegrableOn u Ω) (hw : IntegrableOn w Ω)
    (hgrad : ∀ i, IsWeakPartialDerivOn Ω i u fun x => w x i)
    {ψ : E d → ℝ} (hψ : IsTestFunctionOn Ω ψ) (z : E d) :
    (∫ x, Ω.indicator u x * fderiv ℝ ψ x z) = -∫ x, ⟪z, Ω.indicator w x⟫ * ψ x := by
  let e (i : Fin d) : E d := EuclideanSpace.single i 1
  have hz : ∑ i, z i • e i = z := by
    simpa [e, EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr] using
      (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr z
  have lhs (i : Fin d) : Integrable (fun x => Ω.indicator u x * fderiv ℝ ψ x (e i)) := by
    have h := (hψ.1.continuous_fderiv (by simp)).clm_apply (continuous_const (y := e i))
    obtain ⟨_, hb⟩ := (hψ.2.1.fderiv_apply ℝ (e i)).exists_bound_of_continuous h
    exact (hu.integrable_indicator ho.measurableSet).mul_bdd h.aestronglyMeasurable (.of_forall hb)
  obtain ⟨_, hb⟩ := hψ.2.1.exists_bound_of_continuous hψ.1.continuous
  have rhs (i : Fin d) : Integrable (fun x => ⟪e i, Ω.indicator w x⟫ * ψ x) :=
    ((hw.integrable_indicator ho.measurableSet).const_inner (𝕜 := ℝ) (e i)).mul_bdd
      hψ.1.continuous.aestronglyMeasurable (.of_forall hb)
  have heq (i : Fin d) : (∫ x, Ω.indicator u x * fderiv ℝ ψ x (e i)) =
      -∫ x, ⟪e i, Ω.indicator w x⟫ * ψ x := by
    have h := hgrad i ψ hψ
    rw [← integral_indicator ho.measurableSet, ← integral_indicator ho.measurableSet] at h
    convert h using 2
    · funext x
      by_cases hx : x ∈ Ω <;> simp [hx, partialDeriv, e]
    · congr 1
      funext x
      by_cases hx : x ∈ Ω <;> simp [hx, e, EuclideanSpace.inner_single_left]
  calc
    _ = ∫ x, ∑ i, z i * (Ω.indicator u x * fderiv ℝ ψ x (e i)) := by
      congr 1
      funext x
      conv_lhs => rw [← hz]
      simp [Finset.mul_sum, mul_left_comm]
    _ = -∫ x, ∑ i, z i * (⟪e i, Ω.indicator w x⟫ * ψ x) := by
      rw [integral_finsetSum _ (fun i _ => (lhs i).const_mul (z i)),
        integral_finsetSum _ (fun i _ => (rhs i).const_mul (z i))]
      simp only [integral_const_mul, heq, mul_neg, Finset.sum_neg_distrib]
    _ = _ := by
      congr 2
      funext x
      conv_rhs => rw [← hz]
      simp [sum_inner, real_inner_smul_left, Finset.sum_mul, mul_assoc]

private lemma translated_test {ψ : E d → ℝ} (hψ : IsTestFunctionOn U ψ) {v : E d}
    (h : ∀ x ∈ U, x + v ∈ Ω) : IsTestFunctionOn Ω (fun x => ψ (x - v)) := by
  refine ⟨hψ.1.comp (contDiff_id.sub contDiff_const),
    hψ.2.1.comp_homeomorph (Homeomorph.subRight v), ?_⟩
  intro x hx
  have hx' : x - v ∈ tsupport ψ := tsupport_comp_subset_preimage ψ
    (continuous_id.sub continuous_const) hx
  simpa using h _ (hψ.2.2 hx')

private lemma test_increment {ψ : E d → ℝ} (hψ : IsTestFunctionOn U ψ) (x z : E d) :
    (∫ s in I, fderiv ℝ ψ (x - s • z) z) = ψ x - ψ (x - z) := by
  have hd (t : ℝ) : HasDerivAt (fun s : ℝ => ψ (x - s • z))
      (-(fderiv ℝ ψ (x - t • z) z)) t := by
    have h : HasDerivAt (fun s : ℝ => x - s • z) (-z) t := by
      simpa using! (hasDerivAt_const t x).sub ((hasDerivAt_id' t).smul_const z)
    simpa [Function.comp_def] using
      ((hψ.1.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t h)
  have hc : Continuous fun s : ℝ => -(fderiv ℝ ψ (x - s • z) z) :=
    (((hψ.1.continuous_fderiv (by simp)).comp (by fun_prop :
      Continuous fun s : ℝ => x - s • z)).clm_apply continuous_const).neg
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    (hc.intervalIntegrable 0 1)
  rw [intervalIntegral.integral_of_le zero_le_one, integral_neg] at h
  simpa using congrArg Neg.neg h

private lemma segment_ae (ho : IsOpen Ω) (hU : IsOpen U) (hu : IntegrableOn u Ω)
    (hw : IntegrableOn w Ω) (hgrad : ∀ i, IsWeakPartialDerivOn Ω i u fun x => w x i)
    {z : E d} (hz : ∀ s ∈ I, ∀ x ∈ U, x + s • z ∈ Ω) :
    ∀ᵐ x, x ∈ U → Ω.indicator u (x + z) - Ω.indicator u x =
      ∫ s in I, ⟪z, Ω.indicator w (x + s • z)⟫ := by
  let f := Ω.indicator u
  let g := fun x => ⟪z, Ω.indicator w x⟫
  have hf : Integrable f := hu.integrable_indicator ho.measurableSet
  have hg : Integrable g := (hw.integrable_indicator ho.measurableSet).const_inner z
  have hi := integrable_shift (μ := σ) hg (a := fun s : ℝ => s • z) (by fun_prop)
  have hfz : Integrable (fun x => f (x + z)) :=
    (measurePreserving_add_right volume z).integrable_comp_of_integrable hf
  have hdiff : Integrable (fun x => f (x + z) - f x - ∫ s in I, g (x + s • z)) :=
    (hfz.sub hf).sub hi.integral_prod_right
  suffices h : ∀ᵐ x, x ∈ U → f (x + z) - f x - (∫ s in I, g (x + s • z)) = 0 by
    filter_upwards [h] with x hx using fun h => sub_eq_zero.mp (hx h)
  apply hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (hdiff.locallyIntegrable.locallyIntegrableOn U)
  intro ψ hψ hc hs
  have ht : IsTestFunctionOn U ψ := ⟨hψ, hc, hs⟩
  obtain ⟨A, hA⟩ := hc.exists_bound_of_continuous hψ.continuous
  have hψx : AEStronglyMeasurable ψ volume := hψ.continuous.aestronglyMeasurable
  have hψb : ∀ᵐ x, ‖ψ x‖ ≤ A := .of_forall hA
  have hd : Continuous (fun x => fderiv ℝ ψ x z) :=
    (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
  obtain ⟨B, hB⟩ := (hc.fderiv_apply ℝ z).exists_bound_of_continuous hd
  have hD : Integrable (fun p : ℝ × E d => f p.2 * fderiv ℝ ψ (p.2 - p.1 • z) z)
      ((σ).prod volume) :=
    (hf.comp_snd σ).mul_bdd (hd.comp (by fun_prop :
      Continuous fun p : ℝ × E d => p.2 - p.1 • z)).aestronglyMeasurable
        (.of_forall fun p => hB _)
  have hG : Integrable (fun p : ℝ × E d => g (p.2 + p.1 • z) * ψ p.2) ((σ).prod volume) :=
    hi.mul_bdd (hψ.continuous.comp continuous_snd).aestronglyMeasurable (.of_forall fun p => hA _)
  have hEq : (∫ s in I, ∫ x, f x * fderiv ℝ ψ (x - s • z) z) =
      -(∫ s in I, ∫ x, g (x + s • z) * ψ x) := by
    rw [← integral_neg]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs'
    let φ := fun x => ψ (x - s • z)
    have hφ : ∀ x, fderiv ℝ φ x = fderiv ℝ ψ (x - s • z) := fun x =>
      ((hψ.differentiable (by simp) (x - s • z)).hasFDerivAt.comp x
        ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const (s • z))).fderiv
    have h := weak_direction ho hu hw hgrad (translated_test ht (hz s hs')) z
    change (∫ x, f x * fderiv ℝ φ x z) = -(∫ x, g x * φ x) at h
    simp_rw [hφ] at h
    rw [h, ← integral_add_right_eq_self (fun x => g x * φ x) (s • z)]
    simp [φ]
  rw [integral_integral_swap (f := fun s x => f x * fderiv ℝ ψ (x - s • z) z) hD,
    integral_integral_swap (f := fun s x => g (x + s • z) * ψ x) hG] at hEq
  simp_rw [integral_const_mul, test_increment ht, integral_mul_const] at hEq
  have hshift : (∫ x, f x * ψ (x - z)) = ∫ x, f (x + z) * ψ x := by
    rw [← integral_add_right_eq_self (fun x => f x * ψ (x - z)) z]
    simp
  simp_rw [mul_sub] at hEq
  have him : Integrable (fun x => f x * ψ (x - z)) := hf.mul_bdd
    (hψ.continuous.comp (continuous_id.sub (continuous_const (y := z)))).aestronglyMeasurable
    (.of_forall fun x => hA _)
  rw [integral_sub (hf.mul_bdd hψx hψb) him, hshift] at hEq
  simp only [smul_eq_mul, mul_comm (ψ _), sub_mul]
  have hpair : Integrable (fun x => f (x + z) * ψ x - f x * ψ x) :=
    (hfz.mul_bdd hψx hψb).sub (hf.mul_bdd hψx hψb)
  rw [integral_sub hpair (hi.integral_prod_right.mul_bdd hψx hψb),
    integral_sub (hfz.mul_bdd hψx hψb) (hf.mul_bdd hψx hψb), sub_eq_zero]
  simpa only [neg_sub, neg_neg] using congrArg Neg.neg hEq

-- The exceptional set for a fixed displacement may depend on that displacement.
private lemma swap_ae {μ : Measure (E d)} [SFinite μ] (hU : MeasurableSet U)
    {g : E d × E d → ℝ} (hg : AEMeasurable g (μ.prod volume))
    (h : ∀ᵐ z ∂μ, ∀ᵐ x, x ∈ U → g (z, x) = 0) :
    ∀ᵐ x, x ∈ U → ∀ᵐ z ∂μ, g (z, x) = 0 := by
  have he : ∀ᵐ z ∂μ, ∀ᵐ x, g (z, x) = hg.mk g (z, x) :=
    Measure.ae_ae_of_ae_prod hg.ae_eq_mk
  have he' : ∀ᵐ x, ∀ᵐ z ∂μ, g (z, x) = hg.mk g (z, x) :=
    Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hg.ae_eq_mk)
  have hm : MeasurableSet {p : E d × E d | p.2 ∈ U → hg.mk g p = 0} :=
    (measurable_snd hU).imp (measurableSet_eq_fun hg.measurable_mk measurable_const)
  have hs : ∀ᵐ x, ∀ᵐ z ∂μ, x ∈ U → hg.mk g (z, x) = 0 := by
    apply (Measure.ae_ae_comm (p := fun z x => x ∈ U → hg.mk g (z, x) = 0) hm).mp
    filter_upwards [he, h] with z hez hz
    filter_upwards [hez, hz] with x hex hx using fun h => hex.symm.trans (hx h)
  filter_upwards [he', hs] with x hex hx
  intro hu
  filter_upwards [hex, hx] with z hez hz using hez.trans (hz hu)

private lemma increments (ho : IsOpen Ω) (hU : IsOpen U) (hu : IntegrableOn u Ω)
    (hw : IntegrableOn w Ω) (hgrad : ∀ i, IsWeakPartialDerivOn Ω i u fun x => w x i)
    (hball : ∀ x ∈ U, ball x r ⊆ Ω) :
    ∀ᵐ x, x ∈ U → ∀ᵐ z ∂volume.restrict (ball (0 : E d) r),
      Ω.indicator u (x + z) - Ω.indicator u x = ∫ s in I, ⟪z, Ω.indicator w (x + s • z)⟫ := by
  let μ := volume.restrict (ball (0 : E d) r)
  have : IsFiniteMeasure μ := ⟨by simp [μ, measure_ball_lt_top]⟩
  let g := fun p : E d × E d => Ω.indicator u (p.2 + p.1) - Ω.indicator u p.2 -
    ∫ s in I, ⟪p.1, Ω.indicator w (p.2 + s • p.1)⟫
  have hq : QuasiMeasurePreserving (fun p : (E d × E d) × ℝ => p.1.2 + p.2 • p.1.1)
      ((μ.prod volume).prod σ) volume := by
    apply QuasiMeasurePreserving.prod_of_left (by fun_prop)
    apply Eventually.of_forall
    intro s
    apply QuasiMeasurePreserving.prod_of_right (by fun_prop)
    exact .of_forall fun z => (measurePreserving_add_right volume (s • z)).quasiMeasurePreserving
  have hf := hu.integrable_indicator ho.measurableSet
  have hg : AEMeasurable g (μ.prod volume) := by
    have hi := (hw.integrable_indicator ho.measurableSet).aestronglyMeasurable
      |>.comp_quasiMeasurePreserving hq
    have hj := ((measurable_fst.comp measurable_fst).aestronglyMeasurable.inner (𝕜 := ℝ) hi)
    exact (((integrable_shift (μ := μ) hf measurable_id).aestronglyMeasurable.sub
      (hf.comp_snd μ).aestronglyMeasurable).sub hj.integral_prod_right').aemeasurable
  suffices h : ∀ᵐ x, x ∈ U → ∀ᵐ z ∂μ, g (z, x) = 0 by
    simpa only [g, sub_eq_zero] using h
  apply swap_ae hU.measurableSet hg
  filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
  simp only [g, sub_eq_zero]
  apply segment_ae ho hU hu hw hgrad
  intro s hs x hx
  apply hball x hx
  rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hs.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans_lt (by simpa using hz)

/-- For a radius `r > 0` and radial profile `F`, the averaging operator `Tᵣ` integrates
`⟪z, w (x + s • z)⟫` times the force in the direction of `z` over `0 < s ≤ 1` and the
sensing ball, then divides by `r` times the ball volume. The direction at zero is zero.
For a field defined on a domain, supply its zero extension.

Source: M. Eckardt, K. J. Painter, C. Surulescu, A. Zhigun, "Nonlocal and local models
for taxis in cell migration: a rigorous limit procedure", J. Math. Biol. 81 (2020),
Section 1, Eq. (1.2) (adhesion velocity), Section 3, Lemma 3.1 and Example 3.3,
<https://doi.org/10.1007/s00285-020-01536-4>, PMCID PMC7716906 (not read; unverified) -/
@[expose] public noncomputable def adhesionAverage (r : ℝ) (F : ℝ → ℝ) (w : E d → E d)
    (x : E d) : E d :=
  (r * volume.real (ball (0 : E d) r))⁻¹ •
    ∫ s in I, ∫ z in ball (0 : E d) r, ⟪z, w (x + s • z)⟫ • (F ‖z‖ • (‖z‖⁻¹ • z))

private lemma kernel_bound {F : ℝ → ℝ} (hF : ContinuousOn F (Icc 0 r)) :
    let k := fun z : E d => F ‖z‖ • (‖z‖⁻¹ • z)
    AEStronglyMeasurable k (volume.restrict (ball 0 r)) ∧
      ∃ C, ∀ᵐ z ∂volume.restrict (ball 0 r), ‖k z‖ ≤ C := by
  intro k
  have hn : MapsTo (fun z : E d => ‖z‖) (ball 0 r) (Icc 0 r) := fun z hz =>
    ⟨norm_nonneg _, (mem_ball_zero_iff.mp hz).le⟩
  refine ⟨((hF.comp continuous_norm.continuousOn hn).aestronglyMeasurable
    measurableSet_ball).smul (by fun_prop), ?_⟩
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hF
  refine ⟨C, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
  have hb : ‖‖z‖⁻¹ • z‖ ≤ 1 := by
    by_cases h : z = 0
    · simp [h]
    · simp [norm_smul, norm_ne_zero_iff.mpr h]
  unfold k
  rw [norm_smul]
  exact (mul_le_of_le_one_right (norm_nonneg _) hb).trans (hC _ (hn hz))

private lemma kernel_zero (F : ℝ → ℝ) :
    (∫ z in ball (0 : E d) r, F ‖z‖ • (‖z‖⁻¹ • z)) = 0 := by
  let f := (ball (0 : E d) r).indicator (fun z => F ‖z‖ • (‖z‖⁻¹ • z))
  have h (z) : f (-z) = -f z := by
    by_cases hz : ‖z‖ < r <;> simp [f, hz]
  rw [← integral_indicator measurableSet_ball]
  have he := integral_neg_eq_self f volume
  simp_rw [h, integral_neg] at he
  ext i
  simpa [neg_eq_self] using congrArg (fun v : E d => v i) he

private lemma integrable_average (hw : Integrable w) {k : E d → E d} {C : ℝ}
    (hk : AEStronglyMeasurable k (volume.restrict (ball 0 r)))
    (hb : ∀ᵐ z ∂volume.restrict (ball 0 r), ‖k z‖ ≤ C) :
    ∀ᵐ x, Integrable (fun p : E d × ℝ => ⟪p.1, w (x + p.2 • p.1)⟫ • k p.1)
      ((volume.restrict (ball 0 r)).prod σ) := by
  let μ := volume.restrict (ball (0 : E d) r)
  have : IsFiniteMeasure μ := ⟨by simp [μ, measure_ball_lt_top]⟩
  have hi := integrable_shift (μ := μ.prod σ) hw (a := fun p => p.2 • p.1) (by fun_prop)
  filter_upwards [hi.prod_left_ae] with x hx
  have hz : ∀ᵐ p ∂μ.prod σ, ‖p.1‖ ≤ r :=
    Measure.quasiMeasurePreserving_fst.ae ((ae_restrict_mem measurableSet_ball).mono
      fun _ hp => (mem_ball_zero_iff.mp hp).le)
  have hj : Integrable (fun p : E d × ℝ => ⟪p.1, w (x + p.2 • p.1)⟫) (μ.prod σ) := by
    apply (hx.norm.const_mul r).mono' (measurable_fst.aestronglyMeasurable.inner
      hx.aestronglyMeasurable)
    filter_upwards [hz] with p hp
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hp (norm_nonneg _))
  exact hj.smul_bdd C (hk.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst)
    (Measure.quasiMeasurePreserving_fst.ae hb)

/-- On an open domain `Ω`, let `u` and its weak gradient `w` be integrable. For a
positive sensing radius `r` and a radial force profile continuous on `[0,r]`, the
adhesion velocity of `u` equals `adhesionAverage` of `w` almost everywhere in `Ω` at
distance greater than `r` from the boundary. Both fields are extended by zero. This
requires neither a boundary condition nor positivity or normalization of the profile.

Source: M. Eckardt, K. J. Painter, C. Surulescu, A. Zhigun, "Nonlocal and local models
for taxis in cell migration: a rigorous limit procedure", J. Math. Biol. 81 (2020),
Section 1, Eq. (1.2) (adhesion velocity), Section 3, Lemma 3.1 and Example 3.3,
<https://doi.org/10.1007/s00285-020-01536-4>, PMCID PMC7716906 (not read; unverified) -/
public theorem adhesionVelocity_eq_average_gradient (ho : IsOpen Ω) (hr : 0 < r)
    {F : ℝ → ℝ} (hF : ContinuousOn F (Icc 0 r)) (hu : IntegrableOn u Ω) (hw : IntegrableOn w Ω)
    (hgrad : ∀ i, IsWeakPartialDerivOn Ω i u fun x => w x i) :
    adhesionVelocity r F (Ω.indicator u) =ᵐ[volume.restrict
      {x ∈ Ω | r < infDist x (frontier Ω)}] adhesionAverage r F (Ω.indicator w) := by
  let U := {x ∈ Ω | r < infDist x (frontier Ω)}
  have hU : IsOpen U := ho.inter (isOpen_lt continuous_const (continuous_infDist_pt _))
  have hball (x) (hx : x ∈ U) : ball x r ⊆ Ω := by
    intro y hy
    by_contra h
    obtain ⟨b, hb, hb'⟩ := (convex_ball x r).isPreconnected.inter_frontier_nonempty_of_inter_compl
      (A := Ω) ⟨x, mem_ball_self hr, hx.1⟩ ⟨y, hy, h⟩
    exact (not_lt_of_ge (infDist_le_dist_of_mem hb'))
      (lt_trans (by rwa [dist_comm] : dist x b < r) hx.2)
  let k := fun z : E d => F ‖z‖ • (‖z‖⁻¹ • z)
  let μ := volume.restrict (ball (0 : E d) r)
  have : IsFiniteMeasure μ := ⟨by simp [μ, measure_ball_lt_top]⟩
  obtain ⟨hk, C, hb⟩ := kernel_bound (d := d) hF
  rw [Filter.EventuallyEq, ae_restrict_iff' hU.measurableSet]
  filter_upwards [increments ho hU hu hw hgrad hball,
    integrable_average (hw.integrable_indicator ho.measurableSet) hk hb] with x hx hi
  intro hxu
  let f := Ω.indicator u
  have hf : Integrable (fun z => f (x + z)) μ :=
    ((measurePreserving_add_left volume x).integrable_comp_of_integrable
      (hu.integrable_indicator ho.measurableSet)).restrict
  have hconst : Integrable (fun _ => f x) μ := integrable_const _
  unfold adhesionVelocity adhesionAverage
  congr 1
  calc
    _ = ∫ z, (f (x + z) - f x) • k z ∂μ := by
      simp_rw [sub_smul]
      have ha : Integrable (fun z => f (x + z) • k z) μ := hf.smul_bdd C hk hb
      have hb' : Integrable (fun z => f x • k z) μ := hconst.smul_bdd C hk hb
      rw [integral_sub ha hb', integral_smul, show (∫ z, k z ∂μ) = 0 from kernel_zero F,
        smul_zero, sub_zero]
      simp only [k, f, μ, mul_smul]
    _ = ∫ z, (∫ s in I, ⟪z, Ω.indicator w (x + s • z)⟫ • k z) ∂μ := by
      apply integral_congr_ae
      filter_upwards [hx hxu] with z hz
      rw [integral_smul_const, ← hz]
    _ = _ := integral_integral_swap (f := fun z s => ⟪z, Ω.indicator w (x + s • z)⟫ • k z) hi

end KineticAdhesion
