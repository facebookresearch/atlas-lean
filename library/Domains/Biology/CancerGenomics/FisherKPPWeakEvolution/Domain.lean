/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.FisherKPPRadiotherapy
public import Domains.Biology.CancerGenomics.FisherKPPWeakEvolution.Product
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
import MathlibExt.MeasureTheory.Integral.YoungConvolution
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spatial energy space for the Fisher–KPP equation

We keep the function and all weak partial derivatives in one Hilbert space. The extra
coordinate `none` is the value and `some i` is the derivative in direction `i`.
-/

noncomputable section

namespace Domains.Biology.CancerGenomics.FisherKPPWeakEvolution

open MeasureTheory Filter Set Function Topology Metric
open scoped ContDiff ENNReal RealInnerProductSpace Manifold
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn IsWeakPartialDerivOn)
open Domains.Biology.CancerGenomics.FisherKPPRadiotherapy

variable {d : ℕ} {Ω : Set (E d)}

/-- The spatial `L²` space for the restricted Lebesgue measure on `Ω`. -/
public abbrev H (Ω : Set (E d)) := Lp ℝ 2 (volume.restrict Ω)

/-- The Hilbert sum of one copy of `H Ω` for the function and one per partial derivative. -/
public abbrev Jet (Ω : Set (E d)) := PiLp 2 (fun _ : Option (Fin d) => H Ω)

private lemma testLp {φ : E d → ℝ} (hφ : IsTestFunctionOn Ω φ) (i : Fin d) :
    MemLp φ 2 (volume.restrict Ω) ∧ MemLp (partialDeriv i φ) 2 (volume.restrict Ω) := by
  have hc : Continuous (partialDeriv i φ) :=
    (hφ.1.continuous_fderiv (by simp)).clm_apply continuous_const
  have hs : HasCompactSupport (partialDeriv i φ) :=
    (hφ.2.1.fderiv (𝕜 := ℝ)).comp_left
      (g := fun L : E d →L[ℝ] ℝ => L (EuclideanSpace.single i 1)) (by simp)
  exact ⟨hφ.1.continuous.memLp_of_hasCompactSupport hφ.2.1, hc.memLp_of_hasCompactSupport hs⟩

private lemma weak_iff (w : Jet Ω) (i : Fin d) :
    IsWeakPartialDerivOn Ω i (w none) (w (some i)) ↔
    ∀ (φ : E d → ℝ) (hφ : IsTestFunctionOn Ω φ),
      ⟪(testLp hφ i).2.toLp _, w none⟫ = -⟪(testLp hφ i).1.toLp _, w (some i)⟫ := by
  have he (f : E d → ℝ) (hf : MemLp f 2 (volume.restrict Ω)) (v : H Ω) :
      ⟪hf.toLp f, v⟫ = ∫ x in Ω, v x * f x := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp] with x hx
    simp [RCLike.inner_apply, hx]
  simp only [he, IsWeakPartialDerivOn]

/-- The graph of the weak spatial gradient on `Ω`, with derivatives tested against smooth
functions compactly supported in `Ω`. -/
@[expose] public def energyGraph (Ω : Set (E d)) : Submodule ℝ (Jet Ω) where
  carrier := {w | ∀ i : Fin d, IsWeakPartialDerivOn Ω i (w none) (w (some i))}
  zero_mem' := by
    intro i
    rw [weak_iff]
    intro φ hφ
    simp
  add_mem' := by
    intro x y hx hy i
    rw [weak_iff]
    intro φ hφ
    simp only [PiLp.add_apply, inner_add_right, (weak_iff x i).mp (hx i) φ hφ,
      (weak_iff y i).mp (hy i) φ hφ, neg_add]
  smul_mem' := by
    intro c x hx i
    rw [weak_iff]
    intro φ hφ
    simp only [PiLp.smul_apply, real_inner_smul_right, (weak_iff x i).mp (hx i) φ hφ, mul_neg]

/-- A function in the energy space consists of its spatial `L²` class and the `L²` classes
of all its weak partial derivatives on `Ω`. -/
public abbrev V (Ω : Set (E d)) := ↥(energyGraph Ω)

/-- The weak-gradient graph is closed in the finite product of spatial `L²` spaces. -/
public theorem closed_energyGraph (Ω : Set (E d)) : IsClosed (energyGraph Ω : Set (Jet Ω)) := by
  apply closure_eq_iff_isClosed.mp
  refine Subset.antisymm ?_ subset_closure
  intro x hx i
  rw [weak_iff]
  intro φ hφ
  have h : IsClosed {y : Jet Ω | ⟪(testLp hφ i).2.toLp _, y none⟫ =
      -⟪(testLp hφ i).1.toLp _, y (some i)⟫} :=
    isClosed_eq (continuous_const.inner (PiLp.continuous_apply 2 _ none))
      (continuous_const.inner (PiLp.continuous_apply 2 _ (some i))).neg
  exact closure_minimal (s := (energyGraph Ω : Set (Jet Ω)))
    (fun y hy => (weak_iff y i).mp (hy i) φ hφ) h hx

/-- The weak-gradient graph with the product Hilbert norm is complete. -/
public instance completeEnergy (Ω : Set (E d)) : CompleteSpace (V Ω) :=
  (closed_energyGraph Ω).completeSpace_coe

/-- Read one spatial `L²` coordinate of the energy space. The index `none` denotes the
function, while `some i` denotes its weak partial derivative. -/
@[expose] public def coord (Ω : Set (E d)) (j : Option (Fin d)) : V Ω →L[ℝ] H Ω :=
  (PiLp.proj 2 _ j) ∘L (energyGraph Ω).subtypeL

/-- By `PiLp.norm_sq_eq_of_L2` and `Fintype.sum_option`, the squared energy norm is the
sum of the squared spatial `L²` norms of the function and its first derivatives. -/
public theorem norm_sq_energy (x : V Ω) :
    ‖x‖ ^ 2 = ‖coord Ω none x‖ ^ 2 + ∑ i : Fin d, ‖coord Ω (some i) x‖ ^ 2 := by
  change ‖x.val‖ ^ 2 = _
  rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_option]
  rfl

/-- By `PiLp.norm_apply_le`, a coordinate has `L²` norm at most the energy norm. -/
public theorem norm_coord_le (x : V Ω) (j : Option (Fin d)) : ‖coord Ω j x‖ ≤ ‖x‖ :=
  PiLp.norm_apply_le x.val j

private theorem test_separates (hΩ : IsOpen Ω) (v : H Ω)
    (hv : ∀ φ, IsTestFunctionOn Ω φ → ∫ x in Ω, v x * φ x = 0) : v = 0 := by
  have hl := locallyIntegrableOn_of_locallyIntegrable_restrict
    ((Lp.memLp v).locallyIntegrable one_le_two)
  apply Lp.ext
  refine Filter.EventuallyEq.trans ?_ (Lp.coeFn_zero ℝ 2 (volume.restrict Ω)).symm
  apply (ae_restrict_iff' hΩ.measurableSet).mpr
  refine hΩ.ae_eq_zero_of_integral_contDiff_smul_eq_zero hl ?_
  intro φ hd hc hs
  simp_rw [smul_eq_mul, mul_comm (φ _)]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω)]
  · exact hv φ ⟨hd, hc, hs⟩
  · intro x hx
    rw [image_eq_zero_of_notMem_tsupport (f := φ) (fun h => hx (hs h)), mul_zero]

/-- On an open set, equality of the spatial `L²` values implies equality of the energy
vectors, including every weak derivative. -/
public theorem coord_injective (hΩ : IsOpen Ω) : Injective (coord Ω none) := by
  intro u v huv
  apply sub_eq_zero.mp
  let x := u - v
  have hx : coord Ω none x = 0 := by rw [show x = u - v from rfl, map_sub, huv, sub_self]
  change x = 0
  apply Subtype.ext
  ext j : 1
  cases j with
  | none => exact hx
  | some i =>
    apply test_separates hΩ
    intro φ hφ
    have h := x.property i φ hφ
    change (∫ r in Ω, coord Ω none x r * partialDeriv i φ r) = _ at h
    rw [hx] at h
    have he : (∫ r in Ω, (0 : H Ω) r * partialDeriv i φ r) = 0 := by
      rw [← integral_zero (μ := volume.restrict Ω) (G := ℝ)]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict Ω)] with r hr
      simp only [hr, Pi.zero_apply, zero_mul]
    rw [he] at h
    exact neg_eq_zero.mp h.symm

/-- A cone of translations that stay in the domain from each point of a patch. -/
private def Cone (Ω P : Set (E d)) (a : E d) (r : ℝ) : Prop :=
  ∀ x ∈ Ω ∩ P, ∀ v ∈ closedBall a r, ∀ t ∈ Icc (0 : ℝ) r, x + t • v ∈ Ω

private lemma cone_of_eventually {p a : E d} {G : E d → E d → Prop}
    (hG : ∀ᶠ z : E d × E d in 𝓝 (p, a), G z.1 z.2)
    (h : ∀ x ∈ Ω, ∀ v : E d, ∀ t : ℝ, 0 ≤ t →
      (∀ s ∈ Icc 0 t, G (x + s • v) v) → x + t • v ∈ Ω) :
    ∃ r > 0, Cone Ω (ball p r) a r := by
  let F : E d × E d × ℝ → E d × E d := fun z => (z.1 + z.2.2 • z.2.1, z.2.1)
  have hf : Continuous F :=
    (continuous_fst.add (continuous_snd.snd.smul continuous_snd.fst)).prodMk continuous_snd.fst
  have he : Tendsto F (𝓝 (p, a, 0)) (𝓝 (p, a)) := by simpa [F] using hf.tendsto (p, a, 0)
  obtain ⟨δ, hδ, hd⟩ := Metric.mem_nhds_iff.mp (he.eventually hG)
  refine ⟨δ / 2, half_pos hδ, ?_⟩
  intro x hx v hv t ht
  apply h x hx.1 v t ht.1
  intro s hs
  apply hd (show (x, v, s) ∈ ball (p, a, (0 : ℝ)) δ from ?_)
  rw [mem_ball, Prod.dist_eq, Prod.dist_eq, Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
  have hlt := half_lt_self hδ
  exact max_lt ((mem_ball.mp hx.2).trans hlt) (max_lt ((mem_closedBall.mp hv).trans_lt hlt)
    ((hs.2.trans ht.2).trans_lt hlt))

private lemma cone_at (hΩ : IsSmoothBoundedDomain Ω) {p : E d} (hp : p ∈ closure Ω) :
    ∃ a : E d, ∃ r > 0, Cone Ω (ball p r) a r := by
  by_cases h : p ∈ Ω
  · refine ⟨0, cone_of_eventually (G := fun x _ => x ∈ Ω) ?_ ?_⟩
    · exact continuous_fst.continuousAt.eventually (hΩ.hasSmoothBoundary.isOpen.eventually_mem h)
    · exact fun _ _ _ _ ht hs => hs _ ⟨ht, le_rfl⟩
  obtain ⟨U, ρ, hρ⟩ := hΩ.hasSmoothBoundary.exists_isLocalDefiningFunction
    (show p ∈ frontier Ω from ⟨hp, fun hi => h (interior_subset hi)⟩)
  have hd := contMDiffOn_iff_contDiffOn.mp hρ.contMDiffOn
  have hn : fderiv ℝ ρ p ≠ 0 := by
    intro he
    apply hρ.mfderiv_ne_zero
    rw [mfderiv_eq_fderiv, he]
    simp
  obtain ⟨v, hv⟩ := DFunLike.ne_iff.mp hn
  change fderiv ℝ ρ p v ≠ 0 at hv
  obtain ⟨a, ha⟩ : ∃ a, fderiv ℝ ρ p a < 0 := by
    rcases lt_or_gt_of_ne hv with hv | hv
    · exact ⟨v, hv⟩
    · exact ⟨-v, by simpa⟩
  refine ⟨a, cone_of_eventually (G := fun x w => x ∈ U ∧ fderiv ℝ ρ x w < 0) ?_ ?_⟩
  · have hf := (hd.continuousOn_fderiv_of_isOpen hρ.isOpen (by simp)).continuousAt
      (hρ.isOpen.mem_nhds hρ.mem)
    have hc : ContinuousAt (fun z : E d × E d => fderiv ℝ ρ z.1 z.2) (p, a) :=
      (hf.comp continuous_fst.continuousAt).clm_apply continuous_snd.continuousAt
    exact (continuous_fst.continuousAt.eventually (hρ.isOpen.eventually_mem hρ.mem)).and
      (hc.eventually (gt_mem_nhds ha))
  · intro x hx w t ht hs
    have he (u : ℝ) (hu : u ∈ Icc 0 t) :
        HasDerivAt (fun u : ℝ => ρ (x + u • w)) (fderiv ℝ ρ (x + u • w) w) u := by
      have hd' := (hd.differentiableOn (by simp) _ (hs u hu).1).differentiableAt
        (hρ.isOpen.mem_nhds (hs u hu).1)
      exact hd'.hasFDerivAt.comp_hasDerivAt u (show HasDerivAt (fun u : ℝ => x + u • w) w u by
        simpa using ((hasDerivAt_id' u).smul_const w).const_add x)
    have hanti : StrictAntiOn (fun u : ℝ => ρ (x + u • w)) (Icc 0 t) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc 0 t)
      · exact fun u hu => (he u hu).continuousAt.continuousWithinAt
      · intro u hu
        rw [(he u (interior_subset hu)).deriv]
        exact (hs u (interior_subset hu)).2
    have h0 : x ∈ U := by simpa using (hs 0 (left_mem_Icc.mpr ht)).1
    apply (hρ.mem_iff _ (hs t (right_mem_Icc.mpr ht)).1).mpr
    have hle := hanti.antitoneOn (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht
    exact lt_of_le_of_lt (by simpa using hle) ((hρ.mem_iff x h0).mp hx)

private lemma patch_induction (hΩ : IsSmoothBoundedDomain Ω) {P : Set (E d) → Prop}
    (he : P ∅) (hm : ∀ s t, s ⊆ t → P t → P s) (hu : ∀ s t, P s → P t → P (s ∪ t))
    (hc : ∀ (x a : E d) (r : ℝ), 0 < r → Cone Ω (ball x r) a r → P (ball x (r / 2))) :
    P (closure Ω) := by
  refine hΩ.isBounded.isCompact_closure.induction_on he (fun {s t} => hm s t)
    (fun {s t} => hu s t) ?_
  intro x hx
  obtain ⟨a, r, hr, h⟩ := cone_at hΩ hx
  exact ⟨_, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x (half_pos hr)), hc x a r hr h⟩

/-! ### Translated averages and weak derivatives -/

open scoped Convolution
open MeasureTheory.Measure ContinuousLinearMap

private lemma average_bound {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} [SFinite μ] {ν : Measure Y} [IsProbabilityMeasure ν]
    {f : X → Y → ℝ} (hm : Measurable (uncurry f)) {b : ℝ≥0∞}
    {p : ℝ≥0∞} (hp : 0 < p) (hp' : p ≠ ⊤)
    (hb : ∀ᵐ y ∂ν, eLpNorm (fun x => f x y) p μ ≤ b)
    {g : X → ℝ} (hg : Measurable g) (hle : ∀ᵐ x ∂μ, ‖g x‖ₑ ≤ eLpNorm (f x) p ν) :
    eLpNorm g p μ ≤ b := by
  have hp0 := ENNReal.toReal_pos hp.ne' hp'
  have energy {Z : Type} [MeasurableSpace Z] (m : Measure Z) {u : Z → ℝ}
      (hu : Measurable u) : eLpNorm u p m ^ p.toReal = ∫⁻ x, ‖u x‖ₑ ^ p.toReal ∂m := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp.ne' hp' hu.aestronglyMeasurable,
      ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
  apply (ENNReal.rpow_le_rpow_iff hp0).mp
  rw [energy _ hg]
  calc
    _ ≤ ∫⁻ x, ∫⁻ y, ‖f x y‖ₑ ^ p.toReal ∂ν ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hle] with x hx
      exact (ENNReal.rpow_le_rpow hx hp0.le).trans_eq (energy ν (hm.of_uncurry_left (x := x)))
    _ = ∫⁻ y, ∫⁻ x, ‖f x y‖ₑ ^ p.toReal ∂μ ∂ν :=
      lintegral_lintegral_swap (hm.eNorm.pow_const _).aemeasurable
    _ ≤ ∫⁻ _ : Y, b ^ p.toReal ∂ν := by
      apply lintegral_mono_ae
      filter_upwards [hb] with y hy
      rw [← energy μ (hm.of_uncurry_right (y := y))]
      exact ENNReal.rpow_le_rpow hy hp0.le
    _ = _ := by simp

private lemma mean_sub {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} [SFinite μ] {ν : Measure Y} [IsProbabilityMeasure ν]
    {f : X → Y → ℝ} (hm : Measurable (uncurry f)) {g : X → ℝ} (hg : Measurable g)
    {b : ℝ≥0∞} (hb : ∀ᵐ y ∂ν, eLpNorm (fun x => f x y - g x) 2 μ ≤ b) :
    eLpNorm (fun x => (∫ y, f x y ∂ν) - g x) 2 μ ≤ b := by
  let F := fun x y => f x y - g x
  have hF : Measurable (uncurry F) := hm.sub (hg.comp measurable_fst)
  refine average_bound hF (p := 2) (by norm_num) (by norm_num) hb
    (hm.stronglyMeasurable.integral_prod_right.measurable.sub hg) (Eventually.of_forall ?_)
  intro x
  by_cases hi : Integrable (F x) ν
  · have hi' : Integrable (f x) ν := by
      simpa [F, Pi.add_def] using hi.add (integrable_const (g x))
    have he : (∫ y, f x y ∂ν) - g x = ∫ y, F x y ∂ν := by
      simp [F, integral_sub hi' (integrable_const _)]
    rw [he]
    exact (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_eNorm_le_eLpNorm_one.trans
      (eLpNorm_le_eLpNorm_of_exponent_le one_le_two))
  · exact le_of_not_gt (fun hh => hi ((show MemLp (F x) 2 ν from hh.trans_le le_top).integrable
      one_le_two))

private lemma shift_converges {f : E d → ℝ} (hf : MemLp f 2 volume) :
    Tendsto (fun a => eLpNorm (fun x => f (x + a) - f x) 2 volume) (𝓝 0) (𝓝 0) := by
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  have h : Continuous (fun a : E d => DomAddAct.mk a +ᵥ hf.toLp f) :=
    DomAddAct.continuous_mk.vadd continuous_const
  have he (a : E d) : eLpNorm (fun x => f (x + a) - f x) 2 volume =
      edist (DomAddAct.mk a +ᵥ hf.toLp f) (hf.toLp f) := by
    rw [DomAddAct.mk_vadd_toLp, Lp.edist_toLp_toLp]
    congr 1
    funext x
    rw [add_comm x a]
    rfl
  simp_rw [he]
  simpa only [DomAddAct.mk_zero, zero_vadd, edist_self] using
    (h.edist (continuous_const : Continuous fun _ : E d => hf.toLp f)).tendsto 0

private def average (ν : Measure (E d)) (h : ℝ) (f : E d → ℝ) (x : E d) :=
  ∫ y, f (x + h • y) ∂ν

private lemma average_converges {f : E d → ℝ} (hf : MemLp f 2 volume) (hfm : Measurable f)
    {ν : Measure (E d)} [IsProbabilityMeasure ν] {a : E d} {r : ℝ}
    (hv : ∀ᵐ y ∂ν, y ∈ closedBall a r) :
    Tendsto (fun t => eLpNorm (average ν t f - f) 2 volume) (𝓝[>] 0) (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.mpr fun b hb => ?_
  obtain ⟨δ, hδ, H⟩ := Metric.mem_nhds_iff.mp ((shift_converges hf).eventually (gt_mem_nhds hb))
  let R := ‖a‖ + |r| + 1
  have hR : 0 < R := by dsimp [R]; positivity
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (div_pos hδ hR))] with t ht htd
  have ht' : 0 < t := ht
  refine mean_sub (f := fun x y => f (x + t • y))
    (hfm.comp (show Continuous (fun p : E d × E d => p.1 + t • p.2) from
      continuous_fst.add (continuous_snd.const_smul t)).measurable) hfm ?_
  filter_upwards [hv] with y hy
  have hy' : ‖y‖ ≤ R := by
    have he : ‖y - a‖ ≤ r := by simpa [dist_eq_norm] using mem_closedBall.mp hy
    dsimp [R]
    linarith [norm_sub_norm_le y a, le_abs_self r]
  have hty : t • y ∈ ball (0 : E d) δ := by
    rw [mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos ht']
    exact (mul_le_mul_of_nonneg_left hy' ht'.le).trans_lt ((lt_div_iff₀ hR).mp htd)
  exact le_of_lt (H hty)

private def mollifier (ψ : E d → ℝ) (t : ℝ) (x : E d) : ℝ := (t ^ d)⁻¹ * ψ ((-t⁻¹) • x)

private lemma scaled_average {ψ : E d → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (hn : ∀ v, 0 ≤ ψ v) (hm : ∫ v, ψ v = 1) {a : E d} {r : ℝ}
    (hs : tsupport ψ ⊆ closedBall a r) :
    ∃ ν : Measure (E d), IsProbabilityMeasure ν ∧ (∀ᵐ v ∂ν, v ∈ closedBall a r) ∧
    ∀ t > 0, ContDiff ℝ ∞ (mollifier ψ t) ∧ HasCompactSupport (mollifier ψ t) ∧
      ∀ f, average ν t f = f ⋆[lsmul ℝ ℝ] mollifier ψ t := by
  let ν := volume.withDensity fun v => ENNReal.ofReal (ψ v)
  have hmeas := hψ.continuous.measurable.ennreal_ofReal
  have hd (g : E d → ℝ) : (∫ v, g v ∂ν) = ∫ v, ψ v * g v := by
    unfold ν
    rw [integral_withDensity_eq_integral_toReal_smul hmeas
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp_rw [ENNReal.toReal_ofReal (hn _), smul_eq_mul]
  refine ⟨ν, ⟨?_⟩, ?_, fun t ht => ?_⟩
  · change volume.withDensity _ univ = 1
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hψ.continuous.integrable_of_hasCompactSupport hc)
        (Filter.Eventually.of_forall hn), hm, ENNReal.ofReal_one]
  · apply (ae_withDensity_iff hmeas).mpr
    filter_upwards with v hv
    exact hs (subset_tsupport _ (show ψ v ≠ 0 from fun he => hv (by simp [he])))
  · refine ⟨contDiff_const.mul (hψ.comp (contDiff_id.const_smul _)),
      (hc.comp_smul (neg_ne_zero.mpr (inv_ne_zero ht.ne'))).mul_left, fun f => ?_⟩
    funext x
    rw [average, hd, convolution_lsmul_swap]
    let g := fun v => ψ v * f (x + t • v)
    have he (y : E d) : f (x - y) • mollifier ψ t y = (t ^ d)⁻¹ * g ((-t⁻¹) • y) := by
      have hty : t • ((-t⁻¹) • y) = -y := by
        rw [smul_smul, mul_neg, mul_inv_cancel₀ ht.ne', neg_smul, one_smul]
      simp only [smul_eq_mul, mollifier, g, hty, ← sub_eq_add_neg]
      ring
    simp_rw [he, integral_const_mul, ← inv_neg]
    rw [Measure.integral_comp_inv_smul, finrank_euclideanSpace_fin, abs_pow, abs_neg,
      abs_of_pos ht, smul_eq_mul, inv_mul_cancel_left₀ (pow_ne_zero d ht.ne')]

private lemma sample_support {P : Set (E d)} {a x : E d} {r t : ℝ} (h : Cone Ω P a r)
    (hx : x ∈ Ω ∩ P) (ht : t ∈ Ioc 0 r) {ψ : E d → ℝ}
    (hs : tsupport ψ ⊆ closedBall a r) : tsupport (fun y => mollifier ψ t (x - y)) ⊆ Ω := by
  let T := fun y : E d => (-t⁻¹) • (x - y)
  have hc : Continuous T := (continuous_const.sub continuous_id).const_smul (-t⁻¹)
  have he : tsupport (fun y => mollifier ψ t (x - y)) ⊆ T ⁻¹' tsupport ψ := by
    refine closure_minimal ?_ ((isClosed_tsupport _).preimage hc)
    intro y hy
    exact subset_tsupport ψ (right_ne_zero_of_mul (show (t ^ d)⁻¹ * ψ (T y) ≠ 0 from hy))
  intro y hy
  have eq : x + t • T y = y := by simp [T, smul_smul, ht.1.ne']
  exact eq ▸ h x hx (T y) (hs (he hy)) t ⟨ht.1.le, ht.2⟩

private lemma partial_average (hΩ : IsOpen Ω) (w : V Ω) {K : E d → ℝ}
    (hk : ContDiff ℝ ∞ K) (hc : HasCompactSupport K) {x : E d}
    (hs : tsupport (fun y => K (x - y)) ⊆ Ω) (i : Fin d) :
    partialDeriv i (Ω.indicator (coord Ω none w) ⋆[lsmul ℝ ℝ] K) x =
      (Ω.indicator (coord Ω (some i) w) ⋆[lsmul ℝ ℝ] K) x := by
  let u := coord Ω none w
  have hu := ((memLp_indicator_iff_restrict hΩ.measurableSet.nullMeasurableSet).mpr
    (Lp.memLp u)).locallyIntegrable one_le_two
  have hg : IsTestFunctionOn Ω (fun y => K (x - y)) :=
    ⟨hk.comp (contDiff_const.sub contDiff_id), hc.comp_homeomorph (Homeomorph.subLeft x), hs⟩
  have h := w.property i _ hg
  have he (y : E d) : partialDeriv i (fun z => K (x - z)) y = -partialDeriv i K (x - y) := by
    have hD := ((hk.differentiable (by simp) (x - y)).hasFDerivAt.comp y
      ((hasFDerivAt_id (𝕜 := ℝ) y).const_sub x))
    change HasFDerivAt (fun z => K (x - z)) _ y at hD
    rw [partialDeriv, hD.fderiv]
    simp [partialDeriv]
  simp_rw [he, mul_neg, integral_neg] at h
  have hconv (f B : E d → ℝ) : (Ω.indicator f ⋆[lsmul ℝ ℝ] B) x = ∫ y in Ω, f y * B (x - y) := by
    rw [convolution_lsmul, ← integral_indicator hΩ.measurableSet]
    refine integral_congr_ae ?_
    filter_upwards with y
    by_cases hy : y ∈ Ω <;> simp [hy, smul_eq_mul]
  rw [partialDeriv, (hc.hasFDerivAt_convolution_right (lsmul ℝ ℝ) hu
    (hk.of_le (by simp)) x).fderiv, convolution_precompR_apply _ hu (hc.fderiv ℝ)
      (hk.continuous_fderiv (by simp)), hconv, hconv]
  exact neg_injective h

private lemma patch_average (hΩ : IsOpen Ω) {P : Set (E d)} {a : E d} {r : ℝ}
    (h : Cone Ω P a r) (hr : 0 < r) :
    ∃ ν : Measure (E d), IsProbabilityMeasure ν ∧ (∀ᵐ y ∂ν, y ∈ closedBall a r) ∧
      ∀ w : V Ω, ∃ S : ℝ → Option (Fin d) → E d → ℝ,
        (∀ j, Tendsto (fun t => eLpNorm (S t j - ⇑(coord Ω j w)) 2 (volume.restrict Ω))
          (𝓝[>] 0) (𝓝 0)) ∧
        ∀ t ∈ Ioc 0 r, (∀ j, S t j = average ν t (Ω.indicator (coord Ω j w))) ∧
          (∀ j, ContDiff ℝ ∞ (S t j)) ∧
          ∀ x ∈ Ω ∩ P, ∀ i, partialDeriv i (S t none) x = S t (some i) x := by
  let b : ContDiffBump a := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  have hs : tsupport (b.normed volume) ⊆ closedBall a r := by rw [b.tsupport_normed_eq]
  obtain ⟨ν, hν, hv, H⟩ := scaled_average b.contDiff_normed b.hasCompactSupport_normed
    b.nonneg_normed b.integral_normed hs
  refine ⟨ν, hν, hv, fun w => ?_⟩
  let F := fun j => Ω.indicator (coord Ω j w)
  have hm (j) : Measurable (F j) :=
    (Lp.stronglyMeasurable _).measurable.indicator hΩ.measurableSet
  have hf (j) : MemLp (F j) 2 volume :=
    (memLp_indicator_iff_restrict hΩ.measurableSet.nullMeasurableSet).mpr (Lp.memLp _)
  refine ⟨fun t j => average ν t (F j), fun j => ?_, fun t ht => ?_⟩
  · have he := average_converges (hf j) (hm j) hv
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he (fun _ => zero_le)
    intro t
    refine le_trans ?_ (eLpNorm_restrict_le (average ν t (F j) - F j) 2 volume Ω)
    apply le_of_eq
    apply eLpNorm_congr_ae
    filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hx
    simp [F, hx]
  · obtain ⟨hk, hc, he⟩ := H t ht.1
    refine ⟨fun _ => rfl, fun j => ?_, fun x hx i => ?_⟩
    · dsimp only
      rw [he]
      exact hc.contDiff_convolution_right (lsmul ℝ ℝ) ((hf j).locallyIntegrable one_le_two) hk
    · dsimp only
      rw [he, he]
      exact partial_average hΩ w hk hc (sample_support h hx ht hs) i

/-! ### Density of smooth restrictions -/

private def Approaches (Ω : Set (E d)) (f : ℝ → E d → ℝ) (g : E d → ℝ) : Prop :=
  Tendsto (fun t => eLpNorm (f t - g) 2 (volume.restrict Ω)) (𝓝[>] 0) (𝓝 0)

private lemma Approaches.mul {f : ℝ → E d → ℝ} {g b : E d → ℝ} (hf : Approaches Ω f g)
    (hb : Continuous b) (hc : HasCompactSupport b) :
    Approaches Ω (fun t => b * f t) (b * g) := by
  unfold Approaches at *
  have h := ENNReal.Tendsto.const_mul hf (Or.inr
    (hb.memLp_top_of_hasCompactSupport hc (volume.restrict Ω)).ne)
  rw [mul_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le) ?_
  intro t
  dsimp only
  rw [← mul_sub]
  exact eLpNorm_smul_le_eLpNorm_top_mul_eLpNorm_of_pos (φ := b) (f := f t - g) _ (by norm_num)

private lemma Approaches.add {f f' : ℝ → E d → ℝ} {g g' : E d → ℝ}
    (hf : Approaches Ω f g) (hf' : Approaches Ω f' g') :
    Approaches Ω (fun t => f t + f' t) (g + g') := by
  unfold Approaches at *
  have h := hf.add hf'
  rw [zero_add] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le) ?_
  intro t
  dsimp only
  rw [add_sub_add_comm]
  exact eLpNorm_add_le one_le_two

private lemma Approaches.sum {ι : Type} [Fintype ι] {f : ι → ℝ → E d → ℝ}
    {g : ι → E d → ℝ} (hf : ∀ j, Approaches Ω (f j) (g j)) :
    Approaches Ω (fun t x => ∑ j, f j t x) (fun x => ∑ j, g j x) := by
  classical
  suffices h : ∀ s : Finset ι, Approaches Ω (fun t x => ∑ j ∈ s, f j t x)
      (fun x => ∑ j ∈ s, g j x) from h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp [Approaches]
  | @insert j s hj ih =>
    simpa only [Pi.add_def, Finset.sum_insert hj] using (hf j).add ih

private lemma Approaches.congr (ho : IsOpen Ω) {f f' : ℝ → E d → ℝ} {g g' : E d → ℝ}
    (hf : Approaches Ω f g) (he : ∀ᶠ t in 𝓝[>] 0, EqOn (f t) (f' t) Ω) (hg : EqOn g g' Ω) :
    Approaches Ω f' g' := by
  unfold Approaches at *
  apply hf.congr'
  filter_upwards [he] with t ht
  apply eLpNorm_congr_ae
  filter_upwards [ae_restrict_mem ho.measurableSet] with x hx
  exact congrArg₂ (· - ·) (ht hx) (hg hx)

private lemma part_sum {ι : Type} [Fintype ι] {b : ι → E d → ℝ}
    (hb : ∀ j, ContDiff ℝ ∞ (b j)) (i : Fin d) (x : E d) :
    partialDeriv i (fun y => ∑ j, b j y) x = ∑ j, partialDeriv i (b j) x := by
  simp only [partialDeriv, fderiv_fun_sum (fun j _ => (hb j).differentiable (by simp) x),
    _root_.sum_apply]

private lemma cutoff_smooth (ho : IsOpen Ω) {P : Set (E d)} {a : E d} {r : ℝ}
    (hr : 0 < r) (h : Cone Ω P a r) (w : V Ω) {b : E d → ℝ}
    (hb : ContDiff ℝ ∞ b) (hc : HasCompactSupport b) (hs : tsupport b ⊆ P) :
    ∃ f : ℝ → E d → ℝ, (∀ᶠ t in 𝓝[>] 0, ContDiff ℝ ∞ (f t) ∧ HasCompactSupport (f t)) ∧
      Approaches Ω f (b * ⇑(coord Ω none w)) ∧
      ∀ i, Approaches Ω (fun t => partialDeriv i (f t))
        (b * ⇑(coord Ω (some i) w) + partialDeriv i b * ⇑(coord Ω none w)) := by
  obtain ⟨ν, _, _, H⟩ := patch_average ho h hr
  obtain ⟨S, hS, hder⟩ := H w
  have he : ∀ᶠ t in 𝓝[>] 0, t ∈ Ioc 0 r := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ge_mem_nhds hr)]
      with t ht htr using ⟨ht, htr⟩
  have hs' (j) : Approaches Ω (fun t => S t j) (coord Ω j w) := hS j
  refine ⟨fun t => b * S t none, ?_, (hs' none).mul hb.continuous hc, fun i => ?_⟩
  · filter_upwards [he] with t ht
    exact ⟨hb.mul ((hder t ht).2.1 none), hc.mul_right⟩
  have hdb : Continuous (partialDeriv i b) :=
    (hb.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdc : HasCompactSupport (partialDeriv i b) :=
    hc.fderiv_apply ℝ (EuclideanSpace.single i 1)
  refine (((hs' (some i)).mul hb.continuous hc).add ((hs' none).mul hdb hdc)).congr ho ?_
    (fun _ _ => rfl)
  filter_upwards [he] with t ht
  intro x hx
  have hprod := fderiv_mul ((hb.differentiable (by simp)) x)
    (((hder t ht).2.1 none).differentiable (by simp) x)
  change b x * S t (some i) x + partialDeriv i b x * S t none x =
    fderiv ℝ (b * S t none) x (EuclideanSpace.single i 1)
  rw [hprod]
  change _ = b x * partialDeriv i (S t none) x + S t none x * partialDeriv i b x
  rw [mul_comm (S t none x)]
  by_cases hx' : x ∈ tsupport b
  · rw [(hder t ht).2.2 x ⟨hx, hs hx'⟩ i]
  · rw [image_eq_zero_of_notMem_tsupport hx', zero_mul, zero_mul]

private lemma partition (hΩ : IsSmoothBoundedDomain Ω) :
    ∃ (ι : Type) (_ : Fintype ι) (b : ι → E d → ℝ),
      (∀ j, ContDiff ℝ ∞ (b j)) ∧ (∀ j, HasCompactSupport (b j)) ∧
      (∀ j, ∃ a r, 0 < r ∧ Cone Ω (tsupport (b j)) a r) ∧ ∀ x ∈ Ω, ∑ j, b j x = 1 := by
  classical
  choose a r hr h using fun x : closure Ω => cone_at hΩ x.property
  let U := fun x : closure Ω => ball x.val (r x)
  have hc : closure Ω ⊆ ⋃ x, U x := fun x hx =>
    mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (hr _)⟩
  obtain ⟨s, hs⟩ := hΩ.isBounded.isCompact_closure.elim_finite_subcover U (fun _ => isOpen_ball) hc
  have hc' : closure Ω ⊆ ⋃ j : s, U j.val := by simpa [iUnion_subtype] using hs
  obtain ⟨b, hb⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, E d) isClosed_closure
    (fun j : s => U j.val) (fun _ => isOpen_ball) hc'
  refine ⟨s, inferInstance, fun j => b j, fun j => (b j).contMDiff.contDiff, ?_, ?_, ?_⟩
  · intro j
    exact (isCompact_closedBall j.val.val (r j.val)).of_isClosed_subset (isClosed_tsupport _)
      ((hb j).trans ball_subset_closedBall)
  · intro j
    refine ⟨a j.val, r j.val, hr j.val, fun x hx => ?_⟩
    exact h j.val x ⟨hx.1, hb j hx.2⟩
  · intro x hx
    simpa only [finsum_eq_sum_of_fintype] using b.sum_eq_one (subset_closure hx)

private lemma smooth_approximation (hΩ : IsSmoothBoundedDomain Ω) (w : V Ω) :
    ∃ f : ℝ → E d → ℝ, (∀ᶠ t in 𝓝[>] 0, ContDiff ℝ ∞ (f t) ∧ HasCompactSupport (f t)) ∧
      Approaches Ω f (coord Ω none w) ∧
      ∀ i, Approaches Ω (fun t => partialDeriv i (f t)) (coord Ω (some i) w) := by
  classical
  have ho := hΩ.hasSmoothBoundary.isOpen
  obtain ⟨ι, hi, b, hb, hc, hp, hsum⟩ := partition hΩ
  choose a r hr h using hp
  choose f hf hu hv using fun j => cutoff_smooth ho (hr j) (h j) w (hb j) (hc j) Subset.rfl
  have he := eventually_all.mpr hf
  refine ⟨fun t x => ∑ j, f j t x, ?_, ?_, fun i => ?_⟩
  · filter_upwards [he] with t ht
    refine ⟨ContDiff.sum fun j _ => (ht j).1, ?_⟩
    refine exists_compact_iff_hasCompactSupport.mp ⟨⋃ j, tsupport (f j t),
      isCompact_iUnion fun j => (ht j).2, ?_⟩
    intro x hx
    exact Finset.sum_eq_zero fun j _ => image_eq_zero_of_notMem_tsupport
      (fun hj => hx (mem_iUnion.mpr ⟨j, hj⟩))
  · refine (Approaches.sum hu).congr ho (Filter.Eventually.of_forall fun _ _ _ => rfl) ?_
    intro x hx
    simp only [Pi.mul_apply, ← Finset.sum_mul, hsum x hx, one_mul]
  · refine (Approaches.sum (fun j => hv j i)).congr ho ?_ ?_
    · filter_upwards [he] with t ht
      exact fun x _ => (part_sum (b := fun j => f j t) (fun j => (ht j).1) i x).symm
    intro x hx
    have hl : (fun y => ∑ j, b j y) =ᶠ[𝓝 x] fun _ => 1 :=
      (ho.eventually_mem hx).mono fun y hy => hsum y hy
    have hd : ∑ j, partialDeriv i (b j) x = 0 := by
      rw [← part_sum hb, partialDeriv, hl.fderiv_eq]
      simp
    simp only [Pi.add_apply, Pi.mul_apply, Finset.sum_add_distrib, ← Finset.sum_mul,
      hsum x hx, hd, one_mul, zero_mul, add_zero]

/-- A smooth function on Euclidean space and its first derivatives represent the given
energy vector on `Ω`, with equality in each coordinate almost everywhere. -/
@[expose] public def Represents (w : V Ω) (f : E d → ℝ) : Prop :=
  ContDiff ℝ ∞ f ∧ coord Ω none w =ᵐ[volume.restrict Ω] f ∧
    ∀ i, coord Ω (some i) w =ᵐ[volume.restrict Ω] partialDeriv i f

/-- Classical first partial derivatives of a `C¹` function on the ambient space are
weak partial derivatives on every set, using tests supported in that set. -/
public theorem smooth_weak (f : E d → ℝ) (hf : ContDiff ℝ 1 f) (Ω : Set (E d)) (i : Fin d) :
    IsWeakPartialDerivOn Ω i f (partialDeriv i f) := by
  intro φ hφ
  let e := EuclideanSpace.single i (1 : ℝ)
  have hc : Continuous (partialDeriv i φ) :=
    (hφ.1.continuous_fderiv (by simp)).clm_apply continuous_const
  have hd : Continuous (partialDeriv i f) :=
    (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  have hs : HasCompactSupport (partialDeriv i φ) := hφ.2.1.fderiv_apply ℝ e
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (f := fun x => f x * partialDeriv i φ x),
    setIntegral_eq_integral_of_forall_compl_eq_zero (f := fun x => partialDeriv i f x * φ x)]
  · exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (v := e) (f := f) (g := φ)
      ((hd.mul hφ.1.continuous).integrable_of_hasCompactSupport hφ.2.1.mul_left)
      ((hf.continuous.mul hc).integrable_of_hasCompactSupport hs.mul_left)
      ((hf.continuous.mul hφ.1.continuous).integrable_of_hasCompactSupport hφ.2.1.mul_left)
      (fun x _ => hf.differentiable (by simp) x) (fun x _ => hφ.1.differentiable (by simp) x)
  · intro x hx
    rw [image_eq_zero_of_notMem_tsupport (f := φ) (fun h => hx (hφ.2.2 h)), mul_zero]
  · intro x hx
    rw [partialDeriv, fderiv_of_notMem_tsupport ℝ (f := φ) (fun h => hx (hφ.2.2 h))]
    simp

/-- An `L²` function with `L²` weak partial derivatives on `Ω` gives an energy vector
with exactly those value and derivative classes. -/
public theorem exists_energy {f : E d → ℝ} {g : Fin d → E d → ℝ}
    (hf : MemLp f 2 (volume.restrict Ω)) (hg : ∀ i, MemLp (g i) 2 (volume.restrict Ω))
    (hw : ∀ i, IsWeakPartialDerivOn Ω i f (g i)) :
    ∃ w : V Ω, coord Ω none w =ᵐ[volume.restrict Ω] f ∧
      ∀ i, coord Ω (some i) w =ᵐ[volume.restrict Ω] g i := by
  let w : Jet Ω := WithLp.toLp 2 (fun j : Option (Fin d) =>
    j.elim (hf.toLp f) (fun i => (hg i).toLp (g i)))
  have he : w none =ᵐ[volume.restrict Ω] f := hf.coeFn_toLp
  have hd (i) : w (some i) =ᵐ[volume.restrict Ω] g i := (hg i).coeFn_toLp
  have hm : w ∈ energyGraph Ω := by
    intro i φ hφ
    refine (integral_congr_ae (he.mul (Filter.EventuallyEq.rfl (f := partialDeriv i φ)))).trans ?_
    exact (hw i φ hφ).trans (congrArg Neg.neg
      (integral_congr_ae ((hd i).symm.mul (Filter.EventuallyEq.rfl (f := φ)))))
  exact ⟨⟨w, hm⟩, he, hd⟩

/-- Every smooth real function on Euclidean space represents an energy vector on any
bounded spatial domain. -/
public theorem smooth_energy (hb : Bornology.IsBounded Ω) {f : E d → ℝ} (hf : ContDiff ℝ ∞ f) :
    ∃ w : V Ω, Represents w f := by
  have hm (g : E d → ℝ) (hg : Continuous g) : MemLp g 2 (volume.restrict Ω) := by
    obtain ⟨C, hC⟩ := hb.isCompact_closure.exists_bound_of_continuousOn
      (hg.continuousOn (s := closure Ω))
    have : IsFiniteMeasure (volume.restrict (closure Ω)) :=
      isFiniteMeasure_restrict.mpr hb.isCompact_closure.measure_ne_top
    exact (MemLp.of_bound hg.aestronglyMeasurable C
      ((ae_restrict_mem isClosed_closure.measurableSet).mono hC) :
        MemLp g 2 (volume.restrict (closure Ω))).mono_measure
      (Measure.restrict_mono subset_closure le_rfl)
  obtain ⟨w, hw, he⟩ := exists_energy (hm _ hf.continuous) (g := fun i => partialDeriv i f)
    (fun _ => hm _ ((hf.continuous_fderiv (by simp)).clm_apply continuous_const))
    (smooth_weak f (hf.of_le (by simp)) Ω)
  exact ⟨w, hf, hw, he⟩

/-- On a bounded open set the value map from the weak-gradient graph has dense range
in the spatial `L²` space. -/
public theorem dense_coord (hb : Bornology.IsBounded Ω) (ho : IsOpen Ω) :
    DenseRange (coord Ω none) := by
  change Dense ((coord Ω none).range : Set (H Ω))
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff]
  apply eq_bot_iff.mpr
  intro v hv
  change v = 0
  apply test_separates ho
  intro φ hφ
  obtain ⟨w, hw⟩ := smooth_energy hb hφ.1
  have h : ⟪coord Ω none w, v⟫ = 0 := hv (coord Ω none w) ⟨w, rfl⟩
  rw [L2.inner_def] at h
  refine (integral_congr_ae ?_).trans h
  filter_upwards [hw.2.1] with x hx
  simp [RCLike.inner_apply, hx]

private lemma coord_tendsto {ι : Type*} {l : Filter ι} {F : ι → V Ω} {w : V Ω}
    (h : ∀ j, Tendsto (fun t => coord Ω j (F t)) l (𝓝 (coord Ω j w))) :
    Tendsto F l (𝓝 w) := by
  rw [tendsto_subtype_rng]
  have he : Tendsto (fun t => (F t).val.ofLp) l (𝓝 w.val.ofLp) := tendsto_pi_nhds.mpr h
  exact ((PiLp.continuous_toLp 2 (fun _ : Option (Fin d) => H Ω)).tendsto _).comp he

/-- Restrictions of compactly supported smooth functions are dense in the spatial energy
space of a bounded smooth domain. They need not vanish on its boundary. -/
public theorem dense_smooth (hΩ : IsSmoothBoundedDomain Ω) :
    Dense {w : V Ω | ∃ f, Represents w f ∧ HasCompactSupport f} := by
  classical
  intro w
  obtain ⟨f, he, hu, hv⟩ := smooth_approximation hΩ w
  let S := {t | ContDiff ℝ ∞ (f t) ∧ HasCompactSupport (f t)}
  choose W hW using fun t : S => smooth_energy hΩ.isBounded t.property.1
  let g : ℝ → V Ω := fun t => if h : t ∈ S then W ⟨t, h⟩ else 0
  have h : ∀ᶠ t in 𝓝[>] 0, Represents (g t) (f t) ∧ HasCompactSupport (f t) := by
    filter_upwards [he] with t ht
    have ht' : t ∈ S := ht
    simp only [g, ht', ↓reduceDIte]
    exact ⟨hW _, ht.2⟩
  refine mem_closure_of_tendsto (f := g) (b := 𝓝[>] 0) (coord_tendsto ?_)
    (h.mono fun t ht => ⟨f t, ht⟩)
  intro j
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
  cases j with
  | none =>
    apply Tendsto.congr' _ hu
    filter_upwards [h] with t ht
    exact eLpNorm_congr_ae (ht.1.2.1.symm.sub Filter.EventuallyEq.rfl)
  | some i =>
    apply Tendsto.congr' _ (hv i)
    filter_upwards [h] with t ht
    exact eLpNorm_congr_ae ((ht.1.2.2 i).symm.sub Filter.EventuallyEq.rfl)

/-! ### Scale bounds on a patch

Parametrize a segment by `s ↦ x + (h * s)^10 • v` for `0 ≤ s ≤ 1`. Young's
inequality at exponents `2, 10/7, 5` costs `(h * s)^(-3d)`. The derivative of the
scale supplies `10 * h * (h * s)^9`, so the singularity cancels for `d ≤ 3`.
-/

private abbrev kernelExp : ℝ≥0∞ := ENNReal.ofReal (10 / 7)

private lemma scale_norm {ψ : E d → ℝ} (hm : Measurable ψ) {h : ℝ} (hh : 0 < h) :
    eLpNorm (mollifier ψ (h ^ 10)) kernelExp volume =
      ENNReal.ofReal ((h ^ (3 * d))⁻¹) * eLpNorm ψ kernelExp volume := by
  let t := h ^ 10
  have ht : 0 < t := pow_pos hh _
  have he : mollifier ψ t = (t ^ d)⁻¹ • (ψ ∘ (fun y => (-t⁻¹) • y)) := rfl
  have hmap := Measure.map_addHaar_smul (volume : Measure (E d))
    (neg_ne_zero.mpr (inv_ne_zero ht.ne'))
  rw [finrank_euclideanSpace_fin, abs_inv, abs_pow, abs_neg, abs_inv, abs_of_pos ht,
    inv_pow, inv_inv] at hmap
  have h0 : kernelExp ≠ 0 := by simp [kernelExp]
  have htop : kernelExp ≠ ⊤ := ENNReal.ofReal_ne_top
  have hr : (1 / kernelExp).toReal = 7 / 10 := by norm_num [kernelExp]
  have hd : Measurable (fun y : E d => (-t⁻¹) • y) := by fun_prop
  rw [he, eLpNorm_const_smul, ← eLpNorm_map_measure hm.aestronglyMeasurable
    hd.aemeasurable, hmap,
    eLpNorm_smul_measure_of_ne_zero_of_ne_top h0 htop, smul_eq_mul, hr, ← mul_assoc,
    Real.eNorm_eq_ofReal_abs, abs_of_pos (by positivity),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  dsimp [t]
  rw [← pow_mul, ← Real.rpow_natCast_mul hh.le, Nat.cast_mul, Nat.cast_ofNat,
    show (10:ℝ) * d * (7 / 10) = ((7 * d : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast,
    show 10 * d = 7 * d + 3 * d by omega, pow_add, mul_inv_rev,
    mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hh.ne'), mul_one]

private lemma smooth_bound {f : E d → ℝ} (hf : Measurable f) {ψ : E d → ℝ}
    (hψ : Measurable ψ) {ν : Measure (E d)}
    (he : ∀ t > 0, ∀ g, average ν t g = g ⋆[lsmul ℝ ℝ] mollifier ψ t)
    {h : ℝ} (hh : 0 < h) :
    eLpNorm (average ν (h ^ 10) f) 5 volume ≤
      ENNReal.ofReal ((h ^ (3 * d))⁻¹) * eLpNorm ψ kernelExp volume * eLpNorm f 2 volume := by
  have hm : Measurable (mollifier ψ (h ^ 10)) := measurable_const.mul
    (hψ.comp (continuous_id.const_smul (-(h ^ 10)⁻¹)).measurable)
  have h := YoungConvolution.eLpNorm_convolution_le (μ := volume) hf.aestronglyMeasurable
    hm.aestronglyMeasurable (p := 2) (q := 10 / 7) (r := 5) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  rw [he _ (pow_pos hh _), mul_comm _ (eLpNorm f 2 volume), ← scale_norm hψ hh]
  simpa only [kernelExp, ENNReal.ofReal_ofNat] using h

private lemma derivative_norm (hΩ : IsOpen Ω) {w : V Ω} {f : E d → ℝ}
    (hf : Represents w f) :
    eLpNorm (Ω.indicator fun x => ‖fderiv ℝ f x‖) 2 volume ≤ d * ENNReal.ofReal ‖w‖ := by
  rw [eLpNorm_indicator_eq_eLpNorm_restrict hΩ.measurableSet.nullMeasurableSet]
  let F := fun i : Fin d => fun x => ‖partialDeriv i f x‖
  have hpt (x : E d) : ‖fderiv ℝ f x‖ ≤ ∑ i, F i x := by
    apply ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun i _ => norm_nonneg _)
    intro y
    let b := EuclideanSpace.basisFun (Fin d) ℝ
    conv_lhs => rw [← b.sum_repr y, _root_.map_sum]
    rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [map_smul, norm_smul, mul_comm, show b i = _ from EuclideanSpace.basisFun_apply _ _ i]
    exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le (b.repr y) i |>.trans_eq
      (b.repr.norm_map y)) (norm_nonneg _)
  have he : eLpNorm (fun x => ‖fderiv ℝ f x‖) 2 (volume.restrict Ω) ≤
      eLpNorm (∑ i, F i) 2 (volume.restrict Ω) := by
    apply eLpNorm_mono_ae_real (hf.1.continuous_fderiv (by simp)).norm.aestronglyMeasurable
    filter_upwards with x
    simpa only [norm_norm, Finset.sum_apply] using hpt x
  refine he.trans ((eLpNorm_sum_le one_le_two).trans ?_)
  refine le_trans (b := ∑ _ : Fin d, ENNReal.ofReal ‖w‖) ?_ (by simp)
  apply Finset.sum_le_sum
  intro i _
  have hd := (Lp.memLp (coord Ω (some i) w)).ae_eq (hf.2.2 i)
  unfold F
  rw [eLpNorm_norm _ hd.aestronglyMeasurable, ← eLpNorm_congr_ae (hf.2.2 i)]
  exact (ENNReal.le_ofReal_iff_toReal_le (Lp.eLpNorm_ne_top _) (norm_nonneg _)).mpr
    (norm_coord_le w _)

private def ray (f : E d → ℝ) (h : ℝ) (x v : E d) (s : ℝ) : ℝ :=
  fderiv ℝ f (x + (h * s) ^ 10 • v) ((10 * h * (h * s) ^ 9) • v)

private lemma ray_average {ν : Measure (E d)} [IsProbabilityMeasure ν]
    {a : E d} {r : ℝ} (hv : ∀ᵐ v ∂ν, v ∈ closedBall a r)
    {f : E d → ℝ} (hf : ContDiff ℝ ∞ f) (h : ℝ) (x : E d) :
    average ν (h ^ 10) f x - f x =
      ∫ s in Ioc (0 : ℝ) 1, ∫ v, ray f h x v s ∂ν := by
  let σ := volume.restrict (Ioc (0 : ℝ) 1)
  have hray : Continuous (uncurry (ray f h x)) := by
    apply Continuous.clm_apply
    · exact (hf.continuous_fderiv (by simp)).comp (by fun_prop)
    · fun_prop
  have hint : Integrable (uncurry (ray f h x)) (ν.prod σ) := by
    apply IntegrableOn.integrable_of_ae_notMem_eq_zero
      (hray.continuousOn.integrableOn_compact
        ((isCompact_closedBall a r).prod (isCompact_Icc (a := (0 : ℝ)) (b := 1))))
    have H : ∀ᵐ s ∂σ, s ∈ Icc (0 : ℝ) 1 := (ae_restrict_mem measurableSet_Ioc).mono
      fun _ hs => Ioc_subset_Icc_self hs
    filter_upwards [quasiMeasurePreserving_fst.ae hv, quasiMeasurePreserving_snd.ae H]
      with p hp hp' using fun hn => (hn ⟨hp, hp'⟩).elim
  have hi : Integrable (fun v => f (x + h ^ 10 • v)) ν := by
    have H : Continuous (fun v => f (x + h ^ 10 • v)) := hf.continuous.comp (by fun_prop)
    apply IntegrableOn.integrable_of_ae_notMem_eq_zero
      (H.continuousOn.integrableOn_compact (isCompact_closedBall a r))
    exact hv.mono fun _ hy hn => (hn hy).elim
  rw [← integral_integral_swap (f := ray f h x) hint]
  have he (v : E d) : ∫ s in Ioc (0 : ℝ) 1, ray f h x v s = f (x + h ^ 10 • v) - f x := by
    have H (s : ℝ) : HasDerivAt (fun s : ℝ => f (x + (h * s) ^ 10 • v))
        (ray f h x v s) s := by
      have Hs : HasDerivAt (fun s : ℝ => (h * s) ^ 10) (10 * h * (h * s) ^ 9) s := by
        convert! (((hasDerivAt_id' s).const_mul h).pow 10) using 1
        norm_num
        ring
      exact (hf.differentiable (by simp) (x + (h * s) ^ 10 • v)).hasFDerivAt.comp_hasDerivAt s
        ((Hs.smul_const v).const_add x)
    have hs : Continuous (ray f h x v) := by
      change Continuous (uncurry (ray f h x) ∘ fun s : ℝ => (v, s))
      exact hray.comp (continuous_const.prodMk continuous_id)
    rw [← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => H s) (hs.intervalIntegrable _ _)]
    simp
  change _ = ∫ v, (∫ s in Ioc (0 : ℝ) 1, ray f h x v s) ∂ν
  simp_rw [he]
  rw [integral_sub hi (integrable_const _)]
  simp [average]

private lemma ray_bound {ν : Measure (E d)} [IsProbabilityMeasure ν]
    {a : E d} {r : ℝ} (hv : ∀ᵐ v ∂ν, v ∈ closedBall a r)
    {f : E d → ℝ} (hf : ContDiff ℝ ∞ f) {h s : ℝ} (hh : 0 < h) (hs : s ∈ Ioc 0 1)
    {P : Set (E d)} (hp : Cone Ω P a r) (hr : h ^ 10 ≤ r) {x : E d} (hx : x ∈ Ω ∩ P) :
    ‖∫ v, ray f h x v s ∂ν‖ ≤ 10 * h * (h * s) ^ 9 * (‖a‖ + |r|) *
      average ν ((h * s) ^ 10) (Ω.indicator fun y => ‖fderiv ℝ f y‖) x := by
  let F := fun v : E d => ‖fderiv ℝ f (x + (h * s) ^ 10 • v)‖
  have hg : Continuous F := (hf.continuous_fderiv (by simp)).norm.comp (by fun_prop)
  have hm : Integrable F ν :=
    IntegrableOn.integrable_of_ae_notMem_eq_zero
      (hg.continuousOn.integrableOn_compact (isCompact_closedBall a r))
      (hv.mono fun _ hy hn => (hn hy).elim)
  have ht := mul_pos hh hs.1
  have hu : (h * s) ^ 10 ∈ Icc (0 : ℝ) r :=
    ⟨by positivity, (pow_le_pow_left₀ ht.le (mul_le_of_le_one_right hh.le hs.2) 10).trans hr⟩
  have he : average ν ((h * s) ^ 10) (Ω.indicator fun y => ‖fderiv ℝ f y‖) x = ∫ v, F v ∂ν := by
    refine integral_congr_ae ?_
    filter_upwards [hv] with v hv'
    exact indicator_of_mem (hp x hx v hv' _ hu) _
  rw [he, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hm.const_mul _) ?_
  filter_upwards [hv] with v hv'
  have hvle : ‖v‖ ≤ ‖a‖ + |r| := by
    have hvr : ‖v - a‖ ≤ r := by simpa [dist_eq_norm] using mem_closedBall.mp hv'
    linarith [norm_sub_norm_le v a, le_abs_self r]
  unfold ray
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_comm ‖fderiv ℝ f _‖]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hvle (by positivity)) (by positivity)

private lemma scale_cost (hd : d ≤ 3) {h s R : ℝ} (hh : h ∈ Ioc 0 1) (hs : s ∈ Ioc 0 1)
    (hR : 0 ≤ R) : (10 * h * (h * s) ^ 9 * R) * ((h * s) ^ (3 * d))⁻¹ ≤ 10 * h * R := by
  have hp := mul_pos hh.1 hs.1
  have hle := (mul_le_of_le_one_right hh.1.le hs.2).trans hh.2
  rw [← div_eq_mul_inv, div_le_iff₀ (pow_pos hp _), mul_right_comm (10 * h) R]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one hp.le hle (by omega : 3 * d ≤ 9))
    (mul_nonneg (by norm_num) hh.1.le)) hR

private lemma patch_error (hΩ : IsOpen Ω) (hd : d ≤ 3) {P : Set (E d)} (hm : MeasurableSet P)
    {a : E d} {r : ℝ} (hp : Cone Ω P a r) {ν : Measure (E d)} [IsProbabilityMeasure ν]
    (hv : ∀ᵐ v ∂ν, v ∈ closedBall a r) {ψ : E d → ℝ} (hψ : Measurable ψ)
    (he : ∀ t > 0, ∀ g, average ν t g = g ⋆[lsmul ℝ ℝ] mollifier ψ t)
    {h : ℝ} (hh : h ∈ Ioc 0 1) (hr : h ^ 10 ≤ r) {w : V Ω} {f : E d → ℝ}
    (hf : Represents w f) :
    eLpNorm (average ν (h ^ 10) f - f) 5 (volume.restrict (Ω ∩ P)) ≤
      ENNReal.ofReal (10 * h * (‖a‖ + |r|)) * eLpNorm ψ kernelExp volume *
        (d * ENNReal.ofReal ‖w‖) := by
  let μ := volume.restrict (Ω ∩ P)
  let σ : Measure ℝ := volume.restrict (Ioc 0 1)
  have : IsProbabilityMeasure σ := ⟨by simp [σ]⟩
  let G := fun x s => ∫ v, ray f h x v s ∂ν
  have hG : Measurable (uncurry G) := by
    have H : Continuous fun p : (E d × ℝ) × E d => ray f h p.1.1 p.2 p.1.2 := by
      apply Continuous.clm_apply
      · exact (hf.1.continuous_fderiv (by simp)).comp (by fun_prop)
      · fun_prop
    exact H.stronglyMeasurable.integral_prod_right'.measurable
  have hme : Measurable (average ν (h ^ 10) f) := by
    have H : Continuous fun p : E d × E d => f (p.1 + h ^ 10 • p.2) :=
      hf.1.continuous.comp (by fun_prop)
    exact H.stronglyMeasurable.integral_prod_right'.measurable
  refine average_bound (μ := μ) (ν := σ) hG (p := 5) (by norm_num) (by norm_num) ?_
    (hme.sub hf.1.continuous.measurable) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    let g := Ω.indicator (fun y => ‖fderiv ℝ f y‖)
    let K := 10 * h * (h * s) ^ 9 * (‖a‖ + |r|)
    have hK : 0 ≤ K := by have := hh.1; have := hs.1; unfold K; positivity
    have hg : Measurable g := (hf.1.continuous_fderiv (by simp)).norm.measurable.indicator
      hΩ.measurableSet
    have hle : ∀ᵐ x ∂μ, ‖G x s‖ ≤ K * ‖average ν ((h * s) ^ 10) g x‖ := by
      filter_upwards [ae_restrict_mem (hΩ.measurableSet.inter hm)] with x hx
      exact (ray_bound hv hf.1 hh.1 hs hp hr hx).trans
        (mul_le_mul_of_nonneg_left (Real.le_norm_self _) hK)
    refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul
      hG.of_uncurry_right.aestronglyMeasurable hle 5).trans ?_
    have h1 := (eLpNorm_restrict_le _ 5 volume (Ω ∩ P)).trans
      (smooth_bound hg hψ he (mul_pos hh.1 hs.1))
    refine (mul_le_mul_right h1 (ENNReal.ofReal K)).trans ?_
    rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul hK]
    exact mul_le_mul' (mul_le_mul_left (ENNReal.ofReal_le_ofReal
      (scale_cost hd hh hs (by positivity))) _) (derivative_norm hΩ hf)
  · filter_upwards with x
    rw [Pi.sub_apply, ray_average hv hf.1 h x]
    exact (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_eNorm_le_eLpNorm_one.trans
      (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num)))

/-! ### Finite spatial tests -/

private def testBound {ι : Type} [Fintype ι] (z : ι → V Ω) (w : V Ω) : ℝ :=
  ∑ j, |⟪coord Ω none (z j), coord Ω none w⟫|

private lemma testBound_nonneg {ι : Type} [Fintype ι] (z : ι → V Ω) (w : V Ω) :
    0 ≤ testBound z w := Finset.sum_nonneg fun _ _ => abs_nonneg _

private lemma testBound_continuous {ι : Type} [Fintype ι] (z : ι → V Ω) :
    Continuous (testBound z) := continuous_finsetSum _ fun _ _ =>
  (continuous_const.inner (coord Ω none).continuous).abs

private lemma kernel_family (hΩ : IsSmoothBoundedDomain Ω) {K : E d → ℝ} (hk : ContDiff ℝ ∞ K)
    (hc : HasCompactSupport K) : ∃ z : E d → V Ω, Continuous (fun x => coord Ω none (z x)) ∧
      ∀ (x : E d) (w : V Ω) (f : E d → ℝ), Represents w f →
        (Ω.indicator f ⋆[lsmul ℝ ℝ] K) x = ⟪coord Ω none (z x), coord Ω none w⟫ := by
  have hs (x : E d) : ContDiff ℝ ∞ (fun y => K (x - y)) :=
    hk.comp (contDiff_const.sub contDiff_id)
  choose z hz using fun x => smooth_energy hΩ.isBounded (hs x)
  refine ⟨z, ?_, ?_⟩
  · apply continuous_iff_continuousAt.mpr
    intro x
    let u := fun y => K (x - y)
    have hu : MemLp u 2 volume := (hs x).continuous.memLp_of_hasCompactSupport
      (hc.comp_homeomorph (Homeomorph.subLeft x))
    have hshift : Tendsto (fun y => x - y) (𝓝 x) (𝓝 0) := by
      have h : Continuous (fun y : E d => x - y) := by fun_prop
      simpa only [sub_self] using h.tendsto x
    have h := (shift_converges hu).comp hshift
    apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mpr
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le) ?_
    intro y
    refine le_trans ?_ (eLpNorm_restrict_le (fun t => u (t + (x - y)) - u t) 2 volume Ω)
    apply le_of_eq
    apply eLpNorm_congr_ae
    filter_upwards [(hz y).2.1, (hz x).2.1] with t hy hx
    simp only [Pi.sub_apply, u, hy, hx, show x - (t + (x - y)) = y - t by abel]
  · intro x w f hf
    rw [convolution_lsmul, L2.inner_def,
      ← integral_indicator hΩ.hasSmoothBoundary.isOpen.measurableSet]
    apply integral_congr_ae
    have ho := hΩ.hasSmoothBoundary.isOpen.measurableSet
    filter_upwards [(ae_restrict_iff' ho).mp (hz x).2.1, (ae_restrict_iff' ho).mp hf.2.1]
      with y hy hw
    by_cases h : y ∈ Ω <;> simp [h, smul_eq_mul, RCLike.inner_apply, hy, hw]

private lemma finite_evaluations (hΩ : IsSmoothBoundedDomain Ω) {K : E d → ℝ}
    (hk : ContDiff ℝ ∞ K) (hc : HasCompactSupport K) {ε : ℝ} (hε : 0 < ε) :
    ∃ (ι : Type) (_ : Fintype ι) (z : ι → V Ω), ∀ (w : V Ω) (f : E d → ℝ), Represents w f →
      eLpNorm (Ω.indicator f ⋆[lsmul ℝ ℝ] K) 5 (volume.restrict Ω) ≤
        ENNReal.ofReal (ε * ‖w‖ + testBound z w) := by
  classical
  obtain ⟨u, hu, he⟩ := kernel_family hΩ hk hc
  let μ := volume.restrict Ω
  have hm : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hΩ.isBounded.measure_lt_top.ne
  let M := μ.real univ ^ (1 / 5 : ℝ)
  have hM : 0 ≤ M := by unfold M; positivity
  let δ := ε / (M + 1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  let U := fun x => {y | dist (coord Ω none (u y)) (coord Ω none (u x)) < δ}
  have ho (x) : IsOpen (U x) := isOpen_lt (hu.dist continuous_const) continuous_const
  have hcov : closure Ω ⊆ ⋃ x, U x := fun x _ => mem_iUnion.mpr ⟨x, by simpa [U]⟩
  obtain ⟨s, hs⟩ := hΩ.isBounded.isCompact_closure.elim_finite_subcover U ho hcov
  let z := fun j : s => u j.val
  refine ⟨s, inferInstance, fun j => M • z j, fun w f hf => ?_⟩
  have hb : ∀ᵐ x ∂μ, ‖(Ω.indicator f ⋆[lsmul ℝ ℝ] K) x‖ ≤ δ * ‖w‖ + testBound z w := by
    filter_upwards [ae_restrict_mem hΩ.hasSmoothBoundary.isOpen.measurableSet] with x hx
    obtain ⟨y, hy⟩ := mem_iUnion.mp (hs (subset_closure hx))
    obtain ⟨hys, hxy⟩ := mem_iUnion.mp hy
    let j : s := ⟨y, hys⟩
    have hclose : ‖coord Ω none (u x) - coord Ω none (z j)‖ ≤ δ :=
      (dist_eq_norm _ _).symm.trans_le (le_of_lt hxy)
    have hsmall := (abs_real_inner_le_norm (coord Ω none (u x) - coord Ω none (z j))
      (coord Ω none w)).trans (mul_le_mul hclose (norm_coord_le w _) (norm_nonneg _) hδ.le)
    rw [inner_sub_left] at hsmall
    rw [he x w f hf, Real.norm_eq_abs]
    have hterm : |⟪coord Ω none (z j), coord Ω none w⟫| ≤ testBound z w :=
      Finset.single_le_sum (f := fun k => |⟪coord Ω none (z k), coord Ω none w⟫|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
    rw [abs_le] at hsmall hterm ⊢
    constructor <;> linarith
  have hc' : Continuous (Ω.indicator f ⋆[lsmul ℝ ℝ] K) := by
    have hmem := (Lp.memLp (coord Ω none w)).ae_eq hf.2.1
    have ho := hΩ.hasSmoothBoundary.isOpen.measurableSet
    exact (hc.contDiff_convolution_right (lsmul ℝ ℝ)
      (((memLp_indicator_iff_restrict ho.nullMeasurableSet).mpr hmem).locallyIntegrable
        one_le_two) hk).continuous
  refine (eLpNorm_le_of_ae_bound hc'.aestronglyMeasurable hb).trans ?_
  have ht : (μ univ) ^ (5 : ℝ≥0∞).toReal⁻¹ = ENNReal.ofReal M := by
    unfold M Measure.real
    rw [ENNReal.toReal_rpow, ENNReal.ofReal_toReal (ENNReal.rpow_ne_top_of_nonneg
      (by norm_num) (measure_ne_top _ _))]
    norm_num
  rw [ht, ← ENNReal.ofReal_mul hM]
  apply ENNReal.ofReal_le_ofReal
  have hz : testBound (fun j => M • z j) w = M * testBound z w := by
    simp only [testBound, map_smul, real_inner_smul_left, abs_mul, abs_of_nonneg hM,
      Finset.mul_sum]
  rw [hz, mul_add, ← mul_assoc]
  have hmδ : M * δ ≤ ε := by
    unfold δ
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith
  gcongr

private def PatchControl (Ω P : Set (E d)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (ι : Type) (_ : Fintype ι) (z : ι → V Ω),
    ∀ (w : V Ω) (f : E d → ℝ), Represents w f →
      eLpNorm f 5 (volume.restrict (Ω ∩ P)) ≤ ENNReal.ofReal (ε * ‖w‖ + testBound z w)

private lemma patch_control (hΩ : IsSmoothBoundedDomain Ω) (hd : d ≤ 3) {P : Set (E d)}
    (hm : MeasurableSet P) {a : E d} {r : ℝ} (hr : 0 < r) (hp : Cone Ω P a r) :
    PatchControl Ω P := by
  intro ε hε
  have ho := hΩ.hasSmoothBoundary.isOpen
  let b : ContDiffBump a := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  let ψ := b.normed volume
  have hs : tsupport ψ ⊆ closedBall a r := by unfold ψ; rw [b.tsupport_normed_eq]
  have hψ : ContDiff ℝ ∞ ψ := b.contDiff_normed
  have hψc : HasCompactSupport ψ := b.hasCompactSupport_normed
  have hψm : MemLp ψ kernelExp volume := hψ.continuous.memLp_of_hasCompactSupport hψc
  obtain ⟨ν, hν, hv, H⟩ := scaled_average hψ hψc b.nonneg_normed b.integral_normed hs
  let C := lpNorm ψ kernelExp volume
  have hc : Continuous (fun h : ℝ => (10 * h * (‖a‖ + |r|)) * C * d) := by fun_prop
  have ht : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioc 0 1 ∧ t ^ 10 ≤ r ∧
      10 * t * (‖a‖ + |r|) * C * d ≤ ε / 2 := by
    have he := (hc.tendsto 0).eventually (ge_mem_nhds (show 10 * (0 : ℝ) *
      (‖a‖ + |r|) * C * d < ε / 2 by simpa using half_pos hε))
    have he' := ((continuous_id.pow 10).tendsto (0 : ℝ)).eventually
      (ge_mem_nhds (show (0 : ℝ) ^ 10 < r by simpa))
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ge_mem_nhds zero_lt_one),
      mem_nhdsWithin_of_mem_nhds he, mem_nhdsWithin_of_mem_nhds he'] with t h1 h2 h3 h4
    exact ⟨⟨h1, h2⟩, h4, h3⟩
  obtain ⟨t, ht, htr, hsmall⟩ := ht.exists
  obtain ⟨hk, hkc, he⟩ := H _ (pow_pos ht.1 10)
  obtain ⟨ι, hi, z, hz⟩ := finite_evaluations hΩ hk hkc (half_pos hε)
  refine ⟨ι, hi, z, fun w f hf => ?_⟩
  let μ := volume.restrict (Ω ∩ P)
  have ha : eLpNorm (average ν (t ^ 10) f) 5 μ ≤
      ENNReal.ofReal (ε / 2 * ‖w‖ + testBound z w) := by
    have hsub : average ν (t ^ 10) f =ᵐ[μ] average ν (t ^ 10) (Ω.indicator f) := by
      filter_upwards [ae_restrict_mem (ho.measurableSet.inter hm)] with x hx
      apply integral_congr_ae
      filter_upwards [hv] with v hv'
      exact (indicator_of_mem (hp x hx v hv' _ ⟨pow_nonneg ht.1.le _, htr⟩) f).symm
    rw [eLpNorm_congr_ae hsub, he]
    exact (eLpNorm_mono_measure _ (Measure.restrict_mono inter_subset_left le_rfl)).trans
      (hz _ _ hf)
  have hb := patch_error ho hd hm hp hv hψ.continuous.measurable
    (fun s hs => (H s hs).2.2) ht htr hf
  let A := average ν (t ^ 10) f
  have hl : eLpNorm (A - f) 5 μ ≤ ENNReal.ofReal (ε / 2 * ‖w‖) := by
    refine hb.trans ?_
    have hC : 0 ≤ C := lpNorm_nonneg
    have hpos : 0 ≤ 10 * t * (‖a‖ + |r|) := by have := ht.1; positivity
    rw [← ofReal_lpNorm hψm, ← ENNReal.ofReal_natCast d, ← ENNReal.ofReal_mul hpos,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg d), ← ENNReal.ofReal_mul (mul_nonneg hpos hC),
      ← mul_assoc]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hsmall (norm_nonneg _))
  have had : eLpNorm f 5 μ ≤ eLpNorm A 5 μ + eLpNorm (A - f) 5 μ := by
    have h := eLpNorm_add_le (f := A) (g := -(A - f)) (μ := μ) (by norm_num : (1 : ℝ≥0∞) ≤ 5)
    rwa [eLpNorm_neg, ← sub_eq_add_neg, sub_sub_cancel] at h
  refine had.trans ((add_le_add ha hl).trans_eq ?_)
  have hn : 0 ≤ ε / 2 * ‖w‖ := by positivity
  rw [← ENNReal.ofReal_add (add_nonneg hn (testBound_nonneg z w)) hn]
  congr 1
  ring

private lemma PatchControl.union {P Q : Set (E d)} (hp : MeasurableSet P) (hq : MeasurableSet Q)
    (hP : PatchControl Ω P) (hQ : PatchControl Ω Q) : PatchControl Ω (P ∪ Q) := by
  intro ε hε
  obtain ⟨ι, hi, z, hz⟩ := hP (ε / 2) (half_pos hε)
  obtain ⟨κ, hk, y, hy⟩ := hQ (ε / 2) (half_pos hε)
  refine ⟨ι ⊕ κ, inferInstance, Sum.elim z y, fun w f hf => ?_⟩
  have hm : MeasurableSet (P ∪ Q) := hp.union hq
  let μ := volume.restrict Ω
  have ht : testBound (Sum.elim z y) w = testBound z w + testBound y w := by
    simp [testBound, Fintype.sum_sum_type]
  have hle : eLpNorm ((P ∪ Q).indicator f) 5 μ ≤
      eLpNorm (P.indicator f + (Q \ P).indicator f) 5 μ := by
    apply eLpNorm_mono_ae (hf.1.continuous.measurable.indicator hm).aestronglyMeasurable
    filter_upwards with x
    by_cases h : x ∈ P <;> by_cases h' : x ∈ Q <;> simp [h, h']
  rw [inter_comm Ω, ← Measure.restrict_restrict hm,
    ← eLpNorm_indicator_eq_eLpNorm_restrict hm.nullMeasurableSet, ht]
  refine hle.trans ((eLpNorm_add_le (by norm_num : (1 : ℝ≥0∞) ≤ 5)).trans ?_)
  rw [eLpNorm_indicator_eq_eLpNorm_restrict hp.nullMeasurableSet,
    eLpNorm_indicator_eq_eLpNorm_restrict (hq.diff hp).nullMeasurableSet]
  have hl := eLpNorm_mono_measure (p := 5) f
    (Measure.restrict_mono (show Q \ P ⊆ Q from sdiff_subset) (le_refl μ))
  refine le_trans (add_le_add le_rfl hl) ?_
  unfold μ
  rw [Measure.restrict_restrict hp, Measure.restrict_restrict hq, inter_comm P, inter_comm Q]
  refine (add_le_add (hz _ _ hf) (hy _ _ hf)).trans_eq ?_
  have hn : 0 ≤ ε / 2 * ‖w‖ := by positivity
  rw [← ENNReal.ofReal_add (add_nonneg hn (testBound_nonneg z w))
    (add_nonneg hn (testBound_nonneg y w))]
  congr 1
  ring

private lemma smooth_control (hΩ : IsSmoothBoundedDomain Ω) (hd : d ≤ 3) :
    PatchControl Ω (closure Ω) := by
  have h : ∃ P, closure Ω ⊆ P ∧ MeasurableSet P ∧ PatchControl Ω P := by
    refine patch_induction hΩ (P := fun s => ∃ P, s ⊆ P ∧ MeasurableSet P ∧ PatchControl Ω P)
      ?_ ?_ ?_ ?_
    · refine ⟨∅, Subset.rfl, MeasurableSet.empty, fun _ _ => ⟨Empty, inferInstance,
        fun _ => 0, fun _ _ _ => ?_⟩⟩
      simp
    · rintro s t h ⟨P, ht, hP⟩
      exact ⟨P, h.trans ht, hP⟩
    · rintro s t ⟨P, hs, hm, hP⟩ ⟨Q, ht, hn, hQ⟩
      exact ⟨P ∪ Q, union_subset_union hs ht, hm.union hn, hP.union hm hn hQ⟩
    · intro x a r hr hc
      exact ⟨ball x r, ball_subset_ball (half_le_self hr.le), measurableSet_ball,
        patch_control hΩ hd measurableSet_ball hr hc⟩
  obtain ⟨P, hs, _, hP⟩ := h
  intro ε hε
  obtain ⟨ι, hi, z, hz⟩ := hP ε hε
  exact ⟨ι, hi, z, fun w f hf => (eLpNorm_mono_measure _
    (Measure.restrict_mono (inter_subset_inter_right Ω hs) le_rfl)).trans (hz w f hf)⟩

/-- In dimension at most three, on a smooth bounded domain, the spatial `L⁵` seminorm is
controlled by any prescribed positive multiple of the energy norm plus finitely many
absolute spatial `L²` pairings with energy vectors. -/
public theorem finite_test_bound (hΩ : IsSmoothBoundedDomain Ω) (hd : d ≤ 3) {ε : ℝ}
    (hε : 0 < ε) : ∃ (ι : Type) (_ : Fintype ι) (z : ι → V Ω), ∀ w : V Ω,
      eLpNorm (coord Ω none w) 5 (volume.restrict Ω) ≤
        ENNReal.ofReal (ε * ‖w‖ + ∑ j, |⟪coord Ω none (z j), coord Ω none w⟫|) := by
  obtain ⟨ι, hi, z, hz⟩ := smooth_control hΩ hd ε hε
  refine ⟨ι, hi, z, fun w => ?_⟩
  obtain ⟨u, hu, hul⟩ := mem_closure_iff_seq_limit.mp (dense_smooth hΩ w)
  have he := ((coord Ω none).continuous.tendsto w).comp hul
  obtain ⟨n, hn, hl⟩ := (tendstoInMeasure_of_tendsto_Lp he).exists_seq_tendsto_ae
  have hlim := Lp.eLpNorm_lim_le_liminf_eLpNorm (p := 5)
    (fun j => Lp.aestronglyMeasurable (coord Ω none (u (n j)))) _ (Lp.aestronglyMeasurable _) hl
  let B := fun v => ENNReal.ofReal (ε * ‖v‖ + testBound z v)
  have hB : Continuous B := ENNReal.continuous_ofReal.comp
    ((continuous_const.mul continuous_norm).add (testBound_continuous z))
  have hb : Tendsto (fun j => B (u (n j))) atTop (𝓝 (B w)) :=
    (hB.tendsto _).comp (hul.comp hn.tendsto_atTop)
  refine hlim.trans (le_trans ?_ hb.limsup_eq.le)
  refine liminf_le_limsup_of_frequently_le ?_
  refine (Eventually.of_forall fun j => ?_).frequently
  obtain ⟨f, hf, -⟩ := hu (n j)
  have H := hz _ f hf
  rw [inter_eq_self_of_subset_left subset_closure, ← eLpNorm_congr_ae hf.2.1] at H
  exact H

private lemma fifth_bound (hΩ : IsSmoothBoundedDomain Ω) (hd : d ≤ 3) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : V Ω, eLpNorm (coord Ω none w) 5 (volume.restrict Ω) ≤
      ENNReal.ofReal (C * ‖w‖) := by
  obtain ⟨ι, hi, z, hz⟩ := finite_test_bound hΩ hd zero_lt_one
  refine ⟨1 + ∑ j, ‖z j‖, by positivity, fun w => (hz w).trans (ENNReal.ofReal_le_ofReal ?_)⟩
  rw [add_mul, Finset.sum_mul]
  exact add_le_add le_rfl (Finset.sum_le_sum fun j _ => (abs_real_inner_le_norm _ _).trans
    (mul_le_mul (norm_coord_le (z j) _) (norm_coord_le w _) (norm_nonneg _) (norm_nonneg _)))

/-- The value coordinate of the spatial energy space on a smooth bounded domain of
dimension at most three has a continuous linear lift to `L⁵` agreeing almost everywhere. -/
public theorem exists_fifth (hΩ : IsSmoothBoundedDomain Ω) (hd : d ≤ 3) :
    ∃ s : V Ω →L[ℝ] Lp ℝ 5 (volume.restrict Ω), ∀ w, s w =ᵐ[volume.restrict Ω] coord Ω none w := by
  obtain ⟨C, hC, h⟩ := fifth_bound hΩ hd
  let i := coord Ω none
  have hm (w : V Ω) : MemLp (i w) 5 (volume.restrict Ω) := (h w).trans_lt ENNReal.ofReal_lt_top
  let s : V Ω →ₗ[ℝ] Lp ℝ 5 (volume.restrict Ω) :=
    { toFun := fun w => (hm w).toLp (i w)
      map_add' := fun x y => by
        rw [← MemLp.toLp_add]
        exact MemLp.toLp_congr _ _ (by rw [map_add]; exact Lp.coeFn_add _ _)
      map_smul' := fun c x => by
        change _ = c • (hm x).toLp (i x)
        rw [← MemLp.toLp_const_smul]
        exact MemLp.toLp_congr _ _ (by rw [map_smul]; exact Lp.coeFn_smul _ _) }
  have hs (w : V Ω) : ‖s w‖ ≤ C * ‖w‖ := by
    change ‖(hm w).toLp (i w)‖ ≤ _
    rw [Lp.norm_toLp]
    exact (ENNReal.le_ofReal_iff_toReal_le (hm w).ne (by positivity)).mp (h w)
  exact ⟨s.mkContinuous C hs, fun w => (hm w).coeFn_toLp⟩

/-- On a smooth bounded domain of dimension at most three, any positive multiple of the
energy norm together with a finite sum of absolute spatial `L²` pairings against energy
vectors bounds the spatial `L²` norm, for a suitable choice of these vectors. -/
public theorem finite_test_two (hΩ : IsSmoothBoundedDomain Ω) (hd : d ≤ 3) {ε : ℝ}
    (hε : 0 < ε) : ∃ (ι : Type) (_ : Fintype ι) (z : ι → V Ω), ∀ w : V Ω,
      ‖coord Ω none w‖ ≤ ε * ‖w‖ + ∑ j, |⟪coord Ω none (z j), coord Ω none w⟫| := by
  let M := volume.real Ω ^ (3 / 10 : ℝ)
  have hM : 0 ≤ M := by unfold M; positivity
  let δ := ε / (M + 1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  obtain ⟨ι, hi, z, hz⟩ := finite_test_bound hΩ hd hδ
  refine ⟨ι, hi, fun j => M • z j, fun w => ?_⟩
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (show (2 : ℝ≥0∞) ≤ 5 by norm_num)
    (Lp.aestronglyMeasurable (coord Ω none w))
  norm_num at h
  have hm : volume Ω ≠ ⊤ := hΩ.isBounded.measure_lt_top.ne
  have hb := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 10) hm))
      (h.trans (mul_le_mul_left (hz w) _))
  have hn := testBound_nonneg z w
  change 0 ≤ ∑ j, |⟪coord Ω none (z j), coord Ω none w⟫| at hn
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ← ENNReal.toReal_rpow] at hb
  refine hb.trans ?_
  simp only [map_smul, real_inner_smul_left, abs_mul, abs_of_nonneg hM, ← Finset.mul_sum]
  have he : M * δ ≤ ε := by
    unfold δ
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith
  change (δ * ‖w‖ + _) * M ≤ _
  rw [mul_comm _ M, mul_add, ← mul_assoc]
  gcongr

private lemma pairing_L1 (hΩ : IsSmoothBoundedDomain Ω) (z : V Ω) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : V Ω, |⟪coord Ω none z, coord Ω none w⟫| ≤
      ε * ‖w‖ + C * ∫ x in Ω, |coord Ω none w x| := by
  obtain ⟨v, ⟨f, hf, -⟩, hv⟩ := (dense_smooth hΩ).exists_dist_lt z hε
  obtain ⟨C, hC⟩ := hΩ.isBounded.isCompact_closure.exists_bound_of_continuousOn
    (hf.1.continuous.continuousOn (s := closure Ω))
  have : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.mpr
    hΩ.isBounded.measure_lt_top.ne
  refine ⟨|C|, abs_nonneg _, fun w => ?_⟩
  have hn : |⟪coord Ω none (z - v), coord Ω none w⟫| ≤ ε * ‖w‖ := by
    rw [dist_eq_norm] at hv
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul
      ((norm_coord_le _ _).trans hv.le) (norm_coord_le w _) (norm_nonneg _) hε.le)
  have hl : |⟪coord Ω none v, coord Ω none w⟫| ≤ |C| * ∫ x in Ω, |coord Ω none w x| := by
    rw [L2.inner_def, ← integral_const_mul, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le
      (((Lp.memLp (coord Ω none w)).integrable one_le_two).abs.const_mul |C|) ?_
    filter_upwards [hf.2.1, ae_restrict_mem hΩ.hasSmoothBoundary.isOpen.measurableSet]
      with x he hx
    simp only [he, RCLike.inner_apply, conj_trivial, norm_mul, Real.norm_eq_abs]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right ((hC x (subset_closure hx)).trans (le_abs_self _))
      (abs_nonneg _)
  rw [map_sub, inner_sub_left] at hn
  rw [abs_le] at hn hl ⊢
  constructor <;> linarith

/-- On a smooth bounded domain of dimension at most three, the squared energy norm is
bounded by a fixed multiple of the sum of the squared spatial `L¹` norm and the squares
of the `L²` norms of the weak partial derivatives. -/
public theorem energy_bound_of_L1 (hΩ : IsSmoothBoundedDomain Ω) (hd : d ≤ 3) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : V Ω, ‖w‖ ^ 2 ≤ C *
      ((∫ x in Ω, |coord Ω none w x|) ^ 2 + ∑ i, ‖coord Ω (some i) w‖ ^ 2) := by
  obtain ⟨ι, hi, z, hz⟩ := finite_test_two hΩ hd (show (0 : ℝ) < 1 / 4 by norm_num)
  let δ : ℝ := (1 / 4) / (Fintype.card ι + 1)
  have hδ : 0 < δ := by unfold δ; positivity
  choose K hK B using fun j => pairing_L1 hΩ (z j) hδ
  let M := ∑ j, K j
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ => hK _
  refine ⟨4 * M ^ 2 + 2, by positivity, fun w => ?_⟩
  let I := ∫ x in Ω, |coord Ω none w x|
  let D := ∑ i : Fin d, ‖coord Ω (some i) w‖ ^ 2
  have hD : 0 ≤ D := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hn : (Fintype.card ι : ℝ) * δ ≤ 1 / 4 := by
    unfold δ
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith
  have h1 := (hz w).trans (add_le_add le_rfl (Finset.sum_le_sum fun j _ => B j w))
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← mul_assoc, ← Finset.sum_mul] at h1
  have h2 : ‖coord Ω none w‖ ≤ 1 / 2 * ‖w‖ + M * I := by
    change _ ≤ _ + (_ * ‖w‖ + M * I) at h1
    linarith [mul_le_mul_of_nonneg_right hn (norm_nonneg w)]
  have h3 := pow_le_pow_left₀ (norm_nonneg _) h2 2
  have h4 : ‖w‖ ^ 2 = ‖coord Ω none w‖ ^ 2 + D := norm_sq_energy w
  change ‖w‖ ^ 2 ≤ (4 * M ^ 2 + 2) * (I ^ 2 + D)
  nlinarith [sq_nonneg (1 / 2 * ‖w‖ - M * I), sq_nonneg I, mul_nonneg (sq_nonneg M) hD]

end Domains.Biology.CancerGenomics.FisherKPPWeakEvolution
