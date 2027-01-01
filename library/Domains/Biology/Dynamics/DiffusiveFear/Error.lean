/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.DiffusiveFear.Gaussian
public import MathlibExt.Analysis.PDE.HeatSmoothing
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Spatial integration of the two diffusion kernels

Integrating first in space lets us take the mass of the Gaussian before estimating
an improper time integral. In particular the error operator loses only a square
root of time. All bounds on input data are on the open domain, not its frontier.
-/

@[expose] public noncomputable section

namespace Domains.Biology.Dynamics.DiffusiveFear

open Set Filter Topology InnerProductSpace Metric Laplacian Real MeasureTheory
open scoped RealInnerProductSpace ContDiff
open MathlibExt.Analysis.PDE.HeatKernel

variable {n : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin n)
local notation "D" => fderiv ℝ
variable {Ω : Set (EuclideanSpace ℝ (Fin n))} {ρ f g : EuclideanSpace ℝ (Fin n) → ℝ}
  {d M t : ℝ} {x : EuclideanSpace ℝ (Fin n)}

/-- A scalar datum, measurable for restricted volume and bounded in norm by the
nonnegative number `M` at each point of `Ω`. -/
structure Data (Ω : Set X) (M : ℝ) (f : X → ℝ) : Prop where
  /-- Nonnegative bound. -/
  nonneg : 0 ≤ M
  /-- Measurability is only needed on the domain. -/
  meas : AEStronglyMeasurable f (volume.restrict Ω)
  /-- Pointwise bound. -/
  bound : ∀ x ∈ Ω, ‖f x‖ ≤ M

section Kernel

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
  {K : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → B}

/-- The action of a kernel at `t,x` on the input `f` by integration over `Ω`. -/
def act (Ω : Set X) (K : ℝ → X → X → B) (f : X → ℝ) (t : ℝ) (x : X) : B :=
  ∫ y in Ω, f y • K t x y

/-- Smoothness of a kernel at all triples with positive time. -/
def Regular (K : ℝ → X → X → B) : Prop := ∀ ⦃t⦄, 0 < t → ∀ x y, SmoothAt K t x y

/-- The spatial derivative of a regular kernel is regular. -/
lemma Regular.spatial (h : Regular K) : Regular (dx K) := fun _ ht x y => (h ht x y).dx

/-- The time derivative of a regular kernel is regular. -/
lemma Regular.temporal (h : Regular K) : Regular (fun t x y => deriv (fun s => K s x y) t) :=
  fun _ ht x y => (h ht x y).time

/-- At positive times a regular kernel depends continuously on its source. -/
private lemma Regular.source (h : Regular K) (ht : 0 < t) (x : X) : Continuous (K t x) := by
  refine continuous_iff_continuousAt.mpr fun y => ?_
  have hs := h ht x y
  unfold SmoothAt at hs
  exact hs.continuousAt.comp (f := fun z => (t,x,z)) (by fun_prop)

/-- A regular kernel is bounded on each product of a compact positive time interval
and two compact spatial sets. -/
private lemma Regular.bounds (h : Regular K) {a b : ℝ} (ha : 0 < a) {S T : Set X}
    (hs : IsCompact S) (hT : IsCompact T) : ∃ L : ℝ, ∀ t ∈ Icc a b, ∀ x ∈ S, ∀ y ∈ T,
      ‖K t x y‖ ≤ L := by
  have hc : ContinuousOn (fun p : ℝ × X × X => K p.1 p.2.1 p.2.2) (Icc a b ×ˢ S ×ˢ T) :=
    fun p hp => (ContDiffAt.continuousAt (h (ha.trans_le hp.1.1) p.2.1 p.2.2)).continuousWithinAt
  obtain ⟨L, hL⟩ := (isCompact_Icc.prod (hs.prod hT)).exists_bound_of_continuousOn hc
  exact ⟨L, fun t ht x hx y hy => hL (t,x,y) ⟨ht,hx,hy⟩⟩

namespace Collar

variable (c : Collar Ω ρ)

include c in
/-- By `isOpen_lt`, the strict sublevel set in a reflection collar is open. -/
lemma isOpen : IsOpen Ω := by rw [c.domain]; exact isOpen_lt c.smooth.continuous continuous_const

include c in
/-- A domain with a reflection collar has finite volume by `Bornology.IsBounded.measure_lt_top`. -/
lemma finite : volume Ω ≠ ⊤ :=
  (c.compact.isBounded.subset (subset_closure (s := Ω))).measure_lt_top.ne

include c in
/-- A bounded measurable datum times a regular kernel is integrable over the domain
at every observation point and every positive time. -/
lemma integrable (hk : Regular K) (hf : Data Ω M f) (ht : 0 < t) (x : X) :
    IntegrableOn (fun y => f y • K t x y) Ω := by
  have hk' := hk.source ht x
  obtain ⟨L, hL⟩ := c.compact.exists_bound_of_continuousOn hk'.continuousOn
  refine (integrableOn_const (C := M * L) c.finite).mono'
    (hf.meas.smul hk'.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem c.isOpen.measurableSet] with y hy
  rw [norm_smul]
  exact mul_le_mul (hf.bound _ hy) (hL _ (subset_closure hy)) (norm_nonneg _) hf.nonneg

include c in
/-- At positive time the action of a regular kernel is continuous under joint
convergence of time, observation point, and uniformly bounded measurable data
converging almost everywhere on `Ω`, along a countably generated filter. -/
lemma tendsto_act {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {u : ι → ℝ}
    {z : ι → X} {F : ι → X → ℝ} (hk : Regular K) (ht : 0 < t) (hu : Tendsto u l (𝓝 t))
    (hz : Tendsto z l (𝓝 x)) (hF : ∀ᶠ i in l, Data Ω M (F i))
    (hlim : ∀ᵐ y ∂volume.restrict Ω, Tendsto (fun i => F i y) l (𝓝 (f y))) :
    Tendsto (fun i => act Ω K (F i) (u i) (z i)) l (𝓝 (act Ω K f t x)) := by
  have ht' : 0 < t / 2 := by positivity
  have he := hu.eventually (Icc_mem_nhds (show t / 2 < t by linarith)
    (show t < t + 1 by linarith))
  obtain ⟨L, hL⟩ := hk.bounds (b := t + 1) ht' (isCompact_closedBall x 1) c.compact
  unfold act
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => M * L) ?_ ?_
    (integrableOn_const c.finite) ?_
  · filter_upwards [hF, he] with i hi hi'
    exact (c.integrable hk hi (ht'.trans_le hi'.1) _).aestronglyMeasurable
  · filter_upwards [hF, he, hz.eventually (closedBall_mem_nhds x zero_lt_one)] with i hi hs hx
    filter_upwards [ae_restrict_mem c.isOpen.measurableSet] with y hy
    rw [norm_smul]
    exact mul_le_mul (hi.bound _ hy) (hL _ hs _ hx _ (subset_closure hy)) (norm_nonneg _) hi.nonneg
  · filter_upwards [hlim] with y hy
    have hh := hk ht x y
    unfold SmoothAt at hh
    exact hy.smul (hh.continuousAt.tendsto.comp
      (hu.prodMk_nhds (hz.prodMk_nhds tendsto_const_nhds)))

include c in
/-- The spatial derivative of the action of a regular kernel on bounded measurable
data at positive time is the action of the differentiated kernel. -/
lemma act_space (hk : Regular K) (hf : Data Ω M f) (ht : 0 < t) (x : X) :
    HasFDerivAt (act Ω K f t) (act Ω (dx K) f t x) x := by
  obtain ⟨L, hL⟩ := hk.spatial.bounds (b := t) ht (isCompact_closedBall x 1) c.compact
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F := fun w y => f y • K t w y)
    (F' := fun w y => f y • dx K t w y) (bound := fun _ => M * L)
    (closedBall_mem_nhds x zero_lt_one) (Eventually.of_forall fun w =>
      (c.integrable hk hf ht w).aestronglyMeasurable) (c.integrable hk hf ht x)
    (c.integrable hk.spatial hf ht x).aestronglyMeasurable ?_ (integrableOn_const c.finite) ?_
  · filter_upwards [ae_restrict_mem c.isOpen.measurableSet] with y hy w hw
    rw [norm_smul]
    exact mul_le_mul (hf.bound _ hy) (hL _ ⟨le_rfl, le_rfl⟩ _ hw _ (subset_closure hy))
      (norm_nonneg _) hf.nonneg
  · exact Eventually.of_forall fun y w _ =>
      ((hk ht w y).space.differentiableAt (by simp)).hasFDerivAt.const_smul (f y)

include c in
/-- At positive time the action of a regular scalar kernel on bounded measurable data
can be differentiated in time under the integral. -/
lemma act_time {J : ℝ → X → X → ℝ} (hk : Regular J) (hf : Data Ω M f) (ht : 0 < t) (x : X) :
    HasDerivAt (fun s => act Ω J f s x)
      (act Ω (fun r w y => deriv (fun s => J s w y) r) f t x) t := by
  have ht' : 0 < t / 2 := by positivity
  obtain ⟨L, hL⟩ := hk.temporal.bounds (b := t + 1) ht'
    (isCompact_singleton (x := x)) c.compact
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun s y => f y • J s x y)
    (F' := fun s y => f y • deriv (fun r => J r x y) s) (bound := fun _ => M * L)
    (Icc_mem_nhds (show t / 2 < t by linarith) (show t < t + 1 by linarith)) ?_
    (c.integrable hk hf ht x) (c.integrable hk.temporal hf ht x).aestronglyMeasurable
    ?_ (integrableOn_const c.finite) ?_).2
  · filter_upwards [lt_mem_nhds ht] with s hs using (c.integrable hk hf hs x).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem c.isOpen.measurableSet] with y hy s hs
    rw [norm_smul]
    exact mul_le_mul (hf.bound _ hy) (hL _ hs _ rfl _ (subset_closure hy)) (norm_nonneg _) hf.nonneg
  · refine Eventually.of_forall fun y s hs => ?_
    have h := hk (ht'.trans_le hs.1) x y
    unfold SmoothAt at h
    have h' := h.comp (f := fun r => (r,x,y)) s (by fun_prop)
    exact (h'.differentiableAt (by simp)).hasDerivAt.const_smul (f y)

include c in
/-- On bounded measurable data the difference of the actions equals the action on
the difference for any regular kernel at positive times. -/
lemma act_sub (hk : Regular K) (hf : Data Ω M f) {N : ℝ} (hg : Data Ω N g)
    (ht : 0 < t) (x : X) : act Ω K f t x - act Ω K g t x = act Ω K (f - g) t x := by
  unfold act
  rw [← integral_sub (c.integrable hk hf ht x) (c.integrable hk hg ht x)]
  simp only [Pi.sub_apply, sub_smul]

include c in
/-- For data bounded by `M`, a pointwise norm majorant integrable on `Ω` bounds
the kernel action in norm by `M` times the integral of the majorant. -/
lemma act_le (hf : Data Ω M f) {b : X → ℝ} (hb : IntegrableOn b Ω)
    (h : ∀ y ∈ Ω, ‖K t x y‖ ≤ b y) : ‖act Ω K f t x‖ ≤ M * ∫ y in Ω, b y := by
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le (hb.const_mul M) ?_
  filter_upwards [ae_restrict_mem c.isOpen.measurableSet] with y hy
  rw [norm_smul]
  exact mul_le_mul (hf.bound y hy) (h y hy) (norm_nonneg _) hf.nonneg

end Collar
end Kernel

private lemma mass {h : ℝ} (hh : 0 < h) (x : X) :
    (∫ y in Ω, heatKernel X h (x - y)) ≤ 1 := by
  have h₁ : (∫ y, heatKernel X h (x - y)) = 1 := by
    rw [integral_sub_left_eq_self (heatKernel X h) volume x, integral_heatKernel hh]
  exact (setIntegral_le_integral ((integrable_heatKernel hh).comp_sub_left x)
    (Eventually.of_forall fun _ => (heatKernel_pos hh _).le)).trans_eq h₁

namespace Collar

variable (c : Collar Ω ρ)

/-- The action of the sum kernel at positive diffusivity and time has sup norm
at most twice the bound on the input, even for observations outside the closure. -/
lemma act_kernel_le (hd : 0 < d) (hf : Data Ω M f) (ht : 0 < t) (x : X) :
    ‖act Ω (c.kernel d) f t x‖ ≤ 2 * M := by
  have hh := mul_pos hd ht
  have hi := fun z : X => ((integrable_heatKernel hh).comp_sub_left z).integrableOn (s := Ω)
  refine (c.act_le hf ((hi x).add (hi (c.R x))) ?_).trans ?_
  · intro y _
    have h₁ := heatKernel_pos hh (x - y)
    have h₂ := heatKernel_pos hh (c.R x - y)
    simp only [kernel, direct, mirror, ite_eq_left ht, reflected, Pi.add_apply]
    rw [Real.norm_of_nonneg (add_nonneg h₁.le (mul_nonneg (c.rangeχ x).1 h₂.le))]
    exact add_le_add le_rfl (mul_le_of_le_one_left h₂.le (c.rangeχ x).2)
  · simp only [Pi.add_apply]
    rw [integral_add (hi x) (hi (c.R x)), mul_comm 2 M]
    exact mul_le_mul_of_nonneg_left (by linarith [mass (Ω := Ω) hh x, mass (Ω := Ω) hh (c.R x)])
      hf.nonneg

/-- For positive diffusivity, on `0 < t ≤ 1` and the closed domain, the action of
the defect kernel is bounded by `C / √t` times any bound on the input. -/
lemma act_error_le (hd : 0 < d) : ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Ioc (0 : ℝ) 1,
    ∀ x ∈ closure Ω, ∀ {M : ℝ} {f : X → ℝ}, Data Ω M f →
      ‖act Ω (c.error d) f t x‖ ≤ C / √t * M := by
  obtain ⟨C, hC, h⟩ := c.defect hd
  refine ⟨C, hC, fun t ht x hx M f hf => ?_⟩
  have hh := mul_pos zero_lt_two (mul_pos hd ht.1)
  have hi := ((integrable_heatKernel hh).comp_sub_left (c.R x)).integrableOn (s := Ω)
  refine (c.act_le hf (hi.const_mul (C / √t)) ?_).trans ?_
  · intro y hy
    rw [Real.norm_eq_abs, c.error_eq d ht.1]
    exact h t ht x hx y (subset_closure hy)
  · rw [integral_const_mul, mul_comm _ M]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity)
      (mass hh (c.R x))) hf.nonneg

/-- On a compact observation set, for positive diffusivity and `0 < t ≤ 1`, the
spatially differentiated sum kernel acts with bound `C / √t` on bounded data. -/
lemma act_gradient_le (hd : 0 < d) {S : Set X} (hs : IsCompact S) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Ioc (0 : ℝ) 1, ∀ x ∈ S, ∀ {M : ℝ} {f : X → ℝ}, Data Ω M f →
      ‖act Ω (dx (c.kernel d)) f t x‖ ≤ C / √t * M := by
  obtain ⟨C, hC, h⟩ := c.kernel_gradient hd hs
  refine ⟨2 * C, by positivity, fun t ht x hx M f hf => ?_⟩
  have hh := mul_pos zero_lt_two (mul_pos hd ht.1)
  have hi := fun z : X => ((integrable_heatKernel hh).comp_sub_left z).integrableOn (s := Ω)
  refine (c.act_le hf (((hi x).add (hi (c.R x))).const_mul (C / √t))
    (fun y _ => h t ht x hx y)).trans ?_
  simp only [Pi.add_apply]
  rw [integral_const_mul, integral_add (hi x) (hi (c.R x)), mul_comm _ M]
  apply mul_le_mul_of_nonneg_left _ hf.nonneg
  rw [show 2 * C / √t = C / √t * 2 by ring]
  exact mul_le_mul_of_nonneg_left (by linarith [mass (Ω := Ω) hh x, mass (Ω := Ω) hh (c.R x)])
    (by positivity)

/-- The differentiated sum kernel acting on bounded measurable data annihilates
the boundary normal at positive diffusivity and time. -/
lemma act_normal (hd : 0 < d) (hf : Data Ω M f) (ht : 0 < t) (hx : x ∈ frontier Ω) :
    act Ω (dx (c.kernel d)) f t x (gradient ρ x) = 0 := by
  have hk : Regular (c.kernel d) := fun _ h => c.smooth_kernel hd h
  unfold act
  rw [ContinuousLinearMap.integral_apply (c.integrable hk.spatial hf ht x)]
  simp only [smul_apply, c.kernel_normal hd ht hx, smul_zero, integral_zero]

include c in
/-- The Laplacian of the action of a regular scalar kernel on bounded measurable
data at positive times is obtained by integrating its spatial Laplacian. -/
private lemma act_lap {J : ℝ → X → X → ℝ} (hk : Regular J) (hf : Data Ω M f) (ht : 0 < t) (x : X) :
    Δ (act Ω J f t) x = act Ω (fun r w y => Δ (fun z => J r z y) w) f t x := by
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  have h₁ : D (act Ω J f t) = act Ω (dx J) f t := funext fun z => (c.act_space hk hf ht z).fderiv
  have h₂ := (c.act_space hk.spatial hf ht x).fderiv
  have hi := c.integrable hk.spatial.spatial hf ht x
  simp only [laplacian_eq_iteratedFDeriv_orthonormalBasis _ e, iteratedFDeriv_two_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, h₁, h₂]
  unfold act
  simp only [Finset.smul_sum]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [ContinuousLinearMap.integral_apply hi,
      ContinuousLinearMap.integral_apply (hi.apply_continuousLinearMap (e i))]
    rfl
  · exact fun i _ => (hi.apply_continuousLinearMap (e i)).apply_continuousLinearMap (e i)

include c in
/-- At any time, the direct action is whole-space heat convolution of the data
extended by zero, evaluated at diffusion time `d*t`. -/
lemma act_direct (d t : ℝ) (f : X → ℝ) :
    act Ω (direct d) f t = heatConvolution n (Ω.indicator f) (d * t) := by
  funext x
  unfold act heatConvolution
  rw [← integral_indicator c.isOpen.measurableSet]
  simp only [indicator_mul_left, direct, smul_eq_mul]

/-- On bounded measurable input at positive diffusivity and time, the action of
the sum kernel splits into the direct part and its weighted reflection. -/
lemma act_split (hd : 0 < d) (hf : Data Ω M f) (ht : 0 < t) (x : X) :
    act Ω (c.kernel d) f t x = act Ω (direct d) f t x + c.χ x * act Ω (direct d) f t (c.R x) := by
  have hk : Regular (direct (n := n) d) := fun _ h => smooth_direct hd h
  have hi := c.integrable hk hf ht x
  have hi' := (c.integrable hk hf ht (c.R x)).const_mul (c.χ x)
  unfold act
  rw [← integral_const_mul, ← integral_add hi hi']
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [kernel, mirror, ite_eq_left ht, reflected, direct, smul_eq_mul]
  ring

/-- At positive time and diffusivity, for bounded measurable data, the heat
operator applied to the sum kernel's action gives the defect kernel's action. -/
theorem act_equation (hd : 0 < d) (hf : Data Ω M f) (ht : 0 < t) (x : X) :
    HasDerivAt (fun s => act Ω (c.kernel d) f s x)
      (d * Δ (act Ω (c.kernel d) f t) x + act Ω (c.error d) f t x) t := by
  have hk : Regular (c.kernel d) := fun _ h => c.smooth_kernel hd h
  have herr : Regular (c.error d) := fun _ h _ _ => c.smooth_error hd (Or.inl h)
  have hl : Regular (fun r w y => Δ (fun z => c.kernel d r z y) w) :=
    fun _ h w y => (hk h w y).lap
  refine (c.act_time hk hf ht x).congr_deriv ?_
  rw [c.act_lap hk hf ht]
  unfold act
  rw [← integral_const_mul, ← integral_add ((c.integrable hl hf ht x).const_mul d)
    (c.integrable herr hf ht x)]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  have hd' : HasDerivAt (fun s => d * s) d t := by simpa using (hasDerivAt_id' t).const_mul d
  have hdir : HasDerivAt (fun s => direct d s x y)
      (Δ (heatKernel X (d * t)) (x - y) * d) t :=
    (heatKernel_hasDerivAt_time_eq_laplacian (mul_pos hd ht) (x - y)).comp t hd'
  have hm := c.smooth_mirror (x := x) (y := y) hd (Or.inl ht)
  have hmt : DifferentiableAt ℝ (fun s => c.mirror d s x y) t := by
    unfold SmoothAt at hm
    exact (hm.comp (f := fun s => (s,x,y)) t (by fun_prop)).differentiableAt (by simp)
  have ha := ((smooth_direct hd ht x y).space.of_le (show (2 : ℕ∞ω) ≤ ∞ by simp)).laplacian_add
    (hm.space.of_le (by simp))
  have hh : Δ (fun z => direct d t z y) x = Δ (heatKernel X (d * t)) (x - y) := by
    simp only [direct, laplacian_eq_iteratedFDeriv_stdOrthonormalBasis, iteratedFDeriv_comp_sub]
  simp only [smul_eq_mul, kernel, error]
  rw [(hdir.fun_add hmt.hasDerivAt).deriv,
    show Δ (fun z => direct d t z y + c.mirror d t z y) x = _ from ha, hh]
  ring

end Collar

end Domains.Biology.Dynamics.DiffusiveFear
