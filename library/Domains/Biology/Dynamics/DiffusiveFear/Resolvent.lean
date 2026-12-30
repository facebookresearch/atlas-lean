/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.DiffusiveFear.Trace
public import Domains.Biology.Dynamics.AllelopathicPhytoplanktonFear
import Domains.Biology.CancerGenomics.StochasticFreeBoundaryTumour
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
# The correction term on a short time interval

The unknown in the contraction is the source multiplied by the square root of time.
The error operator has the reciprocal square-root singularity in the time lag. The
product of the two singularities has bounded integral, independently of time.
-/

@[expose] public noncomputable section

namespace Domains.Biology.Dynamics.DiffusiveFear

open Set Filter Topology Metric Real MeasureTheory
open scoped NNReal ContDiff

variable {n : ℕ}
local notation "X" => EuclideanSpace ℝ (Fin n)
local notation "Y" => Fin 2 → ℝ
variable {Ω S : Set (EuclideanSpace ℝ (Fin n))} {ρ : EuclideanSpace ℝ (Fin n) → ℝ}
  {g : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} {d C M h t : ℝ} {x : EuclideanSpace ℝ (Fin n)}

/-- The product of the reciprocal square roots of `s` and `t - s`. -/
def weight (t s : ℝ) : ℝ := (√s)⁻¹ * (√(t - s))⁻¹

/-- By `integral_rpow`, for positive `t` the reciprocal square root on `(0,t)`
is integrable with integral `2√t`. -/
private lemma root_integral (ht : 0 < t) : IntegrableOn (fun s => (√s)⁻¹) (Ioo 0 t) ∧
    (∫ s in Ioo 0 t, (√s)⁻¹) = 2 * √t := by
  let p : ℝ := -(1 / 2)
  have h : -1 < p := by norm_num [p]
  have he : EqOn (fun s => (√s)⁻¹) (fun s => s ^ p) (Ioo 0 t) := by
    intro s hs
    change (√s)⁻¹ = s ^ p
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hs.1.le]
  rw [integrableOn_congr_fun he measurableSet_Ioo, setIntegral_congr_fun measurableSet_Ioo he]
  refine ⟨(intervalIntegral.integrableOn_Ioo_rpow_iff ht).mpr h, ?_⟩
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.le,
    integral_rpow (Or.inl h), show p + 1 = 1 / 2 by norm_num [p],
    Real.zero_rpow (by norm_num), Real.sqrt_eq_rpow]
  ring

/-- For positive `t`, the product of the two reciprocal square roots is integrable
on `(0,t)` and its integral is at most four. -/
lemma weight_integral (ht : 0 < t) : IntegrableOn (weight t) (Ioo 0 t) ∧
    (∫ s in Ioo 0 t, weight t s) ≤ 4 := by
  obtain ⟨hi,he⟩ := root_integral ht
  have hj : IntegrableOn (fun s => (√(t - s))⁻¹) (Ioo 0 t) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le ht.le] at hi ⊢
    simpa using (hi.comp_sub_left t).symm
  have hj' : (∫ s in Ioo 0 t, (√(t - s))⁻¹) = 2 * √t := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.le,
      intervalIntegral.integral_comp_sub_left (fun s => (√s)⁻¹), sub_self, sub_zero,
      intervalIntegral.integral_of_le ht.le, integral_Ioc_eq_integral_Ioo, he]
  have hm : Measurable (weight t) := by unfold weight; fun_prop
  have hbound : ∀ᵐ s ∂volume.restrict (Ioo 0 t), ‖weight t s‖ ≤
      (√t)⁻¹ * ((√s)⁻¹ + (√(t - s))⁻¹) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hs' := hs.1
    have hts := sub_pos.mpr hs.2
    unfold weight
    rw [Real.norm_of_nonneg (by positivity)]
    field_simp
    nlinarith [Real.sq_sqrt hs'.le, Real.sq_sqrt hts.le, Real.sq_sqrt ht.le,
      Real.sqrt_nonneg s, Real.sqrt_nonneg (t - s), Real.sqrt_nonneg t,
      mul_nonneg (Real.sqrt_nonneg s) (Real.sqrt_nonneg (t - s))]
  have hb := (hi.add hj).const_mul (√t)⁻¹
  have hw := hb.mono' hm.aestronglyMeasurable hbound
  refine ⟨hw, (integral_mono_ae hw hb (hbound.mono fun s hs =>
    (le_abs_self _).trans hs)).trans ?_⟩
  rw [integral_const_mul, integral_add' hi hj, he, hj']
  field_simp
  norm_num

/-- A scalar source on `(0,h]` times the closed domain, continuous there and
bounded in norm by `M / √t` with nonnegative `M`. -/
structure Source (Ω : Set X) (h M : ℝ) (g : ℝ → X → ℝ) : Prop where
  /-- Nonnegative size. -/
  nonneg : 0 ≤ M
  /-- Continuity excludes initial time. -/
  cont : ContinuousOn (Function.uncurry g) (Ioc 0 h ×ˢ closure Ω)
  /-- Weighted bound including the boundary. -/
  bound : ∀ t ∈ Ioc 0 h, ∀ x ∈ closure Ω, ‖g t x‖ ≤ M / √t

/-- For a source on an open domain, every positive time in its interval gives
bounded measurable data there with bound `M / √t`. -/
lemma Source.data (hg : Source Ω h M g) (ho : IsOpen Ω) (ht : t ∈ Ioc 0 h) :
    Data Ω (M / √t) (g t) := by
  exact ⟨div_nonneg hg.nonneg (Real.sqrt_nonneg _),
    ((hg.cont.uncurry_left _ ht).mono subset_closure).aestronglyMeasurable ho.measurableSet,
    fun x hx => hg.bound t ht x (subset_closure hx)⟩

section Time

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
  {K : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → B}

/-- Time convolution of the spatial action against a scalar source. -/
def past (Ω : Set X) (K : ℝ → X → X → B) (g : ℝ → X → ℝ) (t : ℝ) (x : X) :=
  ∫ s in Ioo 0 t, act Ω K (g s) (t - s) x

/-- Positive-time kernel estimates used in the correction: the kernel is regular
and its action at points of `S` costs at most `C / √t` times the data bound on `Ω`
for `0 < t ≤ 1`. -/
structure Estimate (Ω S : Set X) (K : ℝ → X → X → B) (C : ℝ) : Prop where
  /-- Joint smoothness at positive times. -/
  reg : Regular K
  /-- Nonnegative coefficient. -/
  nonneg : 0 ≤ C
  /-- Spatial integration bound. -/
  le : ∀ t ∈ Ioc (0 : ℝ) 1, ∀ x ∈ S, ∀ {M : ℝ} {f : X → ℝ}, Data Ω M f →
    ‖act Ω K f t x‖ ≤ C / √t * M

namespace Collar

variable (c : Collar Ω ρ)

/-- With positive diffusivity the sum kernel satisfies the inverse-root estimate with
coefficient two at every observation point. -/
lemma estimate_kernel (hd : 0 < d) (S : Set X) : Estimate Ω S (c.kernel d) 2 := by
  refine ⟨fun _ ht => c.smooth_kernel hd ht, by norm_num, fun t ht x _ M f hf => ?_⟩
  refine (c.act_kernel_le hd hf ht.1 x).trans (mul_le_mul_of_nonneg_right ?_ hf.nonneg)
  have hpos := ht.1
  have hle : √t ≤ 1 := by simpa using Real.sqrt_le_sqrt ht.2
  rw [le_div_iff₀ (by positivity)]
  linarith

/-- With positive diffusivity the defect kernel satisfies an inverse-root estimate
on the closed domain. -/
lemma estimate_error (hd : 0 < d) : ∃ C, Estimate Ω (closure Ω) (c.error d) C := by
  obtain ⟨A,hA,he⟩ := c.act_error_le hd
  exact ⟨A,fun _ ht _ _ => c.smooth_error hd (Or.inl ht),hA.le,he⟩

include c

private lemma past_continuous (hk : Regular K) (hg : Source Ω h M g) (ht : t ∈ Ioc 0 h) (x : X) :
    ContinuousOn (fun s => act Ω K (g s) (t - s) x) (Ioo 0 t) := by
  intro s hs
  have hs' : s ∈ Ioc 0 h := ⟨hs.1, hs.2.le.trans ht.2⟩
  refine c.tendsto_act (l := 𝓝[Ioo 0 t] s) (u := fun r => t - r) (z := fun _ => x)
    (F := g) (f := g s) (M := M / √(s / 2)) hk (sub_pos.mpr hs.2)
    (continuousWithinAt_const.sub continuousWithinAt_id) tendsto_const_nhds ?_ ?_
  · have hpos := hs.1
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (lt_mem_nhds (show s / 2 < s by linarith))] with r hr hr'
    have hd := hg.data c.isOpen (t := r) ⟨hr.1,hr.2.le.trans ht.2⟩
    exact ⟨div_nonneg hg.nonneg (Real.sqrt_nonneg _), hd.meas, fun y hy =>
      (hd.bound _ hy).trans (div_le_div_of_nonneg_left hg.nonneg (by positivity)
        (Real.sqrt_le_sqrt (le_of_lt hr')))⟩
  · filter_upwards [ae_restrict_mem c.isOpen.measurableSet] with y hy
    have hv : Tendsto (fun i => (i,y)) (𝓝[Ioo 0 t] s) (𝓝[Ioc 0 h ×ˢ closure Ω] (s,y)) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨(tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds tendsto_const_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with i hi
      exact ⟨⟨hi.1,hi.2.le.trans ht.2⟩,subset_closure hy⟩
    exact (hg.cont (s,y) ⟨hs',subset_closure hy⟩).tendsto.comp hv

/-- For `h ≤ 1`, an estimated kernel acting at lag `t - s` on the source at time
`s ∈ (0,t)` for `0 < t ≤ h` is bounded in norm on `S` by `C M` times the two-endpoint weight. -/
lemma past_bound (hk : Estimate Ω S K C) (hg : Source Ω h M g) (hh : h ≤ 1)
    (ht : t ∈ Ioc 0 h) (hx : x ∈ S) {s : ℝ} (hs : s ∈ Ioo 0 t) :
    ‖act Ω K (g s) (t - s) x‖ ≤ C * M * weight t s := by
  refine (hk.le _ ⟨sub_pos.mpr hs.2, (sub_le_self t hs.1.le).trans (ht.2.trans hh)⟩ x hx
    (hg.data c.isOpen ⟨hs.1,hs.2.le.trans ht.2⟩)).trans_eq ?_
  unfold weight
  ring

/-- Under the inverse-root estimate and source bound, the time integrand is
integrable at every `0 < t ≤ h ≤ 1` and `x ∈ S`. -/
lemma past_integrable (hk : Estimate Ω S K C) (hg : Source Ω h M g) (hh : h ≤ 1)
    (ht : t ∈ Ioc 0 h) (hx : x ∈ S) :
    IntegrableOn (fun s => act Ω K (g s) (t - s) x) (Ioo 0 t) := by
  exact ((weight_integral ht.1).1.const_mul (C * M)).mono'
    ((c.past_continuous hk.reg hg ht x).aestronglyMeasurable measurableSet_Ioo)
    ((ae_restrict_mem measurableSet_Ioo).mono fun _ hs => c.past_bound hk hg hh ht hx hs)

/-- For `0 < t ≤ h ≤ 1` and `x ∈ S`, time convolution of a kernel satisfying the
inverse-root estimate with a source of size `M` has norm at most `4 C M`. -/
lemma past_le (hk : Estimate Ω S K C) (hg : Source Ω h M g) (hh : h ≤ 1)
    (ht : t ∈ Ioc 0 h) (hx : x ∈ S) : ‖past Ω K g t x‖ ≤ 4 * C * M := by
  obtain ⟨hi,he⟩ := weight_integral ht.1
  refine (norm_integral_le_of_norm_le (hi.const_mul (C * M))
    ((ae_restrict_mem measurableSet_Ioo).mono fun _ hs => c.past_bound hk hg hh ht hx hs)).trans ?_
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left he (mul_nonneg hk.nonneg hg.nonneg)).trans_eq (by ring)

/-- For positive diffusivity, `0 < t ≤ h` and any observation point, time convolution
with the sum kernel has norm at most `4√t M` for a source of size `M`. -/
lemma past_kernel_le (hd : 0 < d) (hg : Source Ω h M g) (ht : t ∈ Ioc 0 h) (x : X) :
    ‖past Ω (c.kernel d) g t x‖ ≤ 4 * √t * M := by
  obtain ⟨hi,he⟩ := root_integral ht.1
  unfold past
  refine (norm_integral_le_of_norm_le (hi.const_mul (2 * M)) ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    refine (c.act_kernel_le hd (hg.data c.isOpen ⟨hs.1,hs.2.le.trans ht.2⟩)
      (sub_pos.mpr hs.2) _).trans_eq ?_
    ring
  · rw [integral_const_mul, he]; exact le_of_eq (by ring)

/-- For an estimated kernel, time convolution respects the difference of sources
on `S` for `0 < t ≤ h ≤ 1`. -/
private lemma past_sub (hk : Estimate Ω S K C) (hg : Source Ω h M g) {j : ℝ → X → ℝ} {N : ℝ}
    (hj : Source Ω h N j) (hh : h ≤ 1) (ht : t ∈ Ioc 0 h) (hx : x ∈ S) :
    past Ω K g t x - past Ω K j t x = past Ω K (g - j) t x := by
  unfold past
  rw [← integral_sub (c.past_integrable hk hg hh ht hx) (c.past_integrable hk hj hh ht hx)]
  refine setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
  have hs' : s ∈ Ioc 0 h := ⟨hs.1,hs.2.le.trans ht.2⟩
  exact c.act_sub hk.reg (hg.data c.isOpen hs') (hj.data c.isOpen hs') (sub_pos.mpr hs.2) x

omit c in
private lemma scale_past (ht : 0 < t) (K : ℝ → X → X → B) (g : ℝ → X → ℝ) (x : X) :
    past Ω K g t x = ∫ r in Ioo (0 : ℝ) 1, t • act Ω K (g (t * r)) (t - t * r) x := by
  unfold past
  rw [integral_smul, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le ht.le, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.smul_integral_comp_mul_left (fun s => act Ω K (g s) (t - s) x),
    mul_zero, mul_one]

/-- For `h ≤ 1`, convergence of a uniformly bounded family of weighted sources along
varying positive times at each interior spatial point gives convergence of the time
convolutions along varying positive times and observations in `S`. -/
private lemma tendsto_past {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {u : ι → ℝ} {z : ι → X} {F : ι → ℝ → X → ℝ}
    (hk : Estimate Ω S K C) (hh : h ≤ 1) (ht : t ∈ Ioc 0 h)
    (hu : Tendsto u l (𝓝 t)) (hz : Tendsto z l (𝓝 x))
    (he : ∀ᶠ i in l, u i ∈ Ioc 0 h ∧ z i ∈ S ∧ Source Ω h M (F i))
    (hlim : ∀ {v : ι → ℝ} {s : ℝ}, s ∈ Ioc 0 h → Tendsto v l (𝓝 s) →
      (∀ᶠ i in l, v i ∈ Ioc 0 h) → ∀ y ∈ Ω, Tendsto (fun i => F i (v i) y) l (𝓝 (g s y))) :
    Tendsto (fun i => past Ω K (F i) (u i) (z i)) l (𝓝 (past Ω K g t x)) := by
  have hscale : ∀ {b r : ℝ}, 0 < b → r ∈ Ioo (0 : ℝ) 1 → b * r ∈ Ioo 0 b := by
    intro b r hb hr
    exact ⟨mul_pos hb hr.1, mul_lt_of_lt_one_right hb hr.2⟩
  rw [scale_past ht.1]
  refine Tendsto.congr' (f₁ := fun i => ∫ r in Ioo (0 : ℝ) 1, u i •
    act Ω K (F i (u i * r)) (u i - u i * r) (z i)) ?_ ?_
  · filter_upwards [he] with i hi using (scale_past hi.1.1 K (F i) (z i)).symm
  refine tendsto_integral_filter_of_dominated_convergence (fun r => C * M * weight 1 r)
    ?_ ?_ ((weight_integral zero_lt_one).1.const_mul _) ?_
  · filter_upwards [he] with i hi
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
    exact continuousOn_const.smul ((c.past_continuous hk.reg hi.2.2 hi.1 (z i)).comp
      (continuousOn_const.mul continuousOn_id) (fun _ => hscale hi.1.1))
  · filter_upwards [he] with i hi
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    have hu' := hi.1.1
    rw [norm_smul, Real.norm_of_nonneg hu'.le]
    refine (mul_le_mul_of_nonneg_left
      (c.past_bound hk hi.2.2 hh hi.1 hi.2.1 (hscale hu' hr)) hu'.le).trans_eq ?_
    unfold weight
    rw [show u i - u i * r = u i * (1 - r) by ring,
      Real.sqrt_mul hu'.le, Real.sqrt_mul hu'.le]
    have hr0 := hr.1
    have hr1 := sub_pos.mpr hr.2
    field_simp
    rw [Real.sq_sqrt hu'.le]
    ring
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    have htr := hscale ht.1 hr
    have hs : t * r ∈ Ioc 0 h := ⟨htr.1, htr.2.le.trans ht.2⟩
    have hv := hu.mul_const r
    have hv' : ∀ᶠ i in l, u i * r ∈ Ioc 0 h := by
      filter_upwards [he] with i hi
      have h := hscale hi.1.1 hr
      exact ⟨h.1,h.2.le.trans hi.1.2⟩
    refine hu.smul (c.tendsto_act (F := fun i => F i (u i * r)) (f := g (t * r))
      (M := M / √(t * r / 2)) hk.reg (sub_pos.mpr htr.2) (hu.sub hv) hz ?_ ?_)
    · have hpos := htr.1
      filter_upwards [he,hv',hv.eventually (lt_mem_nhds (show t * r / 2 < t * r by linarith))]
        with i hi hi' hlow
      have hd := hi.2.2.data c.isOpen hi'
      exact ⟨div_nonneg hi.2.2.nonneg (Real.sqrt_nonneg _),hd.meas, fun y hy =>
        (hd.bound _ hy).trans (div_le_div_of_nonneg_left hi.2.2.nonneg (by positivity)
          (Real.sqrt_le_sqrt hlow.le))⟩
    · exact (ae_restrict_mem c.isOpen.measurableSet).mono (hlim hs hv hv')

/-- An estimated kernel convolved with a source on `0 < t ≤ h ≤ 1` is jointly
continuous on that time interval times its observation set. -/
lemma past_cont (hk : Estimate Ω S K C) (hg : Source Ω h M g) (hh : h ≤ 1) :
    ContinuousOn (Function.uncurry (past Ω K g)) (Ioc 0 h ×ˢ S) := by
  intro p hp
  refine c.tendsto_past (l := 𝓝[Ioc 0 h ×ˢ S] p) (g := g) (M := M) (F := fun _ => g)
    (u := Prod.fst) (z := Prod.snd) hk hh hp.1
    (continuous_fst.continuousWithinAt) (continuous_snd.continuousWithinAt)
    (eventually_mem_nhdsWithin.mono fun i hi => ⟨hi.1,hi.2,hg⟩) ?_
  intro v s hs hv hv' y hy
  exact (hg.cont (s,y) ⟨hs,subset_closure hy⟩).tendsto.comp (tendsto_nhdsWithin_iff.mpr
    ⟨hv.prodMk_nhds tendsto_const_nhds, hv'.mono fun _ h' => ⟨h',subset_closure hy⟩⟩)

end Collar
end Time

open Domains.Biology.Dynamics.AllelopathicPhytoplanktonFear (field)

/-- The two diffusivities, reaction coefficients and a common box height `L ≥ 1`.
All diffusivities and reaction coefficients are positive. -/
structure Model where
  /-- Diffusivities. -/
  d : Fin 2 → ℝ
  /-- Competition in the second equation. -/
  a : ℝ
  /-- Growth in the first equation. -/
  b : ℝ
  /-- Competition in the first equation. -/
  c : ℝ
  /-- Fear coefficient. -/
  k : ℝ
  /-- Toxin coefficient. -/
  m : ℝ
  /-- Upper bound of the invariant box. -/
  L : ℝ
  /-- Diffusion is strictly positive in both components. -/
  hd : ∀ i, 0 < d i
  /-- The five reaction coefficients are positive. -/
  pos : 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < k ∧ 0 < m
  /-- The box contains the unit square. -/
  one : 1 ≤ L

namespace Model

variable (p : Model)

/-- Componentwise clipping to the box `[0,L]²`. -/
def clip (z : Fin 2 → ℝ) (i : Fin 2) := max 0 (min p.L (z i))

/-- The reaction field evaluated at clipped arguments. -/
def reaction (z : Fin 2 → ℝ) : Fin 2 → ℝ := field p.a p.b p.c p.k p.m (p.clip z)

open Domains.Biology.CancerGenomics

/-- Each clipped coordinate belongs to `[0,L]` by `StochasticFreeBoundaryTumour.clip_mem`. -/
lemma clip_mem (z : Fin 2 → ℝ) (i : Fin 2) : p.clip z i ∈ Icc (0 : ℝ) p.L := by
  simpa only [clip, StochasticFreeBoundaryTumour.clip, min_comm] using
    StochasticFreeBoundaryTumour.clip_mem (zero_le_one.trans p.one) (z i)

/-- Clipping fixes states in `[0,L]²` by `StochasticFreeBoundaryTumour.clip_of_mem`. -/
lemma clip_eq {z : Fin 2 → ℝ} (hz : ∀ i, z i ∈ Icc 0 p.L) : p.clip z = z := by
  funext i
  simpa only [clip, StochasticFreeBoundaryTumour.clip, min_comm] using
    StochasticFreeBoundaryTumour.clip_of_mem (hz i)

/-- Clipping to `[0,L]²` does not increase distances in the maximum norm, by
`StochasticFreeBoundaryTumour.abs_clip_sub_clip_le` on each coordinate. -/
lemma clip_lip : LipschitzWith 1 p.clip := by
  apply LipschitzWith.mk_one
  intro z w
  rw [dist_eq_norm_sub, dist_eq_norm_sub, pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro i
  have h := StochasticFreeBoundaryTumour.abs_clip_sub_clip_le 0 p.L (z i) (w i)
  simp only [Pi.sub_apply, Real.norm_eq_abs, clip, min_comm,
    StochasticFreeBoundaryTumour.clip] at h ⊢
  exact h.trans (by simpa only [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (z - w) i)

/-- The clipped reaction is globally Lipschitz, and has a global norm bound. -/
lemma reaction_bounds : ∃ A : ℝ≥0, LipschitzWith A p.reaction ∧
    ∀ z, ‖p.reaction z‖ ≤ A * p.L := by
  let R : Set (Fin 2 → ℝ) := Icc 0 (fun _ => p.L)
  let F := field p.a p.b p.c p.k p.m
  have hc : ∀ z, p.clip z ∈ R := fun z =>
    ⟨fun i => (p.clip_mem z i).1, fun i => (p.clip_mem z i).2⟩
  have hL : 0 ≤ p.L := zero_le_one.trans p.one
  have hn : ∀ z ∈ R, 1 + p.k * z 0 ≠ 0 := by
    intro z hz
    have hk := p.pos.2.2.2.1
    have h₀ : 0 ≤ z 0 := hz.1 0
    positivity
  have hs : ContDiffOn ℝ 1 F R := by
    apply contDiffOn_pi.mpr
    intro i
    fin_cases i
    · change ContDiffOn ℝ 1 (fun z : Fin 2 → ℝ => p.b * z 0 * (1 - z 0 - p.c * z 1)) R
      fun_prop
    · change ContDiffOn ℝ 1 (fun z : Fin 2 → ℝ =>
        z 1 * (1 / (1 + p.k * z 0) - z 1 - p.a * z 0 - p.m * z 0 * z 1)) R
      fun_prop (disch := assumption)
  obtain ⟨A,ha⟩ := hs.exists_lipschitzOnWith one_ne_zero (convex_Icc _ _) isCompact_Icc
  refine ⟨A, LipschitzWith.of_dist_le_mul fun z w => ?_, fun z => ?_⟩
  · exact (ha.dist_le_mul _ (hc z) _ (hc w)).trans (mul_le_mul_of_nonneg_left
      (by simpa using p.clip_lip.dist_le_mul z w) A.coe_nonneg)
  · have h0 : (0 : Fin 2 → ℝ) ∈ R := ⟨le_rfl, fun _ => hL⟩
    have hF : F 0 = 0 := by ext i; fin_cases i <;> simp [F, field]
    have hb := ha.dist_le_mul _ (hc z) _ h0
    rw [hF, dist_zero_right, dist_zero_right] at hb
    refine hb.trans (mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg hL).mpr ?_) A.coe_nonneg)
    intro i
    rw [Real.norm_of_nonneg (p.clip_mem z i).1]
    exact (p.clip_mem z i).2

/-- Admissible initial states have bounded measurable components with values in
`[0,L]` at every point of the domain. -/
def Box (Ω : Set X) (f : X → Fin 2 → ℝ) : Prop :=
  ∀ i, Data Ω p.L (fun x => f x i) ∧ ∀ x ∈ Ω, 0 ≤ f x i

end Model

namespace Collar

variable (c : Collar Ω ρ) (p : Model)

/-- The state associated to initial data `f` and a two-component correction source `G`.
Its spatial argument is not restricted to the domain. -/
def state (f : X → Fin 2 → ℝ) (G : ℝ → X → Fin 2 → ℝ) (t : ℝ) (x : X) (i : Fin 2) :=
  act Ω (c.kernel (p.d i)) (fun y => f y i) t x +
    past Ω (c.kernel (p.d i)) (fun s y => G s y i) t x

/-- The clipped source equation on `(0,h] × closure Ω`, with `√t * ‖G t x i‖ ≤ B`
for each component `i`. -/
structure Corrects (h B : ℝ) (f : X → Fin 2 → ℝ) (G : ℝ → X → Fin 2 → ℝ) : Prop where
  /-- Each component is continuous away from time zero and bounded by `B / √t`. -/
  source : ∀ i, Source Ω h B (fun s y => G s y i)
  /-- The source compensates the initial and accumulated heat defects. -/
  eqn : ∀ t ∈ Ioc 0 h, ∀ x ∈ closure Ω, ∀ i, G t x i = p.reaction (c.state p f G t x) i -
    act Ω (c.error (p.d i)) (fun y => f y i) t x - past Ω (c.error (p.d i)) (fun s y => G s y i) t x

/-- A choice of corrections on a common positive time interval of length at most one
for all admissible initial data. The source bound is independent of the datum, and
positive-time evaluation of the corrected state is stable under almost everywhere
convergence of the data and joint convergence of the evaluation points. -/
structure Solver where
  /-- Length of the time interval. -/
  length : ℝ
  /-- The time interval is nontrivial and within the kernel estimates. -/
  small : length ∈ Ioc (0 : ℝ) 1
  /-- Common bound on the weighted sources. -/
  size : ℝ
  /-- Source for each datum. -/
  G : (X → Fin 2 → ℝ) → ℝ → X → Fin 2 → ℝ
  /-- The two corrections solve the source equation. -/
  solves : ∀ f, p.Box Ω f → c.Corrects p length size f (G f)
  /-- Stability at strictly positive time. -/
  stable : ∀ {f : X → Fin 2 → ℝ} {F : ℕ → X → Fin 2 → ℝ}, p.Box Ω f →
    (∀ j, p.Box Ω (F j)) → (∀ᵐ y ∂volume.restrict Ω, Tendsto (fun j => F j y) atTop (𝓝 (f y))) →
    ∀ {t : ℝ} {u : ℕ → ℝ} {x : X} {z : ℕ → X}, t ∈ Ioc 0 length → x ∈ closure Ω →
      (∀ j, u j ∈ Ioc 0 length ∧ z j ∈ closure Ω) → Tendsto u atTop (𝓝 t) →
      Tendsto z atTop (𝓝 x) → Tendsto (fun j => c.state p (F j) (G (F j)) (u j) (z j))
        atTop (𝓝 (c.state p f (G f) t x))

private abbrev Work (Ω : Set X) (h : ℝ) :=
  BoundedContinuousFunction ↥(Ioc 0 h ×ˢ closure Ω) (Fin 2 → ℝ)

private def force (W : Work Ω h) (s : ℝ) (y : X) (i : Fin 2) := by
  classical
  exact if h' : (s,y) ∈ Ioc 0 h ×ˢ closure Ω then W ⟨(s,y),h'⟩ i / √s else 0

private lemma force_source (W : Work Ω h) (i : Fin 2) :
    Source Ω h ‖W‖ (fun s y => force W s y i) := by
  refine ⟨norm_nonneg _, ?_, fun t ht x hx => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have h₁ : Continuous (fun q : ↥(Ioc 0 h ×ˢ closure Ω) => W q i) :=
      (continuous_apply i).comp W.continuous
    have h₂ : Continuous (fun q : ↥(Ioc 0 h ×ˢ closure Ω) => √q.1.1) := by fun_prop
    refine (h₁.div h₂ (fun q => (Real.sqrt_pos.mpr q.2.1.1).ne')).congr (fun q => ?_)
    simp [Function.uncurry, force, q.property]
  · have hp := ht.1
    have hq : (t,x) ∈ Ioc 0 h ×ˢ closure Ω := ⟨ht,hx⟩
    rw [force, dite_eq_left hq, norm_div, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact div_le_div_of_nonneg_right ((norm_le_pi_norm _ i).trans (W.norm_coe_le_norm _))
      (Real.sqrt_nonneg _)

private lemma force_sub (W Z : Work Ω h) (i : Fin 2) :
    Source Ω h ‖W - Z‖ ((fun s y => force W s y i) - (fun s y => force Z s y i)) := by
  have he : ((fun s y => force W s y i) - (fun s y => force Z s y i)) =
      fun s y => force (W - Z) s y i := by
    funext s y
    by_cases h' : (s,y) ∈ Ioc 0 h ×ˢ closure Ω <;> simp [force,h',sub_div]
  rw [he]
  exact force_source _ _

private structure Window where
  A : ℝ≥0
  lip : LipschitzWith A p.reaction
  bound : ∀ z, ‖p.reaction z‖ ≤ A * p.L
  E : Fin 2 → ℝ
  est : ∀ i, Estimate Ω (closure Ω) (c.error (p.d i)) (E i)
  len : ℝ
  short : len ∈ Ioc (0 : ℝ) 1
  cost : ∀ i, 4 * A * len + 4 * E i * √len ≤ 1 / 2

private lemma window_exists : Nonempty (c.Window p) := by
  obtain ⟨A,ha,hb⟩ := p.reaction_bounds
  choose E hE using fun i => c.estimate_error (p.hd i)
  have hev : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ i, 4 * (A : ℝ) * r + 4 * E i * √r ≤ 1 / 2 := by
    refine eventually_all.mpr fun i => ?_
    have h : Continuous (fun r => 4 * (A : ℝ) * r + 4 * E i * √r) := by fun_prop
    exact (h.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto.eventually
      (ge_mem_nhds (by simp))
  obtain ⟨r,hr,he⟩ := ((eventually_mem_set.mpr (Ioc_mem_nhdsGT zero_lt_one)).and hev).exists
  exact ⟨⟨A,ha,hb,E,hE,r,hr,he⟩⟩

namespace Window

variable {c : Collar Ω ρ} {p : Model}
  {f : EuclideanSpace ℝ (Fin n) → Fin 2 → ℝ}

private def step (w : Window c p) (f : X → Fin 2 → ℝ) (W : Work Ω w.len)
    (t : ℝ) (x : X) (i : Fin 2) :=
  √t * (p.reaction (c.state p f (force W) t x) i -
    act Ω (c.error (p.d i)) (fun y => f y i) t x -
    past Ω (c.error (p.d i)) (fun s y => force W s y i) t x)

private def radius (w : Window c p) : ℝ := w.A * p.L + ‖w.E‖ * p.L

private lemma step_cont (w : Window c p) (hf : p.Box Ω f) (W : Work Ω w.len) :
    ContinuousOn (Function.uncurry (w.step f W)) (Ioc 0 w.len ×ˢ closure Ω) := by
  let S := Ioc 0 w.len ×ˢ closure Ω
  have hact : ∀ K : ℝ → X → X → ℝ, Regular K → ∀ i,
      ContinuousOn (Function.uncurry (act Ω K (fun y => f y i))) S := by
    intro K hK i q hq
    exact c.tendsto_act (l := 𝓝[S] q) (F := fun _ y => f y i) (f := fun y => f y i)
      (u := Prod.fst) (z := Prod.snd) hK hq.1.1 continuous_fst.continuousWithinAt
      continuous_snd.continuousWithinAt (Eventually.of_forall fun _ => (hf i).1)
      (Eventually.of_forall fun _ => tendsto_const_nhds)
  have hu : ContinuousOn (Function.uncurry (c.state p f (force W))) S := by
    refine continuousOn_pi.mpr fun i => ?_
    have he := c.estimate_kernel (p.hd i) (closure Ω)
    exact (hact _ he.reg i).add (c.past_cont he (force_source W i) w.short.2)
  refine continuousOn_pi.mpr fun i => ?_
  have hG := (continuous_apply i).comp_continuousOn (w.lip.continuous.comp_continuousOn hu)
  exact continuous_fst.sqrt.continuousOn.mul ((hG.sub (hact _ (w.est i).reg i)).sub
    (c.past_cont (w.est i) (force_source W i) w.short.2))

private lemma step_bound (w : Window c p) (hf : p.Box Ω f) (W : Work Ω w.len) (ht : t ∈ Ioc 0 w.len)
    (hx : x ∈ closure Ω) : ‖w.step f W t x‖ ≤ w.radius + ‖W‖ / 2 := by
  have hL := zero_le_one.trans p.one
  have hA := w.A.coe_nonneg
  have ht' := ht.1
  have hle := ht.2.trans w.short.2
  refine (pi_norm_le_iff_of_nonneg (by unfold radius; positivity)).mpr fun i => ?_
  have hE := (w.est i).nonneg
  have he := (w.est i).le t ⟨ht.1,hle⟩ x hx (hf i).1
  have hh := c.past_le (w.est i) (force_source W i) w.short.2 ht hx
  have hcost : 4 * w.E i * √t ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ht.2) (by positivity : 0 ≤ 4 * w.E i)).trans
      ((le_add_of_nonneg_left (mul_nonneg (by positivity) w.short.1.le)).trans (w.cost i))
  have hen : w.E i ≤ ‖w.E‖ := by
    simpa [Real.norm_of_nonneg hE] using norm_le_pi_norm w.E i
  unfold step
  rw [norm_mul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  refine (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add
    ((norm_sub_le _ _).trans (add_le_add ((norm_le_pi_norm _ i).trans (w.bound _)) he)) hh))
      (Real.sqrt_nonneg _)).trans ?_
  rw [mul_add, mul_add, show √t * (w.E i / √t * p.L) = w.E i * p.L by field_simp]
  unfold radius
  linarith [mul_le_of_le_one_left (mul_nonneg hA hL) (Real.sqrt_le_one.mpr hle),
    mul_le_mul_of_nonneg_right hen hL, mul_le_mul_of_nonneg_right hcost (norm_nonneg W)]

private def update (w : Window c p) (hf : p.Box Ω f) (W : Work Ω w.len) : Work Ω w.len :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun q : ↥(Ioc 0 w.len ×ˢ closure Ω) => w.step f W q.1.1 q.1.2) (w.step_cont hf W).domRestrict
    (w.radius + ‖W‖ / 2) (fun q => w.step_bound hf W q.2.1 q.2.2)

private lemma state_dist (w : Window c p) (f : X → Fin 2 → ℝ) (W Z : Work Ω w.len)
    (ht : t ∈ Ioc 0 w.len) (hx : x ∈ closure Ω) :
    ‖c.state p f (force W) t x - c.state p f (force Z) t x‖ ≤ 4 * √t * ‖W - Z‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  simp only [Pi.sub_apply, state, add_sub_add_left_eq_sub]
  rw [c.past_sub (c.estimate_kernel (p.hd i) (closure Ω)) (force_source W i)
    (force_source Z i) w.short.2 ht hx]
  exact c.past_kernel_le (p.hd i) (force_sub W Z i) ht x

private lemma contract (w : Window c p) (hf : p.Box Ω f) :
    ContractingWith (1 / 2) (w.update hf) := by
  refine ⟨by norm_num, lipschitzWith_iff_norm_sub_le.mpr fun W Z => ?_⟩
  rw [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
  refine (BoundedContinuousFunction.norm_le (by positivity)).mpr ?_
  rintro ⟨⟨t,x⟩,ht,hx⟩
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  change ‖w.step f W t x i - w.step f Z t x i‖ ≤ _
  have hu := w.state_dist f W Z ht hx
  have hg := (norm_le_pi_norm (p.reaction (c.state p f (force W) t x) -
    p.reaction (c.state p f (force Z) t x)) i).trans ((w.lip.norm_sub_le _ _).trans
    (mul_le_mul_of_nonneg_left hu w.A.coe_nonneg))
  have he := c.past_le (w.est i) (force_sub W Z i) w.short.2 ht hx
  rw [← c.past_sub (w.est i) (force_source W i) (force_source Z i) w.short.2 ht hx] at he
  unfold step
  rw [← mul_sub, sub_sub_sub_comm, sub_sub_sub_cancel_right, norm_mul,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  refine (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add hg he))
    (Real.sqrt_nonneg _)).trans ?_
  have hA := w.A.coe_nonneg
  have hE := (w.est i).nonneg
  have hcost : 4 * w.A * t + 4 * w.E i * √t ≤ 1 / 2 := by
    refine le_trans ?_ (w.cost i)
    gcongr <;> exact ht.2
  calc
    _ = (4 * w.A * (√t) ^ 2 + 4 * w.E i * √t) * ‖W - Z‖ := by ring
    _ ≤ _ := by rw [Real.sq_sqrt ht.1.le]; exact mul_le_mul_of_nonneg_right hcost (norm_nonneg _)

private def fixed (w : Window c p) (f : X → Fin 2 → ℝ) : Work Ω w.len := by
  classical
  exact if hf : p.Box Ω f then ContractingWith.fixedPoint _ (w.contract hf) else 0

private lemma fixed_correct (w : Window c p) (hf : p.Box Ω f) :
    c.Corrects p w.len (2 * w.radius) f (force (w.fixed f)) := by
  have hL := zero_le_one.trans p.one
  have hpos : 0 ≤ w.radius := by unfold radius; positivity
  let W := w.fixed f
  have hw : w.update hf W = W := by
    simp only [W, fixed, dite_eq_left hf]
    exact (w.contract hf).fixedPoint_isFixedPt
  have hn : ‖W‖ ≤ 2 * w.radius := by
    have hb : ‖w.update hf W‖ ≤ w.radius + ‖W‖ / 2 :=
      (BoundedContinuousFunction.norm_le (by positivity)).mpr fun q =>
        w.step_bound hf W q.2.1 q.2.2
    rw [hw] at hb
    linarith
  constructor
  · intro i
    have hg := force_source W i
    exact ⟨by positivity,hg.cont,fun s hs y hy => (hg.bound s hs y hy).trans
      (div_le_div_of_nonneg_right hn (Real.sqrt_nonneg _))⟩
  · intro t ht x hx i
    have hq : (t,x) ∈ Ioc 0 w.len ×ˢ closure Ω := ⟨ht,hx⟩
    have he : w.step f W t x i = W ⟨(t,x),hq⟩ i :=
      congrArg (fun V : Work Ω w.len => V ⟨(t,x),hq⟩ i) hw
    change force W t x i = _
    rw [force, dite_eq_left hq, ← he, step, mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr ht.1).ne']

private lemma approx_bound (w : Window c p) (hf : p.Box Ω f) (k : ℕ) :
    ‖(w.update hf)^[k] 0‖ ≤ 2 * w.radius := by
  have hL := zero_le_one.trans p.one
  have hpos : 0 ≤ w.radius := by unfold radius; positivity
  induction k with
  | zero => simpa using mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hpos
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
    intro q
    exact (w.step_bound hf _ q.2.1 q.2.2).trans (by linarith)

private lemma approx_dist (w : Window c p) (hf : p.Box Ω f) (k : ℕ)
    (ht : t ∈ Ioc 0 w.len) (hx : x ∈ closure Ω) :
    dist (c.state p f (force ((w.update hf)^[k] 0)) t x)
      (c.state p f (force (w.fixed f)) t x) ≤ 16 * w.radius * (1 / 2 : ℝ) ^ k := by
  have he : ‖w.update hf 0‖ ≤ 2 * w.radius := w.approx_bound hf 1
  have hl := (w.contract hf).apriori_dist_iterate_fixedPoint_le 0 k
  rw [dist_zero_left, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] at hl
  rw [dist_eq_norm_sub]
  refine (w.state_dist f _ _ ht hx).trans ?_
  rw [fixed, dite_eq_left hf, ← dist_eq_norm_sub]
  have h₁ : √t ≤ 1 := Real.sqrt_le_one.mpr (ht.2.trans w.short.2)
  refine (mul_le_mul (mul_le_mul_of_nonneg_left h₁ (by norm_num : (0:ℝ) ≤ 4)) hl
    dist_nonneg (by positivity)).trans ?_
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, div_div_eq_mul_div, div_one]
  linarith [mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ (1 / 2 : ℝ) ^ k)]

private lemma approx_stable (w : Window c p) {F : ℕ → X → Fin 2 → ℝ} (hf : p.Box Ω f)
    (hF : ∀ j, p.Box Ω (F j))
    (ha : ∀ᵐ y ∂volume.restrict Ω, Tendsto (fun j => F j y) atTop (𝓝 (f y))) (k : ℕ)
    {u : ℕ → ℝ} {z : ℕ → X} (ht : t ∈ Ioc 0 w.len)
    (he : ∀ᶠ j in atTop, u j ∈ Ioc 0 w.len ∧ z j ∈ closure Ω)
    (hu : Tendsto u atTop (𝓝 t)) (hz : Tendsto z atTop (𝓝 x)) :
    Tendsto (fun j => c.state p (F j) (force ((w.update (hF j))^[k] 0)) (u j) (z j)) atTop
      (𝓝 (c.state p f (force ((w.update hf)^[k] 0)) t x)) := by
  let W := fun k j => (w.update (hF j))^[k] 0
  let Z := fun k => (w.update hf)^[k] 0
  have hinit : ∀ {s : ℝ} {v : ℕ → ℝ} {y : X} {a : ℕ → X},
      0 < s → Tendsto v atTop (𝓝 s) → Tendsto a atTop (𝓝 y) →
      ∀ (K : ℝ → X → X → ℝ), Regular K → ∀ i,
        Tendsto (fun j => act Ω K (fun b => F j b i) (v j) (a j)) atTop
          (𝓝 (act Ω K (fun b => f b i) s y)) := by
    intro s v y a hs hv hy K hk i
    refine c.tendsto_act (F := fun j b => F j b i) (M := p.L) hk hs hv hy
      (Eventually.of_forall fun j => (hF j i).1) ?_
    filter_upwards [ha] with b hb using tendsto_pi_nhds.mp hb i
  let J := fun k : ℕ => ∀ {s : ℝ} {v : ℕ → ℝ}, s ∈ Ioc 0 w.len → Tendsto v atTop (𝓝 s) →
    (∀ᶠ j in atTop, v j ∈ Ioc 0 w.len) → ∀ y ∈ Ω, ∀ i,
    Tendsto (fun j => force (W k j) (v j) y i) atTop (𝓝 (force (Z k) s y i))
  have hpast : ∀ k, J k → ∀ {s : ℝ} {v : ℕ → ℝ} {y : X} {a : ℕ → X},
      s ∈ Ioc 0 w.len → Tendsto v atTop (𝓝 s) → Tendsto a atTop (𝓝 y) →
      (∀ᶠ j in atTop, v j ∈ Ioc 0 w.len ∧ a j ∈ closure Ω) →
      ∀ {K : ℝ → X → X → ℝ} {C}, Estimate Ω (closure Ω) K C → ∀ i,
        Tendsto (fun j => past Ω K (fun r b => force (W k j) r b i) (v j) (a j)) atTop
          (𝓝 (past Ω K (fun r b => force (Z k) r b i) s y)) := by
    intro k hj s v y a hs hv hy hev K C hk i
    refine c.tendsto_past (F := fun j r b => force (W k j) r b i) (M := 2 * w.radius)
      hk w.short.2 hs hv hy ?_ (fun hs hv hev b hb => hj hs hv hev b hb i)
    filter_upwards [hev] with j hj'
    have hb := w.approx_bound (hF j) k
    have hw := force_source (W k j) i
    exact ⟨hj'.1,hj'.2,hw.nonneg.trans hb,hw.cont,fun r hr b hb' => (hw.bound r hr b hb').trans
      (div_le_div_of_nonneg_right hb (Real.sqrt_nonneg _))⟩
  have hstate : ∀ k, J k → ∀ {s : ℝ} {v : ℕ → ℝ} {y : X} {a : ℕ → X},
      s ∈ Ioc 0 w.len → Tendsto v atTop (𝓝 s) → Tendsto a atTop (𝓝 y) →
      (∀ᶠ j in atTop, v j ∈ Ioc 0 w.len ∧ a j ∈ closure Ω) →
        Tendsto (fun j => c.state p (F j) (force (W k j)) (v j) (a j)) atTop
          (𝓝 (c.state p f (force (Z k)) s y)) := by
    intro k hj s v y a hs hv hy hev
    refine tendsto_pi_nhds.mpr fun i => ?_
    have hk := c.estimate_kernel (p.hd i) (closure Ω)
    exact (hinit hs.1 hv hy _ hk.reg i).add (hpast k hj hs hv hy hev hk i)
  have iter : ∀ m, J m := by
    intro m
    induction m with
    | zero =>
      intro s v hs hv hev y hy i
      simp [force,W,Z]
    | succ m ih =>
      intro s v hs hv hev y hy i
      have hy' := subset_closure hy
      have hev' := hev.mono fun _ h => And.intro h hy'
      have hz' : Tendsto (fun _ : ℕ => y) atTop (𝓝 y) := tendsto_const_nhds
      have hu' := hstate m ih hs hv hz' hev'
      have hG := (tendsto_pi_nhds.mp (w.lip.continuous.continuousAt.tendsto.comp hu') i)
      have hh := (hG.sub (hinit hs.1 hv hz' _ (w.est i).reg i)).sub
        (hpast m ih hs hv hz' hev' (w.est i) i)
      have heq : ∀ {b : X → Fin 2 → ℝ} (hb : p.Box Ω b) (V : Work Ω w.len) {r : ℝ},
          r ∈ Ioc 0 w.len → force (w.update hb V) r y i = p.reaction (c.state p b (force V) r y) i -
            act Ω (c.error (p.d i)) (fun z => b z i) r y -
            past Ω (c.error (p.d i)) (fun s z => force V s z i) r y := by
        intro b hb V r hr
        rw [force, dite_eq_left (show (r,y) ∈ Ioc 0 w.len ×ˢ closure Ω from ⟨hr,hy'⟩)]
        change w.step b V r y i / √r = _
        rw [step,mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr hr.1).ne']
      rw [show Z (m + 1) = w.update hf (Z m) from Function.iterate_succ_apply' _ _ _,
        heq hf _ hs]
      refine hh.congr' ?_
      filter_upwards [hev] with j hj
      rw [show W (m + 1) j = w.update (hF j) (W m j) from Function.iterate_succ_apply' _ _ _,
        heq (hF j) _ hj]
      rfl
  exact hstate k (iter k) ht hu hz he

private lemma stable (w : Window c p) {F : ℕ → X → Fin 2 → ℝ} (hf : p.Box Ω f)
    (hF : ∀ j, p.Box Ω (F j))
    (ha : ∀ᵐ y ∂volume.restrict Ω, Tendsto (fun j => F j y) atTop (𝓝 (f y)))
    {u : ℕ → ℝ} {z : ℕ → X} (ht : t ∈ Ioc 0 w.len) (hx : x ∈ closure Ω)
    (he : ∀ j, u j ∈ Ioc 0 w.len ∧ z j ∈ closure Ω)
    (hu : Tendsto u atTop (𝓝 t)) (hz : Tendsto z atTop (𝓝 x)) :
    Tendsto (fun j => c.state p (F j) (force (w.fixed (F j))) (u j) (z j)) atTop
      (𝓝 (c.state p f (force (w.fixed f)) t x)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hε3 : 0 < ε / 3 := by positivity
  have hlim : Tendsto (fun k : ℕ => 16 * w.radius * (1 / 2 : ℝ) ^ k) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).const_mul (16 * w.radius)
  obtain ⟨k,hk⟩ := (hlim.eventually (gt_mem_nhds hε3)).exists
  have hv := w.approx_stable hf hF ha k ht (Eventually.of_forall he) hu hz
  filter_upwards [Metric.tendsto_nhds.mp hv _ hε3] with j hj
  have h₁ := (w.approx_dist (hF j) k (he j).1 (he j).2).trans_lt hk
  have h₂ := (w.approx_dist hf k ht hx).trans_lt hk
  rw [dist_comm] at h₁
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add h₁ ((dist_triangle _ _ _).trans_lt
    (add_lt_add hj h₂))).trans_eq (by ring))

end Window

/-- Every model with its positive coefficients and box height admits a common short-time
correction solver on a domain with reflection collar. -/
theorem solver_exists : Nonempty (c.Solver p) := by
  obtain ⟨w⟩ := c.window_exists p
  exact ⟨⟨w.len,w.short,2 * w.radius,fun f => force (w.fixed f),fun _ hf => w.fixed_correct hf,
    fun hf hF ha _ _ _ _ ht hx he hu hz => w.stable hf hF ha ht hx he hu hz⟩⟩

end Collar

end Domains.Biology.Dynamics.DiffusiveFear
