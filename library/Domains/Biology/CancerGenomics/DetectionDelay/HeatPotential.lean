/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.DetectionDelay.KernelEstimates
import MathlibExt.Analysis.Integration.LeibnizRectangle
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform convergence of local heat potentials

Separate a short initial interval of the time integral and use the integrable Gaussian
bound there. At larger lags the kernels are bounded on a compact set, so differences
are controlled by the integrated absolute differences of the data. This proves uniform
convergence without assuming continuity of their pointwise limits.
-/

open MeasureTheory Real Set Filter Topology
open MathlibExt.Analysis.PDE.HeatKernel

namespace Domains.Biology.CancerGenomics.DetectionDelay

@[expose] public noncomputable section

variable {a b c d t T S D δ M : ℝ}

/-- `intervalIntegral.tendsto_integral_filter_of_dominated_convergence` on `[a,b]`
for eventually continuous, uniformly bounded integrands converging pointwise to zero. -/
private theorem dct_zero {ι : Type*} {L : Filter ι} [L.IsCountablyGenerated]
    {F : ι → ℝ → ℝ} (hab : a ≤ b) (C : ℝ)
    (hF : ∀ᶠ i in L, ContinuousOn (F i) (Icc a b) ∧ ∀ y ∈ Icc a b, |F i y| ≤ C)
    (hp : ∀ y ∈ Icc a b, Tendsto (fun i => F i y) L (𝓝 0)) :
    Tendsto (fun i => ∫ y in a..b, F i y) L (𝓝 0) := by
  have h := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (F := F) (f := fun _ => (0 : ℝ)) (μ := volume) (a := a) (b := b) (fun _ => C)
    (hF.mono fun i hi => (intervalIntegrable_iff.mp
      (hi.1.intervalIntegrable_of_Icc hab)).aestronglyMeasurable)
    (hF.mono fun i hi => ae_of_all _ fun y hy => by
      rw [uIoc_of_le hab] at hy
      rw [Real.norm_eq_abs]
      exact hi.2 y (Ioc_subset_Icc_self hy)) intervalIntegrable_const
    (ae_of_all _ fun y hy => by
      rw [uIoc_of_le hab] at hy
      exact hp y (Ioc_subset_Icc_self hy))
  simpa using h

private theorem convolve_cont {f g : ℝ → ℝ → ℝ} (j : Bool) (hab : a ≤ b)
    (hD : 0 < D) {x : ℝ} (ht : 0 ≤ t)
    (hf : ContinuousOn (Function.uncurry f) (Icc 0 T ×ˢ Icc a b))
    (hg : ContinuousOn (Function.uncurry g) (Icc 0 T ×ˢ Icc a b)) :
    ContinuousOn (fun s => convolve j a b (D * (s - t)) x (f s) (g s)) (Ioc t T) := by
  have hm : MapsTo (Prod.swap : ℝ × ℝ → ℝ × ℝ) (Icc a b ×ˢ Ioc t T) (Icc 0 T ×ˢ Icc a b) :=
    fun _ h => ⟨⟨ht.trans h.2.1.le, h.2.2⟩, h.1⟩
  exact intervalIntegral.continuousOn_integral_on_rectangle (s := Ioc t T)
    (f := fun y s => pairing j (D * (s - t)) (x - y) (f s y) (g s y)) hab
    (pairing_continuous j (u := fun z : ℝ × ℝ => D * (z.2 - t)) (z := fun z => x - z.1)
      (by fun_prop) (by fun_prop) (fun _ h => mul_pos hD (sub_pos.mpr h.2.1))
      (hf.comp continuous_swap.continuousOn hm) (hg.comp continuous_swap.continuousOn hm))

/-- Data for the Gaussian evolution from a terminal slice and a source on a rectangle.
The second source is paired with the spatial derivative of the kernel. -/
structure HeatData where
  /-- The terminal datum. -/
  terminal : ℝ → ℝ
  /-- The coefficient of the kernel. -/
  source : ℝ → ℝ → ℝ
  /-- The coefficient of the first spatial derivative of the kernel. -/
  flux : ℝ → ℝ → ℝ

/-- The terminal datum and both sources are continuous and bounded by `M` (the sources
in the sum of absolute values); the flux is supported at distance at least `δ` from
every point in `I`. All requirements concern only the given rectangle. -/
structure HeatData.Regular (u : HeatData) (a b T M δ : ℝ) (I : Set ℝ) : Prop where
  terminal : ContinuousOn u.terminal (Icc a b)
  source : ContinuousOn (Function.uncurry u.source) (Icc 0 T ×ˢ Icc a b)
  flux : ContinuousOn (Function.uncurry u.flux) (Icc 0 T ×ˢ Icc a b)
  terminal_le : ∀ y ∈ Icc a b, |u.terminal y| ≤ M
  bound : ∀ s ∈ Icc 0 T, ∀ y ∈ Icc a b, |u.source s y| + |u.flux s y| ≤ M
  gap : ∀ x ∈ I, ∀ s ∈ Icc 0 T, ∀ y ∈ Icc a b, u.flux s y ≠ 0 → δ ≤ |x - y|

/-- The spatial convolution of the two sources at time `s`, evaluated at `(t,x)`.
The Boolean selects the value or its first spatial derivative. -/
def HeatData.term (u : HeatData) (j : Bool) (D a b t x s : ℝ) :=
  convolve j a b (D * (s - t)) x (u.source s) (u.flux s)

/-- The terminal average plus the time integral of the source convolutions, with the
kernel orders selected by `j`. -/
def HeatData.potential (u : HeatData) (j : Bool) (D a b T t x : ℝ) :=
  convolve j a b (D * (T - t)) x u.terminal 0 + ∫ s in t..T, u.term j D a b t x s

variable {I : Set ℝ} {u : HeatData} {x : ℝ}

private theorem term_le (hu : u.Regular a b T M δ I) (j : Bool) (hab : a ≤ b)
    (hD : 0 < D) (hm : 0 ≤ M) (hd : 0 < δ) (hx : x ∈ I) (ht : 0 ≤ t)
    {s : ℝ} (hs : s ∈ Ioc t T) :
    ‖u.term j D a b t x s‖ ≤ M * kernelScale δ (D * (s - t)) := by
  have hs' : s ∈ Icc 0 T := ⟨ht.trans hs.1.le, hs.2⟩
  rw [Real.norm_eq_abs]
  exact convolve_bound j hab (mul_pos hD (sub_pos.mpr hs.1)) hd hm
    (hu.bound s hs') (hu.gap x hx s hs')

private theorem term_int (hu : u.Regular a b T M δ I) (j : Bool) (hab : a ≤ b)
    (hD : 0 < D) (hm : 0 ≤ M) (hd : 0 < δ) (hx : x ∈ I) (ht : t ∈ Icc 0 T) :
    IntervalIntegrable (u.term j D a b t x) volume t T := by
  apply ((scale_integrable hD δ ht.2).const_mul M).mono_fun'
  · rw [uIoc_of_le ht.2]
    exact (convolve_cont j hab hD ht.1 hu.source hu.flux).aestronglyMeasurable measurableSet_Ioc
  · rw [uIoc_of_le ht.2]
    exact ae_restrict_of_forall_mem measurableSet_Ioc fun _ hs =>
      term_le hu j hab hD hm hd hx ht.1 hs

/-- For `D > 0`, `a ≤ b` and `x` in the interior of `I`, the first spatial derivative
of the order-zero potential of continuous data bounded by `M ≥ 0` with flux separated
by `δ > 0` equals the order-one potential at every `0 ≤ t < T`. -/
theorem HeatData.potential_deriv (hu : u.Regular a b T M δ I) (hab : a ≤ b)
    (hD : 0 < D) (hm : 0 ≤ M) (hd : 0 < δ) (hx : I ∈ 𝓝 x) (ht : t ∈ Ico 0 T) :
    HasDerivAt (u.potential false D a b T t) (u.potential true D a b T t x) x := by
  have hti := mem_Icc_of_Ico ht
  have hi (z) (hz : z ∈ I) (j) := term_int hu j hab hD hm hd hz hti
  have d : HasDerivAt (fun z => ∫ s in t..T, u.term false D a b t z s)
      (∫ s in t..T, u.term true D a b t x s) x := by
    refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := u.term false D a b t) (F' := u.term true D a b t)
      (bound := fun s => M * kernelScale δ (D * (s - t))) hx ?_
      (hi x (mem_of_mem_nhds hx) false) ?_ ?_ ((scale_integrable hD δ ht.2.le).const_mul M) ?_).2
    · filter_upwards [hx] with z hz
      exact (intervalIntegrable_iff.mp (hi z hz false)).aestronglyMeasurable
    · exact (intervalIntegrable_iff.mp (hi x (mem_of_mem_nhds hx) true)).aestronglyMeasurable
    · rw [uIoc_of_le ht.2.le]
      exact ae_of_all _ fun _ hs _ hz => term_le hu true hab hD hm hd hz ht.1 hs
    · rw [uIoc_of_le ht.2.le]
      filter_upwards with s hs z _
      have hs' : s ∈ Icc 0 T := ⟨ht.1.trans hs.1.le, hs.2⟩
      exact convolve_deriv hab (mul_pos hD (sub_pos.mpr hs.1)) z
        (hu.source.uncurry_left _ hs') (hu.flux.uncurry_left _ hs')
  exact (convolve_deriv hab (mul_pos hD (sub_pos.mpr ht.2)) x hu.terminal
    (continuousOn_const (c := (0 : ℝ)))).add d

private theorem parameter_convolve {l r z h : ℝ} (hab : a ≤ b) (hh : 0 < h)
    (hz : z ∈ Ioo l r) (x : ℝ) {f g df dg : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (Function.uncurry f) (Icc l r ×ˢ Icc a b))
    (hg : ContinuousOn (Function.uncurry g) (Icc l r ×ˢ Icc a b))
    (hdf : ContinuousOn (Function.uncurry df) (Icc l r ×ˢ Icc a b))
    (hdg : ContinuousOn (Function.uncurry dg) (Icc l r ×ˢ Icc a b))
    (hd : ∀ p ∈ Icc l r, ∀ y ∈ Icc a b, HasDerivAt (fun q => f q y) (df p y) p ∧
      HasDerivAt (fun q => g q y) (dg p y) p) :
    HasDerivAt (fun q => convolve false a b h x (f q) (g q))
      (convolve false a b h x (df z) (dg z)) z := by
  let F := fun (f g : ℝ → ℝ → ℝ) y q => pairing false h (x - y) (f q y) (g q y)
  have hm : MapsTo (Prod.swap : ℝ × ℝ → ℝ × ℝ) (Icc a b ×ˢ Icc l r) (Icc l r ×ˢ Icc a b) :=
    fun _ h => ⟨h.2, h.1⟩
  have hc {f g : ℝ → ℝ → ℝ} (hf : ContinuousOn (Function.uncurry f) (Icc l r ×ˢ Icc a b))
      (hg : ContinuousOn (Function.uncurry g) (Icc l r ×ˢ Icc a b)) :
      ContinuousOn (Function.uncurry (F f g)) (Icc a b ×ˢ Icc l r) :=
    pairing_continuous false (u := fun _ => h) (z := fun p : ℝ × ℝ => x - p.1)
      continuousOn_const (by fun_prop) (fun _ _ => hh) (hf.comp continuous_swap.continuousOn hm)
      (hg.comp continuous_swap.continuousOn hm)
  apply HasDerivWithinAt.hasDerivAt _ (Icc_mem_nhds hz.1 hz.2)
  refine intervalIntegral.hasDerivWithinAt_integral_on_rectangle hab (hc hf hg) (hc hdf hdg)
    (fun y hy p hp => ?_) (mem_Icc_of_Ioo hz)
  obtain ⟨h1, h2⟩ := hd p hp y hy
  exact ((h1.const_mul (heatKernel ℝ h (x - y))).add
    (h2.const_mul (heatKernelDx h (x - y)))).hasDerivWithinAt

/-- Take `D > 0`, `a ≤ b`, `x ∈ I`, `0 ≤ t < T`, `M ≥ 0` and `δ > 0`.
The order-zero potential may be differentiated with respect to an external
parameter in the interior of `[l,r]`, provided the parameter derivatives have
the same uniform regularity and separation and all data are jointly continuous in
parameter and space for each time. No mixed derivative in time is required. -/
theorem HeatData.potential_param {l r z : ℝ} {U V : ℝ → HeatData} (hab : a ≤ b)
    (hD : 0 < D) (hm : 0 ≤ M) (hd : 0 < δ) (hx : x ∈ I) (ht : t ∈ Ico 0 T) (hz : z ∈ Ioo l r)
    (hu : ∀ p ∈ Icc l r, (U p).Regular a b T M δ I)
    (hv : ∀ p ∈ Icc l r, (V p).Regular a b T M δ I)
    (hc : ∀ W ∈ ({U, V} : Set (ℝ → HeatData)),
      ContinuousOn (fun q : ℝ × ℝ => (W q.1).terminal q.2) (Icc l r ×ˢ Icc a b) ∧
      ∀ s ∈ Icc 0 T, ContinuousOn (fun q : ℝ × ℝ => (W q.1).source s q.2) (Icc l r ×ˢ Icc a b) ∧
        ContinuousOn (fun q : ℝ × ℝ => (W q.1).flux s q.2) (Icc l r ×ˢ Icc a b))
    (hdp : ∀ p ∈ Icc l r, ∀ y ∈ Icc a b,
      HasDerivAt (fun q => (U q).terminal y) ((V p).terminal y) p ∧
      ∀ s ∈ Icc 0 T, HasDerivAt (fun q => (U q).source s y) ((V p).source s y) p ∧
        HasDerivAt (fun q => (U q).flux s y) ((V p).flux s y) p) :
    HasDerivAt (fun p => (U p).potential false D a b T t x)
      ((V z).potential false D a b T t x) z := by
  have hz' := mem_Icc_of_Ioo hz
  have hnh := Icc_mem_nhds hz.1 hz.2
  have hc₁ := hc U (by simp)
  have hc₂ := hc V (by simp)
  have hi {p} (hp : p ∈ Icc l r) := term_int (hu p hp) false hab hD hm hd hx (mem_Icc_of_Ico ht)
  have H (s : ℝ) (hs : s ∈ Ioc t T) (p : ℝ) (hp : p ∈ Ioo l r) :
      HasDerivAt (fun q => (U q).term false D a b t x s)
        ((V p).term false D a b t x s) p := by
    have hs' : s ∈ Icc 0 T := ⟨ht.1.trans hs.1.le, hs.2⟩
    exact parameter_convolve (f := fun q => (U q).source s) (g := fun q => (U q).flux s)
      (df := fun q => (V q).source s) (dg := fun q => (V q).flux s) hab
      (mul_pos hD (sub_pos.mpr hs.1)) hp x (hc₁.2 s hs').1 (hc₁.2 s hs').2
      (hc₂.2 s hs').1 (hc₂.2 s hs').2 (fun p hp y hy => (hdp p hp y hy).2 s hs')
  have d : HasDerivAt (fun p => ∫ s in t..T, (U p).term false D a b t x s)
      (∫ s in t..T, (V z).term false D a b t x s) z := by
    refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun p => (U p).term false D a b t x) (F' := fun p => (V p).term false D a b t x)
      (bound := fun s => M * kernelScale δ (D * (s - t))) (Ioo_mem_nhds hz.1 hz.2) ?_
      (hi hz') ?_ ?_ ((scale_integrable hD δ ht.2.le).const_mul M) ?_).2
    · filter_upwards [hnh] with p hp
      exact (intervalIntegrable_iff.mp (hi hp)).aestronglyMeasurable
    · exact (intervalIntegrable_iff.mp (term_int (hv z hz') false hab hD hm hd hx
        (mem_Icc_of_Ico ht))).aestronglyMeasurable
    · rw [uIoc_of_le ht.2.le]
      exact ae_of_all _ fun _ hs p hp =>
        term_le (hv p (mem_Icc_of_Ioo hp)) false hab hD hm hd hx ht.1 hs
    · rw [uIoc_of_le ht.2.le]
      exact ae_of_all _ H
  have H₀ := parameter_convolve (f := fun q => (U q).terminal) (g := fun _ => 0)
    (df := fun q => (V q).terminal) (dg := fun _ => 0) hab (mul_pos hD (sub_pos.mpr ht.2))
    hz x hc₁.1 continuousOn_const hc₂.1 continuousOn_const
    (fun p hp y hy => ⟨(hdp p hp y hy).1, hasDerivAt_const _ _⟩)
  exact H₀.add d

private def discrepancy (u v : HeatData) (s y : ℝ) :=
  |u.source s y - v.source s y| + |u.flux s y - v.flux s y| + |u.terminal y - v.terminal y|

private def deviation (u v : HeatData) (a b s : ℝ) := ∫ y in a..b, discrepancy u v s y

variable {v : HeatData}

private theorem discrepancy_cont (hu : u.Regular a b T M δ I) (hv : v.Regular a b T M δ I) :
    ContinuousOn (Function.uncurry (discrepancy u v)) (Icc 0 T ×ˢ Icc a b) := by
  exact (((hu.source.sub hv.source).abs).add (hu.flux.sub hv.flux).abs).add
    ((hu.terminal.sub hv.terminal).abs.comp continuous_snd.continuousOn fun _ h => h.2)

private theorem deviation_cont (hab : a ≤ b) (hu : u.Regular a b T M δ I)
    (hv : v.Regular a b T M δ I) : ContinuousOn (deviation u v a b) (Icc 0 T) := by
  have hm : MapsTo (Prod.swap : ℝ × ℝ → ℝ × ℝ) (Icc a b ×ˢ Icc 0 T) (Icc 0 T ×ˢ Icc a b) :=
    fun _ h => ⟨h.2, h.1⟩
  have hf : ContinuousOn (Function.uncurry (fun y s => discrepancy u v s y))
      (Icc a b ×ˢ Icc 0 T) := by
    apply ((discrepancy_cont hu hv).comp continuous_swap.continuousOn hm).congr
    intro z _
    rfl
  apply (intervalIntegral.continuousOn_integral_on_rectangle hab hf).congr
  intro s _
  rfl

private theorem deviation_nonneg (hab : a ≤ b) (u v : HeatData) (s : ℝ) :
    0 ≤ deviation u v a b s := by
  apply intervalIntegral.integral_nonneg hab
  intro y _
  unfold discrepancy
  positivity

private theorem discrepancy_bound (hu : u.Regular a b T M δ I) (hv : v.Regular a b T M δ I)
    {s y : ℝ} (hs : s ∈ Icc 0 T) (hy : y ∈ Icc a b) : |discrepancy u v s y| ≤ 4 * M := by
  unfold discrepancy
  rw [abs_of_nonneg (by positivity)]
  linarith [abs_sub (u.source s y) (v.source s y), abs_sub (u.flux s y) (v.flux s y),
    abs_sub (u.terminal y) (v.terminal y), hu.bound s hs y hy, hv.bound s hs y hy,
    hu.terminal_le y hy, hv.terminal_le y hy]

private theorem deviation_limit {U : ℕ → HeatData} (hab : a ≤ b) (hT : 0 ≤ T)
    (hr : ∀ᶠ n in atTop, (U n).Regular a b T M δ I)
    (hp : ∀ s ∈ Icc 0 T, ∀ y ∈ Icc a b,
      Tendsto (fun p : ℕ × ℕ => discrepancy (U p.1) (U p.2) s y) atTop (𝓝 0)) :
    Tendsto (fun p : ℕ × ℕ => deviation (U p.1) (U p.2) a b T +
      ∫ s in (0 : ℝ)..T, deviation (U p.1) (U p.2) a b s) atTop (𝓝 0) := by
  have he : ∀ᶠ p : ℕ × ℕ in atTop, (U p.1).Regular a b T M δ I ∧
      (U p.2).Regular a b T M δ I := by
    rw [← prod_atTop_atTop_eq]
    exact (tendsto_fst.eventually hr).and (tendsto_snd.eventually hr)
  have he' (s) (hs : s ∈ Icc 0 T) : ∀ᶠ p : ℕ × ℕ in atTop,
      ContinuousOn (discrepancy (U p.1) (U p.2) s) (Icc a b) ∧
        ∀ y ∈ Icc a b, |discrepancy (U p.1) (U p.2) s y| ≤ 4 * M := by
    filter_upwards [he] with p h
    exact ⟨(discrepancy_cont h.1 h.2).uncurry_left _ hs,
      fun _ hy => discrepancy_bound h.1 h.2 hs hy⟩
  have hlim (s) (hs : s ∈ Icc 0 T) :
      Tendsto (fun p : ℕ × ℕ => deviation (U p.1) (U p.2) a b s) atTop (𝓝 0) :=
    dct_zero hab (4 * M) (he' s hs) (hp s hs)
  have hh : ∀ᶠ p : ℕ × ℕ in atTop, ContinuousOn (deviation (U p.1) (U p.2) a b) (Icc 0 T) ∧
      ∀ s ∈ Icc 0 T, |deviation (U p.1) (U p.2) a b s| ≤ 4 * M * |b - a| := by
    filter_upwards [he] with p h
    refine ⟨deviation_cont hab h.1 h.2, fun s hs => ?_⟩
    rw [← Real.norm_eq_abs]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    rw [uIoc_of_le hab]
    intro y hy
    rw [Real.norm_eq_abs]
    exact discrepancy_bound h.1 h.2 hs (Ioc_subset_Icc_self hy)
  simpa only [add_zero] using (hlim T ⟨hT, le_rfl⟩).add (dct_zero hT _ hh hlim)

private def Dominates (L l r c d a b : ℝ) : Prop :=
  ∀ h ∈ Icc l r, ∀ x ∈ Icc c d, ∀ y ∈ Icc a b,
    |heatKernel ℝ h (x - y)| ≤ L ∧ |heatKernelDx h (x - y)| ≤ L ∧ |heatKernelDxx h (x - y)| ≤ L

private theorem exists_dominant {l : ℝ} (hl : 0 < l) (r c d a b : ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ Dominates L l r c d a b := by
  let R := Icc l r ×ˢ Icc (c - b) (d - a)
  have hR : IsCompact R := isCompact_Icc.prod isCompact_Icc
  obtain ⟨h₀, h₁, h₂⟩ := kernels_continuous (S := R) continuous_fst.continuousOn
    continuous_snd.continuousOn (fun _ h => hl.trans_le h.1.1)
  obtain ⟨L, hL⟩ := hR.exists_bound_of_continuousOn ((h₀.abs.add h₁.abs).add h₂.abs)
  refine ⟨max L 0, le_max_right .., fun h hh x hx y hy => ?_⟩
  have H := (hL (h, x - y) ⟨hh, sub_le_sub hx.1 hy.2, sub_le_sub hx.2 hy.1⟩).trans
    (le_max_left L 0)
  simp only [Real.norm_eq_abs, Pi.add_apply] at H
  have H' := le_trans (le_abs_self _) H
  exact ⟨by linarith [abs_nonneg (heatKernelDx h (x-y)), abs_nonneg (heatKernelDxx h (x-y))],
    by linarith [abs_nonneg (heatKernel ℝ h (x-y)), abs_nonneg (heatKernelDxx h (x-y))],
    by linarith [abs_nonneg (heatKernel ℝ h (x-y)), abs_nonneg (heatKernelDx h (x-y))]⟩

private theorem convolve_diff {l r L h : ℝ} (j : Bool) (hab : a ≤ b) (hl : 0 < l)
    (hL : Dominates L l r c d a b) (hL₀ : 0 ≤ L) (hh : h ∈ Icc l r) (hx : x ∈ Icc c d)
    {f g p q e : ℝ → ℝ} (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hp : ContinuousOn p (Icc a b)) (hq : ContinuousOn q (Icc a b))
    (he : ContinuousOn e (Icc a b)) (hb : ∀ y ∈ Icc a b, |f y - p y| + |g y - q y| ≤ e y) :
    |convolve j a b h x f g - convolve j a b h x p q| ≤ L * ∫ y in a..b, e y := by
  have hi {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b)) :
      IntervalIntegrable (fun y => pairing j h (x - y) (f y) (g y)) volume a b :=
    (pairing_continuous j (z := fun y => x - y) (continuousOn_const (c := h))
      (by fun_prop) (fun _ _ => hl.trans_le hh.1) hf hg).intervalIntegrable_of_Icc hab
  rw [convolve, convolve, ← intervalIntegral.integral_sub (hi hf hg) (hi hp hq),
    ← intervalIntegral.integral_const_mul, ← Real.norm_eq_abs]
  refine intervalIntegral.norm_integral_le_of_norm_le hab ?_
    ((he.intervalIntegrable_of_Icc hab).const_mul L)
  filter_upwards with y hy
  have hy' := Ioc_subset_Icc_self hy
  obtain ⟨h₀, h₁, h₂⟩ := hL h hh x hx y hy'
  have H {A B : ℝ} (ha : |A| ≤ L) (hb' : |B| ≤ L) :
      |A * f y + B * g y - (A * p y + B * q y)| ≤ L * e y := by
    rw [show A * f y + B * g y - (A * p y + B * q y) =
        A * (f y - p y) + B * (g y - q y) by ring]
    apply (abs_add_le ..).trans
    apply le_trans _ (mul_le_mul_of_nonneg_left (hb y hy') hL₀)
    rw [abs_mul, abs_mul, mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right ha (abs_nonneg _))
      (mul_le_mul_of_nonneg_right hb' (abs_nonneg _))
  rw [Real.norm_eq_abs]
  cases j
  · exact H h₀ h₁
  · exact H h₁ h₂

private theorem early_bound {r : ℝ} (hu : u.Regular a b T M δ I) (j : Bool) (hab : a ≤ b)
    (hD : 0 < D) (hm : 0 ≤ M) (hd : 0 < δ) (hx : x ∈ I) (ht : 0 ≤ t)
    (hr : 0 < r) (hrT : t + r ≤ T) :
    |∫ s in t..t + r, u.term j D a b t x s| ≤ ∫ s in (0 : ℝ)..r, M * kernelScale δ (D * s) := by
  have ht' := le_add_of_nonneg_right (a := t) hr.le
  rw [← Real.norm_eq_abs]
  apply le_trans (intervalIntegral.norm_integral_le_of_norm_le ht' _
    ((scale_integrable hD δ ht').const_mul M))
  · have h := intervalIntegral.integral_comp_sub_right (a := t) (b := t + r)
      (fun s => M * kernelScale δ (D * s)) t
    simpa only [sub_self, add_sub_cancel_left] using h.le
  · exact ae_of_all _ fun s hs => term_le hu j hab hD hm hd hx ht ⟨hs.1, hs.2.trans hrT⟩

private theorem late_bound (j : Bool) (hab : a ≤ b) (hD : 0 < D) (ht : 0 ≤ t)
    {r L : ℝ} (hr : 0 < r) (hrT : t + r ≤ T) (hx : x ∈ Icc c d)
    (hL₀ : 0 ≤ L) (hL : Dominates L (D * r) (D * T) c d a b)
    (hu : u.Regular a b T M δ (Icc c d)) (hv : v.Regular a b T M δ (Icc c d)) :
    |(∫ s in t + r..T, u.term j D a b t x s) - ∫ s in t + r..T, v.term j D a b t x s| ≤
      L * ∫ s in (0 : ℝ)..T, deviation u v a b s := by
  have ht' : 0 ≤ t + r := add_nonneg ht hr.le
  have hT := ht'.trans hrT
  have hi := (deviation_cont hab hu hv).intervalIntegrable_of_Icc (μ := volume) hT
  have hj := (deviation_cont hab hu hv).mono (Icc_subset_Icc ht' le_rfl)
  have hk {w : HeatData} (hw : w.Regular a b T M δ (Icc c d)) :
      IntervalIntegrable (w.term j D a b t x) volume (t + r) T := by
    apply ContinuousOn.intervalIntegrable_of_Icc hrT
    exact (convolve_cont j hab hD ht hw.source hw.flux).mono
      (fun _ h => ⟨(lt_add_of_pos_right t hr).trans_le h.1, h.2⟩)
  rw [← intervalIntegral.integral_sub (hk hu) (hk hv), ← Real.norm_eq_abs]
  apply le_trans _ (mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_interval
    ht' hrT le_rfl (ae_of_all _ fun s => deviation_nonneg hab u v s) hi) hL₀)
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.norm_integral_le_of_norm_le hrT ?_
    ((hj.intervalIntegrable_of_Icc hrT).const_mul L)
  filter_upwards with s hs
  have hs' : s ∈ Icc 0 T := ⟨ht'.trans hs.1.le, hs.2⟩
  rw [Real.norm_eq_abs]
  refine convolve_diff j hab (mul_pos hD hr) hL hL₀
    ⟨mul_le_mul_of_nonneg_left (by linarith [hs.1]) hD.le,
      mul_le_mul_of_nonneg_left (by linarith [hs.2]) hD.le⟩ hx (hu.source.uncurry_left _ hs')
    (hu.flux.uncurry_left _ hs') (hv.source.uncurry_left _ hs') (hv.flux.uncurry_left _ hs')
    ((discrepancy_cont hu hv).uncurry_left _ hs')
    (fun y _ => le_add_of_nonneg_right (abs_nonneg _))

private theorem potential_diff (j : Bool) (hab : a ≤ b) (hD : 0 < D) (ht : 0 ≤ t)
    {r L : ℝ} (hr : 0 < r) (hrT : t + r ≤ T) (hx : x ∈ Icc c d)
    (hL₀ : 0 ≤ L) (hL : Dominates L (D * r) (D * T) c d a b)
    (hm : 0 ≤ M) (hd : 0 < δ)
    (hu : u.Regular a b T M δ (Icc c d)) (hv : v.Regular a b T M δ (Icc c d)) :
    dist (u.potential j D a b T t x) (v.potential j D a b T t x) ≤
      2 * (∫ s in (0 : ℝ)..r, M * kernelScale δ (D * s)) +
        L * (deviation u v a b T + ∫ s in (0 : ℝ)..T, deviation u v a b s) := by
  have ht' : t ≤ t + r := le_add_of_nonneg_right hr.le
  have htT := ht'.trans hrT
  have hT := ht.trans htT
  have eq {w : HeatData} (hw : w.Regular a b T M δ (Icc c d)) :
      w.potential j D a b T t x = convolve j a b (D * (T - t)) x w.terminal 0 +
        ((∫ s in t..t + r, w.term j D a b t x s) + ∫ s in t + r..T, w.term j D a b t x s) := by
    have hi := term_int hw j hab hD hm hd hx ⟨ht, htT⟩
    have i₁ : IntervalIntegrable (w.term j D a b t x) volume t (t + r) :=
      hi.mono_set (by rw [uIcc_of_le ht', uIcc_of_le htT]; exact Icc_subset_Icc le_rfl hrT)
    have i₂ : IntervalIntegrable (w.term j D a b t x) volume (t + r) T :=
      hi.mono_set (by rw [uIcc_of_le hrT, uIcc_of_le htT]; exact Icc_subset_Icc ht' le_rfl)
    rw [intervalIntegral.integral_add_adjacent_intervals i₁ i₂]
    rfl
  have hfin : |convolve j a b (D * (T - t)) x u.terminal 0 -
      convolve j a b (D * (T - t)) x v.terminal 0| ≤ L * deviation u v a b T := by
    refine convolve_diff j hab (mul_pos hD hr) hL hL₀
      ⟨mul_le_mul_of_nonneg_left (by linarith) hD.le,
        mul_le_mul_of_nonneg_left (by linarith) hD.le⟩ hx hu.terminal continuousOn_const
      hv.terminal continuousOn_const ((discrepancy_cont hu hv).uncurry_left T
        (show T ∈ Icc 0 T from ⟨hT, le_rfl⟩)) ?_
    intro y _
    simp only [Pi.zero_apply, sub_self, abs_zero, add_zero, discrepancy]
    exact le_add_of_nonneg_left (by positivity)
  rw [Real.dist_eq, eq hu, eq hv, add_sub_add_comm, add_sub_add_comm
    (∫ s in t..t + r, u.term j D a b t x s)]
  apply (abs_add_le ..).trans
  apply (add_le_add hfin (abs_add_le ..)).trans
  have he := early_bound hu j hab hD hm hd hx ht hr hrT
  have hf := early_bound hv j hab hD hm hd hx ht hr hrT
  have hg := late_bound j hab hD ht hr hrT hx hL₀ hL hu hv
  rw [mul_add L]
  linarith only [he, hf, hg, abs_sub (∫ s in t..t + r, u.term j D a b t x s)
    (∫ s in t..t + r, v.term j D a b t x s)]

/-- For `a ≤ b`, `D > 0`, `M ≥ 0` and `δ > 0`, if all three coefficients converge
pointwise and the regularity bounds hold
uniformly for sufficiently large indices, then both orders of heat potential are
uniformly Cauchy on any rectangle `[0,S] × [c,d]` with `0 ≤ S < T` and with the
stated separation of the flux. -/
theorem HeatData.uniformCauchy_potential {U : ℕ → HeatData} (j : Bool)
    (hab : a ≤ b) (hD : 0 < D) (hS : S ∈ Ico 0 T) (hm : 0 ≤ M) (hd : 0 < δ)
    (hr : ∀ᶠ n in atTop, (U n).Regular a b T M δ (Icc c d))
    (hp : ∀ y ∈ Icc a b, ∃ v, Tendsto (fun n => (U n).terminal y) atTop (𝓝 v))
    (hf : ∀ s ∈ Icc 0 T, ∀ y ∈ Icc a b, ∃ f g,
      Tendsto (fun n => (U n).source s y) atTop (𝓝 f) ∧
      Tendsto (fun n => (U n).flux s y) atTop (𝓝 g)) :
    UniformCauchySeqOn (fun n => Function.uncurry ((U n).potential j D a b T)) atTop
      (Icc 0 S ×ˢ Icc c d) := by
  have hT := hS.1.trans hS.2.le
  have hlim := deviation_limit hab hT hr (by
    intro s hs y hy
    obtain ⟨z, hz⟩ := hp y hy
    obtain ⟨f, g, hf', hg'⟩ := hf s hs y hy
    have sub {F : ℕ → ℝ} {u : ℝ} (h : Tendsto F atTop (𝓝 u)) :
        Tendsto (fun p : ℕ × ℕ => |F p.1 - F p.2|) atTop (𝓝 0) := by
      rw [← prod_atTop_atTop_eq]
      simpa only [Function.comp_def, sub_self, abs_zero] using
        ((h.comp tendsto_fst).sub (h.comp tendsto_snd)).abs
    simpa only [discrepancy, zero_add] using ((sub hf').add (sub hg')).add (sub hz))
  rw [Metric.uniformCauchySeqOn_iff]
  intro ε hε
  have hR := sub_pos.mpr hS.2
  have hi : IntervalIntegrable (fun s => M * kernelScale δ (D * s)) volume 0 (T - S) := by
    simpa only [sub_zero] using (scale_integrable hD δ hR.le).const_mul M
  have hc := intervalIntegral.continuousOn_primitive_interval' hi (left_mem_uIcc (a := (0 : ℝ)))
  rw [uIcc_of_le hR.le] at hc
  have ht : Tendsto (fun r => ∫ s in (0 : ℝ)..r, M * kernelScale δ (D * s))
      (𝓝[>] 0) (𝓝 0) := by
    have H := (hc 0 ⟨le_rfl, hR.le⟩).tendsto
    rw [intervalIntegral.integral_same] at H
    exact H.mono_left (nhdsWithin_le_of_mem (Icc_mem_nhdsGT hR))
  obtain ⟨r, hrT, he⟩ := ((eventually_mem_set.mpr (Ioc_mem_nhdsGT hR)).and
    (ht.eventually_lt_const (by positivity : 0 < ε / 4))).exists
  obtain ⟨L, hL₀, hL⟩ := exists_dominant (mul_pos hD hrT.1) (D * T) c d a b
  have hsmall := hlim.const_mul L
  rw [mul_zero] at hsmall
  obtain ⟨p, hP⟩ := eventually_atTop.1 (hsmall.eventually_lt_const (by positivity : 0 < ε / 2))
  obtain ⟨n, hn⟩ := eventually_atTop.1 hr
  refine ⟨max n (max p.1 p.2), fun k hk m hm' z hz => ?_⟩
  have htk := (le_max_left ..).trans hk
  have htm := (le_max_left ..).trans hm'
  have he' := hP (k, m) ⟨(le_max_left ..).trans ((le_max_right ..).trans hk),
    (le_max_right ..).trans ((le_max_right ..).trans hm')⟩
  exact (potential_diff j hab hD hz.1.1 hrT.1 (by linarith [hrT.2, hz.1.2]) hz.2 hL₀ hL
    hm hd (hn k htk) (hn m htm)).trans_lt (by dsimp at he'; linarith only [he, he'])

end

end Domains.Biology.CancerGenomics.DetectionDelay
