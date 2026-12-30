/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Function.L2Space
import MathlibExt.Analysis.Complex.DiscPoincare
import MathlibExt.Analysis.Complex.HolomorphicGradient
import MathlibExt.Analysis.Complex.WeylLemma
import MathlibExt.Geometry.Manifold.RiemannSurface.Multiplicity

/-!
# Harmonic functions with a simple pole on a compact Riemann surface

Let `p` be a point of a compact connected Riemann surface `X`, let `z` be the preferred coordinate
at `p`, and let `c` be a complex number. This file proves that some real function on `X` is
harmonic away from `p` and differs from `Re (c / (z - z(p)))` by a harmonic function near `p`
(`RiemannSurface.exists_harmonicAt_eventually_eq_re_div_add`). The file
`MathlibExt.Geometry.Manifold.RiemannSurface.GenusZero` uses such functions to construct a
meromorphic function with one simple pole on a surface of genus zero.

## Proof

The proof is Dirichlet's principle, carried out on a finite cover of `X` by coordinate discs.

* Cut off the principal part `P = c / (z - z(p))` by a function `χ` supported in a disc around `p`.
  The function sought is `χ Re P + g`, where `g` minimizes the Dirichlet integral
  `D(g, g) = ∫ ⟪∇ g, ∇ g⟫` plus a linear term. The linear term is the integral over the disc of
  twice the inner product of `∇ g` with the vector field `P ∇ χ`; this field is smooth, and it
  is the gradient of `χ Re P` plus the rotated gradient of `χ Im P`.
* The Dirichlet integral does not depend on the coordinates, since these change by holomorphic
  maps. So it bounds the integral over each disc, and hence the linear term. A Riesz representation
  theorem gives smooth functions `g n` whose gradients converge in `L²` in each disc to a field that
  satisfies the Euler–Lagrange equation in the sense of distributions.
* By Weyl's lemma the limit, corrected by the gradient of `χ Re P`, is in each disc the gradient of
  the real part of a holomorphic function. By the Poincaré inequality `g n + χ Re P` converges in
  each disc to that real part, up to constants that depend on `n`.
* A subsequence converges almost everywhere. On the overlap of two discs the constants therefore
  differ by a convergent sequence, and since `X` is connected they can be adjusted so that the
  limits in the different discs agree.
-/

open Set Filter Topology Metric MeasureTheory InnerProductSpace
open UniformSpace (Completion)
open scoped Manifold ContDiff ComplexConjugate Gradient ENNReal

/-! ### A Riesz representation theorem -/

/-- **Riesz representation for a positive semidefinite form.** Let `D` be a symmetric positive
semidefinite bilinear form on a real vector space `V` and let `l` be a linear form with
`l v ^ 2 ≤ C * D v v` for all `v`. Then some sequence `g` in `V`, Cauchy for the seminorm of `D`,
represents `l` in the limit: `D (g n) v` tends to `l v` for every `v`. -/
private lemma exists_seq_tendsto_bilin {V : Type*} [AddCommGroup V] [Module ℝ V]
    (D : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hsymm : ∀ u v, D u v = D v u) (hpos : ∀ v, 0 ≤ D v v)
    (l : V →ₗ[ℝ] ℝ) {C : ℝ} (hl : ∀ v, l v ^ 2 ≤ C * D v v) :
    ∃ g : ℕ → V, (∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, D (g m - g n) (g m - g n) < ε) ∧
      ∀ v, Tendsto (fun n ↦ D (g n) v) atTop (𝓝 (l v)) := by
  let c : PreInnerProductSpace.Core ℝ V :=
    { inner := fun u v ↦ D u v
      conj_inner_symm := fun u v ↦ hsymm v u
      re_inner_nonneg := hpos
      add_left := fun u v w ↦ by simp
      smul_left := fun u v r ↦ by simp }
  let : SeminormedAddCommGroup V := InnerProductSpace.Core.toSeminormedAddCommGroup (c := c)
  let : InnerProductSpace ℝ V := InnerProductSpace.ofCore c
  have hD : ∀ u v : V, inner ℝ u v = D u v := fun _ _ ↦ rfl
  let L : V →L[ℝ] ℝ := l.mkContinuous √C fun v ↦ by
    rw [← Real.sqrt_sq (norm_nonneg v), ← Real.sqrt_mul' _ (sq_nonneg _), Real.norm_eq_abs,
      ← real_inner_self_eq_norm_sq, hD]
    exact Real.abs_le_sqrt (hl v)
  -- the representative in the completion of `V`, approximated by elements of `V`
  let w := (InnerProductSpace.toDual ℝ (Completion V)).symm (L.extend Completion.toComplL)
  obtain ⟨g, hg⟩ : ∃ g : ℕ → V, Tendsto (fun n ↦ (g n : Completion V)) atTop (𝓝 w) := by
    obtain ⟨x, hx, hxw⟩ := mem_closure_iff_seq_limit.mp (Completion.denseRange_coe w)
    choose g hg using hx
    exact ⟨g, by simpa only [hg] using hxw⟩
  refine ⟨g, fun ε hε ↦ ?_, fun v ↦ ?_⟩
  · obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hg.cauchySeq √ε (Real.sqrt_pos.mpr hε)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have := hN m hm n hn
    rwa [Completion.dist_eq, dist_eq_norm, Real.lt_sqrt (norm_nonneg _),
      ← real_inner_self_eq_norm_sq, hD] at this
  · have h1 := hg.inner (𝕜 := ℝ) (tendsto_const_nhds (x := (v : Completion V)))
    simp only [Completion.inner_coe, hD] at h1
    convert h1 using 2
    rw [InnerProductSpace.toDual_symm_apply]
    exact (L.extend_eq Completion.denseRange_coe (Completion.isUniformInducing_coe V) v).symm

/-! ### Gradients on the plane -/

private lemma gradient_add {f g : ℂ → ℝ} {z : ℂ} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) : ∇ (f + g) z = ∇ f z + ∇ g z := by
  simp only [gradient, fderiv_add hf hg, map_add]

private lemma gradient_const_smul {f : ℂ → ℝ} {z : ℂ} (c : ℝ) :
    ∇ (c • f) z = c • ∇ f z := by
  simp only [gradient, fderiv_const_smul_field, Pi.smul_apply, map_smulₛₗ, conj_trivial]

private lemma gradient_mul {f g : ℂ → ℝ} {z : ℂ} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) :
    ∇ (fun w ↦ f w * g w) z = f z • ∇ g z + g z • ∇ f z := by
  simp only [gradient, fderiv_fun_mul hf hg, map_add, map_smulₛₗ, conj_trivial]

private lemma continuousOn_gradient {f : ℂ → ℝ} {U : Set ℂ} (hU : IsOpen U) {n : ℕ∞} (hn : 1 ≤ n)
    (hf : ContDiffOn ℝ n f U) : ContinuousOn (∇ f) U :=
  (InnerProductSpace.toDual ℝ ℂ).symm.continuous.comp_continuousOn
    (hf.continuousOn_fderiv_of_isOpen hU (by exact_mod_cast hn))

private lemma continuous_gradient {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) : Continuous (∇ f) :=
  continuousOn_univ.mp (continuousOn_gradient isOpen_univ (n := ⊤) le_top hf.contDiffOn)

private lemma gradient_eq_zero_of_eventuallyEq {f : ℂ → ℝ} {z : ℂ} (h : ∀ᶠ w in 𝓝 z, f w = 0) :
    ∇ f z = 0 := by
  have h' : f =ᶠ[𝓝 z] fun _ ↦ 0 := h
  rw [h'.gradient_eq, gradient_fun_const]

/-- For a real function `η` and a holomorphic function `s`, the gradients of `η Re s` and `η Im s`
combine to `s ∇ η`. -/
private lemma gradient_mul_re_add {η : ℂ → ℝ} {s : ℂ → ℂ} {z : ℂ} (hη : DifferentiableAt ℝ η z)
    (hs : DifferentiableAt ℂ s z) :
    ∇ (fun w ↦ η w * (s w).re) z + Complex.I * ∇ (fun w ↦ η w * (s w).im) z = s z * ∇ η z := by
  have h1 := Complex.hasGradientAt_re hs.hasDerivAt
  have h2 := Complex.hasGradientAt_im hs.hasDerivAt
  rw [gradient_mul hη h1.differentiableAt, gradient_mul hη h2.differentiableAt, h1.gradient,
    h2.gradient]
  conv_rhs => rw [← Complex.re_add_im (s z)]
  simp only [Complex.real_smul]
  linear_combination (η z : ℂ) * conj (deriv s z) * Complex.I_mul_I

/-! ### Square integrable vector fields on plane discs -/

private lemma inner_toLp_eq_integral {μ : Measure ℂ} {a b : ℂ → ℂ} (ha : MemLp a 2 μ)
    (hb : MemLp b 2 μ) :
    inner ℝ (ha.toLp a) (hb.toLp b) = ∫ z, inner ℝ (a z) (b z) ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [ha.coeFn_toLp, hb.coeFn_toLp] with z h1 h2
  rw [h1, h2]

private lemma integrable_inner {μ : Measure ℂ} {a b : ℂ → ℂ} (ha : MemLp a 2 μ)
    (hb : MemLp b 2 μ) : Integrable (fun z ↦ inner ℝ (a z) (b z)) μ := by
  refine (L2.integrable_inner (𝕜 := ℝ) (ha.toLp a) (hb.toLp b)).congr ?_
  filter_upwards [ha.coeFn_toLp, hb.coeFn_toLp] with z h1 h2
  rw [h1, h2]

private lemma sq_integral_inner_le {μ : Measure ℂ} {a b : ℂ → ℂ} (ha : MemLp a 2 μ)
    (hb : MemLp b 2 μ) :
    (∫ z, inner ℝ (a z) (b z) ∂μ) ^ 2 ≤
      (∫ z, inner ℝ (a z) (a z) ∂μ) * ∫ z, inner ℝ (b z) (b z) ∂μ := by
  rw [← inner_toLp_eq_integral ha hb, ← inner_toLp_eq_integral ha ha,
    ← inner_toLp_eq_integral hb hb, sq]
  exact real_inner_mul_inner_self_le _ _

/-- Completeness of `L²`, in terms of functions. -/
private lemma exists_memLp_tendsto {μ : Measure ℂ} {G : ℕ → ℂ → ℂ} (hG : ∀ n, MemLp (G n) 2 μ)
    (hC : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N,
      ∫ z, inner ℝ (G m z - G n z) (G m z - G n z) ∂μ < ε) :
    ∃ L : ℂ → ℂ, MemLp L 2 μ ∧ Tendsto (fun n ↦ eLpNorm (G n - L) 2 μ) atTop (𝓝 0) ∧
      ∀ b, MemLp b 2 μ → Tendsto (fun n ↦ ∫ z, inner ℝ (G n z) (b z) ∂μ) atTop
        (𝓝 (∫ z, inner ℝ (L z) (b z) ∂μ)) := by
  have hcauchy : CauchySeq fun n ↦ (hG n).toLp (G n) := by
    refine Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := hC (ε ^ 2) (by positivity)
    refine ⟨N, fun m hm n hn ↦ lt_of_pow_lt_pow_left₀ 2 hε.le ?_⟩
    rw [dist_eq_norm, ← MemLp.toLp_sub, ← real_inner_self_eq_norm_sq, inner_toLp_eq_integral]
    exact hN m hm n hn
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hLm : MemLp L 2 μ := Lp.memLp L
  rw [← Lp.toLp_coeFn L hLm] at hL
  refine ⟨L, hLm, (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ hG _ hLm).mp hL, fun b hb ↦ ?_⟩
  simpa only [inner_toLp_eq_integral] using
    hL.inner (𝕜 := ℝ) (tendsto_const_nhds (x := hb.toLp b))

private lemma memLp_restrict_ball {a : ℂ → ℂ} {z₀ : ℂ} {R : ℝ}
    (h : ContinuousOn a (closedBall z₀ R)) : MemLp a 2 (volume.restrict (ball z₀ R)) := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall z₀ R).exists_bound_of_continuousOn h
  have : IsFiniteMeasure (volume.restrict (ball z₀ R)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  refine MemLp.of_bound ((h.mono ball_subset_closedBall).aestronglyMeasurable
    isOpen_ball.measurableSet) C ?_
  filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with z hz
    using hC z (ball_subset_closedBall hz)

/-- Finitely many sequences converging to zero in `L¹` have a common subsequence converging
almost everywhere. -/
private lemma exists_subseq_forall_ae_tendsto {ι : Type*} [Finite ι] {α : Type*}
    [MeasurableSpace α] (μ : ι → Measure α) (a : ι → ℕ → α → ℝ)
    (hm : ∀ i n, AEStronglyMeasurable (a i n) (μ i))
    (h : ∀ i, Tendsto (fun n ↦ ∫⁻ x, ‖a i n x‖ₑ ∂(μ i)) atTop (𝓝 0)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∀ i, ∀ᵐ x ∂(μ i), Tendsto (fun k ↦ a i (σ k) x) atTop (𝓝 0) := by
  classical
  have := Fintype.ofFinite ι
  suffices H : ∀ s : Finset ι, ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∀ i ∈ s, ∀ᵐ x ∂(μ i), Tendsto (fun k ↦ a i (σ k) x) atTop (𝓝 0) by
    obtain ⟨σ, hσ, h'⟩ := H Finset.univ
    exact ⟨σ, hσ, fun i ↦ h' i (Finset.mem_univ i)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨id, strictMono_id, by simp⟩
  | insert i s _ ih =>
    obtain ⟨σ, hσ, h'⟩ := ih
    have h1 : TendstoInMeasure (μ i) (fun k ↦ a i (σ k)) atTop (fun _ ↦ (0 : ℝ)) := by
      refine tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero ?_
      refine ((h i).comp hσ.tendsto_atTop).congr fun k ↦ ?_
      rw [eLpNorm_one_eq_lintegral_eNorm ((hm i (σ k)).sub aestronglyMeasurable_const)]
      simp
    obtain ⟨ns, hns, h3⟩ := h1.exists_seq_tendsto_ae
    refine ⟨σ ∘ ns, hσ.comp hns, fun j hj ↦ ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact h3
    · filter_upwards [h' j hj] with x hx using hx.comp hns.tendsto_atTop

/-- A rotated gradient on a disc is orthogonal to the gradients of test functions. -/
private lemma setIntegral_inner_I_mul_gradient {a ψ : ℂ → ℝ} {z₀ : ℂ} {R : ℝ}
    (ha : ContDiffOn ℝ 1 a (ball z₀ R)) (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (hs : tsupport ψ ⊆ ball z₀ R) :
    ∫ z in ball z₀ R, inner ℝ (Complex.I * ∇ a z) (∇ ψ z) = 0 := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ ?_]
  · exact Complex.integral_inner_I_mul_gradient_eq_zero isOpen_ball ha (hψ.of_le (by simp)) hc hs
  · have h : ∇ ψ z = 0 := by
      rw [gradient, fderiv_of_notMem_tsupport ℝ fun h ↦ hz (hs h), map_zero]
    rw [h, inner_zero_right]

namespace RiemannSurface

section Charts

/-! ### Charts -/

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- The coordinate disc of radius `r` around `x` in the preferred chart at `x`. -/
private noncomputable def coordDisc (x : X) (r : ℝ) : Set X :=
  (chartAt ℂ x).source ∩ chartAt ℂ x ⁻¹' ball (chartAt ℂ x x) r

private lemma isOpen_coordDisc (x : X) (r : ℝ) : IsOpen (coordDisc x r) :=
  (chartAt ℂ x).isOpen_inter_preimage isOpen_ball

private lemma mem_coordDisc_self (x : X) {r : ℝ} (hr : 0 < r) : x ∈ coordDisc x r :=
  ⟨mem_chart_source ℂ x, mem_ball_self hr⟩

private lemma symm_mem_coordDisc {x : X} {r : ℝ}
    (hr : ball (chartAt ℂ x x) r ⊆ (chartAt ℂ x).target) {z : ℂ}
    (hz : z ∈ ball (chartAt ℂ x x) r) : (chartAt ℂ x).symm z ∈ coordDisc x r :=
  ⟨(chartAt ℂ x).map_target (hr hz), by rwa [mem_preimage, (chartAt ℂ x).right_inv (hr hz)]⟩

/-- The change of coordinates from the chart at `y` to the chart at `x`. -/
private noncomputable abbrev trans (x y : X) : ℂ → ℂ := chartAt ℂ x ∘ (chartAt ℂ y).symm

private lemma comp_symm_eventuallyEq (f : X → ℝ) {x y : X} {z : ℂ}
    (hz : z ∈ (chartAt ℂ y).target) (hzx : (chartAt ℂ y).symm z ∈ (chartAt ℂ x).source) :
    f ∘ (chartAt ℂ y).symm =ᶠ[𝓝 z] (f ∘ (chartAt ℂ x).symm) ∘ trans x y := by
  filter_upwards [((chartAt ℂ y).continuousAt_symm hz).eventually
    ((chartAt ℂ x).open_source.eventually_mem hzx)] with w hw
  simp [(chartAt ℂ x).left_inv hw]

private lemma injOn_trans {x y : X} {M : Set ℂ} (hM : M ⊆ (chartAt ℂ y).target)
    (hMx : ∀ z ∈ M, (chartAt ℂ y).symm z ∈ (chartAt ℂ x).source) : InjOn (trans x y) M := by
  intro z hz w hw h
  exact (chartAt ℂ y).symm.injOn (hM hz) (hM hw) ((chartAt ℂ x).injOn (hMx z hz) (hMx w hw) h)

/-- Extension by zero of a function on the plane read in the chart at `y`. -/
private noncomputable def zeroExt (y : X) (ψ : ℂ → ℝ) : X → ℝ :=
  (chartAt ℂ y).source.indicator (ψ ∘ chartAt ℂ y)

private lemma zeroExt_symm {y : X} (ψ : ℂ → ℝ) {z : ℂ} (hz : z ∈ (chartAt ℂ y).target) :
    zeroExt y ψ ((chartAt ℂ y).symm z) = ψ z := by
  rw [zeroExt, indicator_of_mem ((chartAt ℂ y).map_target hz), Function.comp_apply,
    (chartAt ℂ y).right_inv hz]

private lemma zeroExt_symm_eventuallyEq {y : X} (ψ : ℂ → ℝ) {z : ℂ}
    (hz : z ∈ (chartAt ℂ y).target) : zeroExt y ψ ∘ (chartAt ℂ y).symm =ᶠ[𝓝 z] ψ := by
  filter_upwards [(chartAt ℂ y).open_target.mem_nhds hz] with w hw using zeroExt_symm ψ hw

private lemma eventually_zeroExt_eq_zero [T2Space X] {y : X} {ψ : ℂ → ℝ}
    (hψ : HasCompactSupport ψ) (hs : tsupport ψ ⊆ (chartAt ℂ y).target) {q : X}
    (hq : q ∈ (chartAt ℂ y).source → chartAt ℂ y q ∉ tsupport ψ) :
    ∀ᶠ q' in 𝓝 q, zeroExt y ψ q' = 0 := by
  have hK : IsCompact ((chartAt ℂ y).symm '' tsupport ψ) :=
    hψ.isCompact.image_of_continuousOn ((chartAt ℂ y).continuousOn_symm.mono hs)
  have hqK : q ∉ (chartAt ℂ y).symm '' tsupport ψ := by
    rintro ⟨z, hz, rfl⟩
    exact hq ((chartAt ℂ y).map_target (hs hz)) (by rwa [(chartAt ℂ y).right_inv (hs hz)])
  filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hqK] with q' hq'
  by_cases h : q' ∈ (chartAt ℂ y).source
  · rw [zeroExt, indicator_of_mem h, Function.comp_apply]
    exact image_eq_zero_of_notMem_tsupport fun h' ↦ hq' ⟨_, h', (chartAt ℂ y).left_inv h⟩
  · rw [zeroExt, indicator_of_notMem h]

variable [IsManifold 𝓘(ℂ) 1 X]

private lemma analyticAt_trans {x y : X} {z : ℂ} (hz : z ∈ (chartAt ℂ y).target)
    (hzx : (chartAt ℂ y).symm z ∈ (chartAt ℂ x).source) : AnalyticAt ℂ (trans x y) z := by
  have := analyticAt_comp_comp_symm (f := (id : X → X))
    (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := 1) y)
    (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := 1) x)
    ((chartAt ℂ y).map_target hz) hzx (Eventually.of_forall fun _ ↦ mdifferentiableAt_id)
  rwa [(chartAt ℂ y).right_inv hz] at this

private lemma contDiffAt_comp_symm {f : X → ℝ} {x y : X} {z : ℂ} (hz : z ∈ (chartAt ℂ y).target)
    (hzx : (chartAt ℂ y).symm z ∈ (chartAt ℂ x).source) {n : ℕ∞}
    (hf : ContDiffAt ℝ n (f ∘ (chartAt ℂ x).symm) (trans x y z)) :
    ContDiffAt ℝ n (f ∘ (chartAt ℂ y).symm) z :=
  (hf.comp z ((analyticAt_trans hz hzx).contDiffAt.restrict_scalars ℝ)).congr_of_eventuallyEq
    (comp_symm_eventuallyEq f hz hzx)

private lemma gradient_comp_symm {f : X → ℝ} {x y : X} {z : ℂ} (hz : z ∈ (chartAt ℂ y).target)
    (hzx : (chartAt ℂ y).symm z ∈ (chartAt ℂ x).source)
    (hf : DifferentiableAt ℝ (f ∘ (chartAt ℂ x).symm) (trans x y z)) :
    ∇ (f ∘ (chartAt ℂ y).symm) z =
      conj (deriv (trans x y) z) * ∇ (f ∘ (chartAt ℂ x).symm) (trans x y z) := by
  rw [(comp_symm_eventuallyEq f hz hzx).gradient_eq]
  exact Complex.gradient_comp_of_hasDerivAt hf (analyticAt_trans hz hzx).differentiableAt.hasDerivAt

/-- Conformal invariance: the integral of the inner product of two vector fields does not depend
on the chart, if they transform as gradients do. -/
private lemma setIntegral_trans_image {x y : X} {M : Set ℂ} (hMm : MeasurableSet M)
    (hM : M ⊆ (chartAt ℂ y).target)
    (hMx : ∀ z ∈ M, (chartAt ℂ y).symm z ∈ (chartAt ℂ x).source) {a b a' b' : ℂ → ℂ}
    (ha : ∀ z ∈ M, a' z = conj (deriv (trans x y) z) * a (trans x y z))
    (hb : ∀ z ∈ M, b' z = conj (deriv (trans x y) z) * b (trans x y z)) :
    ∫ w in trans x y '' M, inner ℝ (a w) (b w) = ∫ z in M, inner ℝ (a' z) (b' z) := by
  rw [Complex.setIntegral_image_inner hMm (τ' := deriv (trans x y))
    (fun z hz ↦ (analyticAt_trans (hM hz) (hMx z hz)).differentiableAt.hasDerivAt)
    (injOn_trans hM hMx)]
  exact setIntegral_congr_fun hMm fun z hz ↦ by simp only [ha z hz, hb z hz]

private lemma contDiffAt_zeroExt_symm [T2Space X] {x y : X} {ψ : ℂ → ℝ} (hψ : HasCompactSupport ψ)
    (hs : tsupport ψ ⊆ (chartAt ℂ y).target) {z : ℂ} (hz : z ∈ (chartAt ℂ x).target) {n : ℕ∞}
    (h : (chartAt ℂ x).symm z ∈ (chartAt ℂ y).source → ContDiffAt ℝ n ψ (trans y x z)) :
    ContDiffAt ℝ n (zeroExt y ψ ∘ (chartAt ℂ x).symm) z := by
  by_cases hzy : (chartAt ℂ x).symm z ∈ (chartAt ℂ y).source
  · exact contDiffAt_comp_symm hz hzy ((h hzy).congr_of_eventuallyEq
      (zeroExt_symm_eventuallyEq ψ ((chartAt ℂ y).map_source hzy)))
  · exact contDiffAt_const.congr_of_eventuallyEq (((chartAt ℂ x).continuousAt_symm hz).eventually
      (eventually_zeroExt_eq_zero hψ hs fun h ↦ absurd h hzy))

end Charts

/-! ### The Dirichlet form of a finite cover by coordinate discs -/

section SmoothFun

variable (X : Type*) [TopologicalSpace X] [ChartedSpace ℂ X]

/-- Real functions that are smooth in every preferred chart. -/
private noncomputable def smoothFun : Submodule ℝ (X → ℝ) where
  carrier := {f | ∀ x : X, ContDiffOn ℝ ∞ (f ∘ (chartAt ℂ x).symm) (chartAt ℂ x).target}
  add_mem' hf hg x := (hf x).add (hg x)
  zero_mem' _ := contDiffOn_const
  smul_mem' c _ hf x := (hf x).const_smul c

variable {X}

private lemma continuousOn_gradient_smoothFun (f : smoothFun X) (x : X) :
    ContinuousOn (∇ ((f : X → ℝ) ∘ (chartAt ℂ x).symm)) (chartAt ℂ x).target :=
  continuousOn_gradient (chartAt ℂ x).open_target (n := ⊤) le_top (f.2 x)

private lemma differentiableAt_smoothFun (f : smoothFun X) (x : X) {z : ℂ}
    (hz : z ∈ (chartAt ℂ x).target) :
    DifferentiableAt ℝ ((f : X → ℝ) ∘ (chartAt ℂ x).symm) z :=
  ((f.2 x).contDiffAt ((chartAt ℂ x).open_target.mem_nhds hz)).differentiableAt (by simp)

private lemma gradient_smoothFun_add (f g : smoothFun X) (x : X) {z : ℂ}
    (hz : z ∈ (chartAt ℂ x).target) : ∇ ((↑(f + g) : X → ℝ) ∘ (chartAt ℂ x).symm) z =
      ∇ ((f : X → ℝ) ∘ (chartAt ℂ x).symm) z + ∇ ((g : X → ℝ) ∘ (chartAt ℂ x).symm) z :=
  gradient_add (differentiableAt_smoothFun f x hz) (differentiableAt_smoothFun g x hz)

private lemma gradient_smoothFun_smul (c : ℝ) (f : smoothFun X) (x : X) (z : ℂ) :
    ∇ ((↑(c • f) : X → ℝ) ∘ (chartAt ℂ x).symm) z =
      c • ∇ ((f : X → ℝ) ∘ (chartAt ℂ x).symm) z :=
  gradient_const_smul c

private lemma gradient_smoothFun_sub (f g : smoothFun X) (x : X) {z : ℂ}
    (hz : z ∈ (chartAt ℂ x).target) : ∇ ((↑(f - g) : X → ℝ) ∘ (chartAt ℂ x).symm) z =
      ∇ ((f : X → ℝ) ∘ (chartAt ℂ x).symm) z - ∇ ((g : X → ℝ) ∘ (chartAt ℂ x).symm) z := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ g, gradient_smoothFun_add _ _ _ hz,
    gradient_smoothFun_smul, neg_one_smul, sub_eq_add_neg]

/-- The extension by zero of a test function on the domain of a chart. -/
private noncomputable def extTest [T2Space X] [IsManifold 𝓘(ℂ) 1 X] (y : X) {ψ : ℂ → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ (chartAt ℂ y).target) :
    smoothFun X :=
  ⟨zeroExt y ψ, fun _ _ hz ↦
    (contDiffAt_zeroExt_symm hc hs hz (n := ⊤) fun _ ↦ hψ.contDiffAt).contDiffWithinAt⟩

end SmoothFun

/-- A finite cover of `X` by coordinate discs whose closures lie in the domains of their charts,
with a distinguished disc, of index `o`, whose centre lies in the closure of no other disc. The
discs of a quarter of the radius are required to cover `X` too. -/
private structure DiscCover (X : Type*) [TopologicalSpace X] [ChartedSpace ℂ X] where
  n : ℕ
  pt : Fin n → X
  R : Fin n → ℝ
  R_pos : ∀ i, 0 < R i
  closedBall_subset : ∀ i, closedBall (chartAt ℂ (pt i) (pt i)) (R i) ⊆ (chartAt ℂ (pt i)).target
  cover : ∀ q, ∃ i, q ∈ coordDisc (pt i) (R i / 4)
  o : Fin n
  symm_ne : ∀ j, j ≠ o → ∀ z ∈ closedBall (chartAt ℂ (pt j) (pt j)) (R j),
    (chartAt ℂ (pt j)).symm z ≠ pt o

namespace DiscCover

section Basic

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] (𝒰 : DiscCover X)

/-- The chart of index `i`. -/
private noncomputable abbrev φ (i : Fin 𝒰.n) : OpenPartialHomeomorph X ℂ := chartAt ℂ (𝒰.pt i)

/-- The centre of the disc of index `i` in the plane. -/
private noncomputable abbrev ctr (i : Fin 𝒰.n) : ℂ := chartAt ℂ (𝒰.pt i) (𝒰.pt i)

/-- The disc of index `i` in the plane. -/
private noncomputable abbrev B (i : Fin 𝒰.n) : Set ℂ := ball (𝒰.ctr i) (𝒰.R i)

/-- The disc of index `i` in `X`. -/
private noncomputable abbrev U (i : Fin 𝒰.n) : Set X := coordDisc (𝒰.pt i) (𝒰.R i)

private lemma B_subset (i : Fin 𝒰.n) : 𝒰.B i ⊆ (𝒰.φ i).target :=
  ball_subset_closedBall.trans (𝒰.closedBall_subset i)

private lemma symm_mem_U {i : Fin 𝒰.n} {z : ℂ} (hz : z ∈ 𝒰.B i) : (𝒰.φ i).symm z ∈ 𝒰.U i :=
  symm_mem_coordDisc (𝒰.B_subset i) hz

private lemma iUnion_U : ⋃ i, 𝒰.U i = univ := by
  refine eq_univ_of_forall fun q ↦ mem_iUnion.mpr ?_
  obtain ⟨i, hi⟩ := 𝒰.cover q
  exact ⟨i, hi.1, ball_subset_ball (by have := 𝒰.R_pos i; linarith) hi.2⟩

private lemma isOpen_inter_preimage_U (j i : Fin 𝒰.n) :
    IsOpen (𝒰.B j ∩ (𝒰.φ j).symm ⁻¹' 𝒰.U i) :=
  ((𝒰.φ j).continuousOn_symm.mono (𝒰.B_subset j)).isOpen_inter_preimage isOpen_ball
    (isOpen_coordDisc _ _)

/-- The disc of index `i` without the discs of smaller index, read in the disc of index `j`. For
fixed `j` these sets form a partition of the disc of index `j`. -/
private noncomputable def S (j i : Fin 𝒰.n) : Set ℂ :=
  𝒰.B j ∩ (𝒰.φ j).symm ⁻¹' disjointed 𝒰.U i

private lemma S_subset (j i : Fin 𝒰.n) : 𝒰.S j i ⊆ 𝒰.B j := inter_subset_left

private lemma symm_mem_U_of_mem_S {j i : Fin 𝒰.n} {z : ℂ} (hz : z ∈ 𝒰.S j i) :
    (𝒰.φ j).symm z ∈ 𝒰.U i := disjointed_le 𝒰.U i hz.2

private lemma measurableSet_S (j i : Fin 𝒰.n) : MeasurableSet (𝒰.S j i) := by
  have : 𝒰.S j i = (𝒰.B j ∩ (𝒰.φ j).symm ⁻¹' 𝒰.U i) \
      ⋃ k ∈ Finset.Iio i, 𝒰.B j ∩ (𝒰.φ j).symm ⁻¹' 𝒰.U k := by
    rw [S, disjointed_apply, Finset.sup_set_eq_biUnion, preimage_sdiff, preimage_iUnion₂,
      ← inter_iUnion₂, inter_sdiff_distrib_left]
  rw [this]
  exact (𝒰.isOpen_inter_preimage_U j i).measurableSet.diff
    (Finset.measurableSet_biUnion _ fun k _ ↦ (𝒰.isOpen_inter_preimage_U j k).measurableSet)

private lemma iUnion_S (j : Fin 𝒰.n) : ⋃ i, 𝒰.S j i = 𝒰.B j := by
  simp only [S, ← inter_iUnion, ← preimage_iUnion]
  rw [iUnion_disjointed, iUnion_U, preimage_univ, inter_univ]

private lemma pairwise_disjoint_S (j : Fin 𝒰.n) : Pairwise (Function.onFun Disjoint (𝒰.S j)) :=
  fun _ _ h ↦ ((disjoint_disjointed 𝒰.U h).preimage _).mono inter_subset_right inter_subset_right

private lemma trans_image_inter {j i : Fin 𝒰.n} {T : Set X} (hT : T ⊆ 𝒰.U i) :
    trans (𝒰.pt i) (𝒰.pt j) '' (𝒰.B j ∩ (𝒰.φ j).symm ⁻¹' T) =
      𝒰.B i ∩ (𝒰.φ i).symm ⁻¹' (T ∩ 𝒰.U j) := by
  ext w
  constructor
  · rintro ⟨z, ⟨hz, hzT⟩, rfl⟩
    have hs : (𝒰.φ i).symm (trans (𝒰.pt i) (𝒰.pt j) z) = (𝒰.φ j).symm z :=
      (𝒰.φ i).left_inv (hT hzT).1
    refine ⟨(hT hzT).2, ?_⟩
    rw [mem_preimage, hs]
    exact ⟨hzT, 𝒰.symm_mem_U hz⟩
  · rintro ⟨hw, hwT, hwj⟩
    refine ⟨𝒰.φ j ((𝒰.φ i).symm w), ⟨hwj.2, ?_⟩, ?_⟩
    · rwa [mem_preimage, (𝒰.φ j).left_inv hwj.1]
    · rw [trans, Function.comp_apply, (𝒰.φ j).left_inv hwj.1, (𝒰.φ i).right_inv (𝒰.B_subset i hw)]

private lemma trans_image_U (i j : Fin 𝒰.n) :
    trans (𝒰.pt i) (𝒰.pt j) '' (𝒰.B j ∩ (𝒰.φ j).symm ⁻¹' 𝒰.U i) =
      𝒰.B i ∩ (𝒰.φ i).symm ⁻¹' 𝒰.U j := by
  rw [𝒰.trans_image_inter subset_rfl]
  exact Set.ext fun z ↦ ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, 𝒰.symm_mem_U h.1, h.2⟩⟩

private lemma integrableOn_inner_gradient (f g : smoothFun X) (i : Fin 𝒰.n) :
    IntegrableOn (fun z ↦ inner ℝ (∇ ((f : X → ℝ) ∘ (𝒰.φ i).symm) z)
      (∇ ((g : X → ℝ) ∘ (𝒰.φ i).symm) z)) (𝒰.B i) := by
  refine IntegrableOn.mono_set (ContinuousOn.integrableOn_compact
    (isCompact_closedBall _ _) ?_) ball_subset_closedBall
  exact ((continuousOn_gradient_smoothFun f _).mono (𝒰.closedBall_subset i)).inner
    ((continuousOn_gradient_smoothFun g _).mono (𝒰.closedBall_subset i))

/-- The Dirichlet form, computed on the partition of `X` by the discs without the discs of
smaller index. -/
private noncomputable def dirichlet : smoothFun X →ₗ[ℝ] smoothFun X →ₗ[ℝ] ℝ := by
  let D : smoothFun X → smoothFun X → ℝ := fun f g ↦ ∑ i, ∫ z in 𝒰.S i i,
    inner ℝ (∇ ((f : X → ℝ) ∘ (𝒰.φ i).symm) z) (∇ ((g : X → ℝ) ∘ (𝒰.φ i).symm) z)
  have hint : ∀ (f g : smoothFun X) (i : Fin 𝒰.n), IntegrableOn (fun z ↦
      inner ℝ (∇ ((f : X → ℝ) ∘ (𝒰.φ i).symm) z) (∇ ((g : X → ℝ) ∘ (𝒰.φ i).symm) z))
      (𝒰.S i i) := fun f g i ↦ (𝒰.integrableOn_inner_gradient f g i).mono_set (𝒰.S_subset i i)
  have hcomm : ∀ f g, D f g = D g f := fun f g ↦ by simp only [D, real_inner_comm]
  have hadd : ∀ f f' g, D (f + f') g = D f g + D f' g := by
    intro f f' g
    simp only [D, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← integral_add (hint f g i) (hint f' g i)]
    refine setIntegral_congr_fun (𝒰.measurableSet_S i i) fun z hz ↦ ?_
    simp only [gradient_smoothFun_add f f' _ (𝒰.B_subset i hz.1), inner_add_left]
  have hsmul : ∀ (c : ℝ) f g, D (c • f) g = c • D f g := by
    intro c f g
    simp only [D, gradient_smoothFun_smul, real_inner_smul_left, integral_const_mul, smul_eq_mul,
      Finset.mul_sum]
  exact LinearMap.mk₂ ℝ D hadd hsmul (fun f g g' ↦ by rw [hcomm, hadd, hcomm g, hcomm g'])
    (fun c f g ↦ by rw [hcomm, hsmul, hcomm g])

private lemma dirichlet_apply (f g : smoothFun X) : 𝒰.dirichlet f g = ∑ i, ∫ z in 𝒰.S i i,
    inner ℝ (∇ ((f : X → ℝ) ∘ (𝒰.φ i).symm) z) (∇ ((g : X → ℝ) ∘ (𝒰.φ i).symm) z) := rfl

variable [IsManifold 𝓘(ℂ) 1 X]

/-- The Dirichlet integral over one disc in terms of the partition. -/
private lemma setIntegral_B_eq_sum (f g : smoothFun X) (j : Fin 𝒰.n) :
    ∫ z in 𝒰.B j, inner ℝ (∇ ((f : X → ℝ) ∘ (𝒰.φ j).symm) z) (∇ ((g : X → ℝ) ∘ (𝒰.φ j).symm) z) =
      ∑ i, ∫ z in 𝒰.B i ∩ (𝒰.φ i).symm ⁻¹' (disjointed 𝒰.U i ∩ 𝒰.U j),
        inner ℝ (∇ ((f : X → ℝ) ∘ (𝒰.φ i).symm) z) (∇ ((g : X → ℝ) ∘ (𝒰.φ i).symm) z) := by
  rw [← 𝒰.iUnion_S j, integral_iUnion_fintype (fun i ↦ 𝒰.measurableSet_S j i)
    (𝒰.pairwise_disjoint_S j)
    (fun i ↦ (𝒰.integrableOn_inner_gradient f g j).mono_set (𝒰.S_subset j i))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hM : 𝒰.S j i ⊆ (𝒰.φ j).target := (𝒰.S_subset j i).trans (𝒰.B_subset j)
  have hMx : ∀ z ∈ 𝒰.S j i, (𝒰.φ j).symm z ∈ (𝒰.φ i).source := fun z hz ↦
    (𝒰.symm_mem_U_of_mem_S hz).1
  have hgrad : ∀ f : smoothFun X, ∀ z ∈ 𝒰.S j i, ∇ ((f : X → ℝ) ∘ (𝒰.φ j).symm) z =
      conj (deriv (trans (𝒰.pt i) (𝒰.pt j)) z) *
        ∇ ((f : X → ℝ) ∘ (𝒰.φ i).symm) (trans (𝒰.pt i) (𝒰.pt j) z) := fun f z hz ↦
    gradient_comp_symm (hM hz) (hMx z hz)
      (differentiableAt_smoothFun f _ ((𝒰.φ i).map_source (hMx z hz)))
  rw [← 𝒰.trans_image_inter (disjointed_le 𝒰.U i)]
  exact (setIntegral_trans_image (𝒰.measurableSet_S j i) hM hMx (hgrad f) (hgrad g)).symm

private lemma setIntegral_B_le_dirichlet (f : smoothFun X) (j : Fin 𝒰.n) :
    ∫ z in 𝒰.B j, inner ℝ (∇ ((f : X → ℝ) ∘ (𝒰.φ j).symm) z)
      (∇ ((f : X → ℝ) ∘ (𝒰.φ j).symm) z) ≤ 𝒰.dirichlet f f := by
  rw [setIntegral_B_eq_sum, dirichlet_apply]
  refine Finset.sum_le_sum fun i _ ↦ setIntegral_mono_set
    ((𝒰.integrableOn_inner_gradient f f i).mono_set (𝒰.S_subset i i))
    (Eventually.of_forall fun z ↦ real_inner_self_nonneg) (Eventually.of_forall fun z hz ↦ ?_)
  exact ⟨hz.1, hz.2.1⟩

variable [T2Space X]

/-- A test function supported in the disc of index `j`, as a function on `X`. -/
private noncomputable abbrev ext (j : Fin 𝒰.n) {ψ : ℂ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ 𝒰.B j) : smoothFun X :=
  extTest (𝒰.pt j) hψ hc (hs.trans (𝒰.B_subset j))

private lemma gradient_ext_of_mem {j : Fin 𝒰.n} {ψ : ℂ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ 𝒰.B j) {z : ℂ} (hz : z ∈ 𝒰.B j) :
    ∇ ((𝒰.ext j hψ hc hs : X → ℝ) ∘ (𝒰.φ j).symm) z = ∇ ψ z :=
  (zeroExt_symm_eventuallyEq ψ (𝒰.B_subset j hz)).gradient_eq

private lemma gradient_ext_of_notMem {i j : Fin 𝒰.n} {ψ : ℂ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ 𝒰.B j) {z : ℂ} (hz : z ∈ 𝒰.B i)
    (hzj : (𝒰.φ i).symm z ∉ 𝒰.U j) : ∇ ((𝒰.ext j hψ hc hs : X → ℝ) ∘ (𝒰.φ i).symm) z = 0 :=
  gradient_eq_zero_of_eventuallyEq (((𝒰.φ i).continuousAt_symm (𝒰.B_subset i hz)).eventually
    (eventually_zeroExt_eq_zero hc (hs.trans (𝒰.B_subset j)) fun h h' ↦ hzj ⟨h, hs h'⟩))

/-- Pairing with a test function supported in one disc is an integral over that disc. -/
private lemma dirichlet_ext (f : smoothFun X) (j : Fin 𝒰.n) {ψ : ℂ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ 𝒰.B j) :
    𝒰.dirichlet f (𝒰.ext j hψ hc hs) =
      ∫ z in 𝒰.B j, inner ℝ (∇ ((f : X → ℝ) ∘ (𝒰.φ j).symm) z) (∇ ψ z) := by
  have h1 : ∫ z in 𝒰.B j, inner ℝ (∇ ((f : X → ℝ) ∘ (𝒰.φ j).symm) z) (∇ ψ z) =
      ∫ z in 𝒰.B j, inner ℝ (∇ ((f : X → ℝ) ∘ (𝒰.φ j).symm) z)
        (∇ ((𝒰.ext j hψ hc hs : X → ℝ) ∘ (𝒰.φ j).symm) z) :=
    setIntegral_congr_fun isOpen_ball.measurableSet fun z hz ↦ by
      simp only [𝒰.gradient_ext_of_mem hψ hc hs hz]
  rw [h1, setIntegral_B_eq_sum, dirichlet_apply]
  refine Finset.sum_congr rfl fun i _ ↦ setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
    (𝒰.measurableSet_S i i) (fun z hz ↦ ⟨hz.1, hz.2.1⟩) fun z hz ↦ ?_
  rw [𝒰.gradient_ext_of_notMem hψ hc hs hz.1.1 fun h ↦ hz.2 ⟨hz.1.1, hz.1.2, h⟩,
    inner_zero_right]

end Basic

/-! ### The source term -/

section Source

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] (𝒰 : DiscCover X) (c : ℂ)

/-- A smooth function equal to `1` near the pole and supported in the disc of index `o`. -/
private noncomputable def cutoff : ContDiffBump (𝒰.ctr 𝒰.o) :=
  ⟨𝒰.R 𝒰.o / 4, 𝒰.R 𝒰.o / 2, by have := 𝒰.R_pos 𝒰.o; linarith, by have := 𝒰.R_pos 𝒰.o; linarith⟩

/-- The principal part `c / (z - z₀)`, where `z₀` is the coordinate of the pole. -/
private noncomputable def pole (z : ℂ) : ℂ := c / (z - 𝒰.ctr 𝒰.o)

/-- The real or the imaginary part of the principal part, cut off away from the pole; `L` is
`Complex.reCLM` or `Complex.imCLM`. -/
private noncomputable def cut (L : ℂ →L[ℝ] ℝ) (z : ℂ) : ℝ := 𝒰.cutoff z * L (𝒰.pole c z)

/-- The function `cut`, read in the disc of index `j`, without its singular part at the pole. -/
private noncomputable def corr (L : ℂ →L[ℝ] ℝ) (j : Fin 𝒰.n) : ℂ → ℝ :=
  if j = 𝒰.o then fun z ↦ (𝒰.cutoff z - 1) * L (𝒰.pole c z)
  else zeroExt (𝒰.pt 𝒰.o) (𝒰.cut c L) ∘ (𝒰.φ j).symm

/-- The vector field defining the source term. It is smooth, since the cutoff function is constant
near the pole. -/
private noncomputable def field (z : ℂ) : ℂ := 𝒰.pole c z * ∇ 𝒰.cutoff z

variable {𝒰 c}

private lemma differentiableAt_pole {z : ℂ} (hz : z ≠ 𝒰.ctr 𝒰.o) :
    DifferentiableAt ℂ (𝒰.pole c) z :=
  (differentiableAt_const c).div (differentiableAt_id.sub_const _) (sub_ne_zero.mpr hz)

private lemma contDiffAt_pole {z : ℂ} (hz : z ≠ 𝒰.ctr 𝒰.o) {n : ℕ∞} :
    ContDiffAt ℝ n (𝒰.pole c) z :=
  ContDiffAt.restrict_scalars ℝ (𝕜' := ℂ)
    (contDiffAt_const.div (contDiffAt_id.sub contDiffAt_const) (sub_ne_zero.mpr hz))

private lemma cutoff_eventually_eq_one : ∀ᶠ z in 𝓝 (𝒰.ctr 𝒰.o), 𝒰.cutoff z = 1 :=
  𝒰.cutoff.eventuallyEq_one

private lemma differentiableAt_cutoff (z : ℂ) : DifferentiableAt ℝ 𝒰.cutoff z :=
  𝒰.cutoff.contDiffAt.differentiableAt one_ne_zero

private lemma tsupport_cut (L : ℂ →L[ℝ] ℝ) : tsupport (𝒰.cut c L) ⊆ 𝒰.B 𝒰.o := by
  refine tsupport_mul_subset_left.trans ?_
  rw [𝒰.cutoff.tsupport_eq]
  exact closedBall_subset_ball (by have := 𝒰.R_pos 𝒰.o; simp only [cutoff]; linarith)

private lemma hasCompactSupport_cut (L : ℂ →L[ℝ] ℝ) : HasCompactSupport (𝒰.cut c L) :=
  𝒰.cutoff.hasCompactSupport.mul_right

private lemma contDiffAt_cut (L : ℂ →L[ℝ] ℝ) {z : ℂ} (hz : z ≠ 𝒰.ctr 𝒰.o) {n : ℕ∞} :
    ContDiffAt ℝ n (𝒰.cut c L) z :=
  𝒰.cutoff.contDiffAt.mul (L.contDiff.contDiffAt.comp z (contDiffAt_pole hz))

private lemma corr_o (L : ℂ →L[ℝ] ℝ) :
    𝒰.corr c L 𝒰.o = fun z ↦ (𝒰.cutoff z - 1) * L (𝒰.pole c z) := ite_eq_left rfl

private lemma corr_of_ne (L : ℂ →L[ℝ] ℝ) {j : Fin 𝒰.n} (hj : j ≠ 𝒰.o) :
    𝒰.corr c L j = zeroExt (𝒰.pt 𝒰.o) (𝒰.cut c L) ∘ (𝒰.φ j).symm := ite_eq_right hj

private lemma corr_o_eventually_eq_zero (L : ℂ →L[ℝ] ℝ) :
    ∀ᶠ z in 𝓝 (𝒰.ctr 𝒰.o), 𝒰.corr c L 𝒰.o z = 0 := by
  filter_upwards [cutoff_eventually_eq_one] with z hz
  simp [corr_o, hz]

private lemma trans_ne_ctr {j : Fin 𝒰.n} (hj : j ≠ 𝒰.o) {z : ℂ}
    (hz : z ∈ closedBall (𝒰.ctr j) (𝒰.R j)) (hzo : (𝒰.φ j).symm z ∈ (𝒰.φ 𝒰.o).source) :
    trans (𝒰.pt 𝒰.o) (𝒰.pt j) z ≠ 𝒰.ctr 𝒰.o := fun h ↦
  𝒰.symm_ne j hj z hz ((𝒰.φ 𝒰.o).injOn hzo (mem_chart_source ℂ _) h)

private lemma field_eq_corr (z : ℂ) : 𝒰.field c z =
    ∇ (𝒰.corr c Complex.reCLM 𝒰.o) z + Complex.I * ∇ (𝒰.corr c Complex.imCLM 𝒰.o) z := by
  by_cases hz : z = 𝒰.ctr 𝒰.o
  · have h : ∇ 𝒰.cutoff z = 0 := by
      have h1 : 𝒰.cutoff =ᶠ[𝓝 z] fun _ ↦ 1 := hz ▸ cutoff_eventually_eq_one
      rw [h1.gradient_eq, gradient_fun_const]
    rw [field, h, gradient_eq_zero_of_eventuallyEq (hz ▸ corr_o_eventually_eq_zero _),
      gradient_eq_zero_of_eventuallyEq (hz ▸ corr_o_eventually_eq_zero _)]
    simp
  · have h := gradient_mul_re_add ((differentiableAt_cutoff (𝒰 := 𝒰) z).sub_const 1)
      (differentiableAt_pole (c := c) hz)
    rw [corr_o, corr_o, field]
    refine Eq.trans ?_ h.symm
    simp only [gradient, fderiv_sub_const]

private lemma field_eq_cut {z : ℂ} (hz : z ≠ 𝒰.ctr 𝒰.o) : 𝒰.field c z =
    ∇ (𝒰.cut c Complex.reCLM) z + Complex.I * ∇ (𝒰.cut c Complex.imCLM) z :=
  (gradient_mul_re_add (differentiableAt_cutoff z) (differentiableAt_pole hz)).symm

private lemma continuous_field : Continuous (𝒰.field c) := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : z = 𝒰.ctr 𝒰.o
  · subst hz
    refine (continuousAt_const (y := (0 : ℂ))).congr ?_
    filter_upwards [eventually_eventually_nhds.mpr (cutoff_eventually_eq_one (𝒰 := 𝒰))] with w hw
    have h1 : 𝒰.cutoff =ᶠ[𝓝 w] fun _ ↦ 1 := hw
    rw [field, h1.gradient_eq, gradient_fun_const, mul_zero]
  · exact (differentiableAt_pole hz).continuousAt.mul
      (continuous_gradient 𝒰.cutoff.contDiff).continuousAt

variable (𝒰 c) in
/-- The source functional. -/
private noncomputable def source : smoothFun X →ₗ[ℝ] ℝ := by
  have hint : ∀ f : smoothFun X, IntegrableOn (fun z ↦
      inner ℝ (𝒰.field c z) (∇ ((f : X → ℝ) ∘ (𝒰.φ 𝒰.o).symm) z)) (𝒰.B 𝒰.o) := by
    intro f
    refine IntegrableOn.mono_set (ContinuousOn.integrableOn_compact
      (isCompact_closedBall _ _) ?_) ball_subset_closedBall
    exact continuous_field.continuousOn.inner
      ((continuousOn_gradient_smoothFun f _).mono (𝒰.closedBall_subset 𝒰.o))
  exact
  { toFun := fun f ↦
      -∫ z in 𝒰.B 𝒰.o, inner ℝ (𝒰.field c z) (∇ ((f : X → ℝ) ∘ (𝒰.φ 𝒰.o).symm) z)
    map_add' := fun f f' ↦ by
      rw [← neg_add, ← integral_add (hint f) (hint f')]
      congr 1
      refine setIntegral_congr_fun isOpen_ball.measurableSet fun z hz ↦ ?_
      simp only [gradient_smoothFun_add f f' _ (𝒰.B_subset 𝒰.o hz), inner_add_right]
    map_smul' := fun a f ↦ by
      simp only [gradient_smoothFun_smul, real_inner_smul_right, integral_const_mul,
        RingHom.id_apply, smul_eq_mul, mul_neg] }

private lemma source_apply (f : smoothFun X) : 𝒰.source c f =
    -∫ z in 𝒰.B 𝒰.o, inner ℝ (𝒰.field c z) (∇ ((f : X → ℝ) ∘ (𝒰.φ 𝒰.o).symm) z) := rfl

variable (𝒰 c) in
private lemma sq_source_le [IsManifold 𝓘(ℂ) 1 X] (f : smoothFun X) : 𝒰.source c f ^ 2 ≤
    (∫ z in 𝒰.B 𝒰.o, inner ℝ (𝒰.field c z) (𝒰.field c z)) * 𝒰.dirichlet f f := by
  rw [source_apply, neg_sq]
  refine (sq_integral_inner_le (memLp_restrict_ball continuous_field.continuousOn)
    (memLp_restrict_ball ((continuousOn_gradient_smoothFun f _).mono
      (𝒰.closedBall_subset 𝒰.o)))).trans ?_
  exact mul_le_mul_of_nonneg_left (𝒰.setIntegral_B_le_dirichlet f 𝒰.o)
    (integral_nonneg fun _ ↦ real_inner_self_nonneg)

variable [T2Space X]

private lemma gradient_corr_of_notMem (L : ℂ →L[ℝ] ℝ) {j : Fin 𝒰.n} (hj : j ≠ 𝒰.o) {z : ℂ}
    (hz : z ∈ 𝒰.B j) (hzo : (𝒰.φ j).symm z ∉ 𝒰.U 𝒰.o) : ∇ (𝒰.corr c L j) z = 0 := by
  refine gradient_eq_zero_of_eventuallyEq ?_
  rw [corr_of_ne L hj]
  exact ((𝒰.φ j).continuousAt_symm (𝒰.B_subset j hz)).eventually (eventually_zeroExt_eq_zero
    (hasCompactSupport_cut L) ((tsupport_cut L).trans (𝒰.B_subset 𝒰.o))
    fun h h' ↦ hzo ⟨h, tsupport_cut L h'⟩)

variable [IsManifold 𝓘(ℂ) 1 X]

private lemma contDiffAt_corr (L : ℂ →L[ℝ] ℝ) (j : Fin 𝒰.n) {z : ℂ}
    (hz : z ∈ closedBall (𝒰.ctr j) (𝒰.R j)) {n : ℕ∞} : ContDiffAt ℝ n (𝒰.corr c L j) z := by
  by_cases hj : j = 𝒰.o
  · subst hj
    by_cases hz' : z = 𝒰.ctr 𝒰.o
    · exact contDiffAt_const.congr_of_eventuallyEq (hz' ▸ corr_o_eventually_eq_zero L)
    · rw [corr_o]
      exact (𝒰.cutoff.contDiffAt.sub contDiffAt_const).mul
        (L.contDiff.contDiffAt.comp z (contDiffAt_pole hz'))
  · rw [corr_of_ne L hj]
    exact contDiffAt_zeroExt_symm (hasCompactSupport_cut L)
      ((tsupport_cut L).trans (𝒰.B_subset 𝒰.o)) (𝒰.closedBall_subset j hz)
      fun h ↦ contDiffAt_cut L (trans_ne_ctr hj hz h)

private lemma continuousOn_gradient_corr (L : ℂ →L[ℝ] ℝ) (j : Fin 𝒰.n) :
    ContinuousOn (∇ (𝒰.corr c L j)) (closedBall (𝒰.ctr j) (𝒰.R j)) := by
  intro z hz
  have h1 : ContinuousAt (fderiv ℝ (𝒰.corr c L j)) z :=
    ((contDiffAt_corr (n := 1) L j hz).fderiv_right (m := 0) (by simp)).continuousAt
  exact ((InnerProductSpace.toDual ℝ ℂ).symm.continuous.continuousAt.comp h1).continuousWithinAt

variable (𝒰 c)

/-- The source functional on a test function supported in one of the discs. -/
private lemma source_ext (j : Fin 𝒰.n) {ψ : ℂ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ 𝒰.B j) :
    𝒰.source c (𝒰.ext j hψ hc hs) = -∫ z in 𝒰.B j,
      inner ℝ (∇ (𝒰.corr c Complex.reCLM j) z + Complex.I * ∇ (𝒰.corr c Complex.imCLM j) z)
        (∇ ψ z) := by
  rw [source_apply]
  congr 1
  by_cases hj : j = 𝒰.o
  · subst hj
    exact setIntegral_congr_fun isOpen_ball.measurableSet fun z hz ↦ by
      simp only [𝒰.gradient_ext_of_mem hψ hc hs hz, field_eq_corr]
  -- both integrals live on the overlap of the two discs
  have hN : ∀ z ∈ 𝒰.B 𝒰.o ∩ (𝒰.φ 𝒰.o).symm ⁻¹' 𝒰.U j, z ≠ 𝒰.ctr 𝒰.o := by
    rintro z ⟨hz, hzj⟩ rfl
    have h : (𝒰.φ 𝒰.o).symm (𝒰.ctr 𝒰.o) = 𝒰.pt 𝒰.o :=
      (𝒰.φ 𝒰.o).left_inv (mem_chart_source ℂ _)
    rw [mem_preimage, h] at hzj
    exact 𝒰.symm_ne j hj _ (ball_subset_closedBall hzj.2) ((𝒰.φ j).left_inv hzj.1)
  have h1 : ∫ z in 𝒰.B 𝒰.o, inner ℝ (𝒰.field c z)
        (∇ ((𝒰.ext j hψ hc hs : X → ℝ) ∘ (𝒰.φ 𝒰.o).symm) z) =
      ∫ z in 𝒰.B 𝒰.o ∩ (𝒰.φ 𝒰.o).symm ⁻¹' 𝒰.U j, inner ℝ
        (∇ (zeroExt (𝒰.pt 𝒰.o) (𝒰.cut c Complex.reCLM) ∘ (𝒰.φ 𝒰.o).symm) z +
          Complex.I * ∇ (zeroExt (𝒰.pt 𝒰.o) (𝒰.cut c Complex.imCLM) ∘ (𝒰.φ 𝒰.o).symm) z)
        (∇ ((𝒰.ext j hψ hc hs : X → ℝ) ∘ (𝒰.φ 𝒰.o).symm) z) := by
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero isOpen_ball.measurableSet
      (inter_subset_left (t := (𝒰.φ 𝒰.o).symm ⁻¹' 𝒰.U j))]
    · refine setIntegral_congr_fun (𝒰.isOpen_inter_preimage_U 𝒰.o j).measurableSet fun z hz ↦ ?_
      simp only [field_eq_cut (hN z hz),
        (zeroExt_symm_eventuallyEq _ (𝒰.B_subset 𝒰.o hz.1)).gradient_eq]
    · intro z hz
      rw [𝒰.gradient_ext_of_notMem hψ hc hs hz.1 fun h ↦ hz.2 ⟨hz.1, h⟩, inner_zero_right]
  have hM : 𝒰.B j ∩ (𝒰.φ j).symm ⁻¹' 𝒰.U 𝒰.o ⊆ (𝒰.φ j).target :=
    inter_subset_left.trans (𝒰.B_subset j)
  have hMx : ∀ z ∈ 𝒰.B j ∩ (𝒰.φ j).symm ⁻¹' 𝒰.U 𝒰.o, (𝒰.φ j).symm z ∈ (𝒰.φ 𝒰.o).source :=
    fun z hz ↦ hz.2.1
  have hcorr : ∀ L : ℂ →L[ℝ] ℝ, ∀ z ∈ 𝒰.B j ∩ (𝒰.φ j).symm ⁻¹' 𝒰.U 𝒰.o,
      ∇ (𝒰.corr c L j) z = conj (deriv (trans (𝒰.pt 𝒰.o) (𝒰.pt j)) z) *
        ∇ (zeroExt (𝒰.pt 𝒰.o) (𝒰.cut c L) ∘ (𝒰.φ 𝒰.o).symm) (trans (𝒰.pt 𝒰.o) (𝒰.pt j) z) := by
    intro L z hz
    rw [corr_of_ne L hj]
    refine gradient_comp_symm (hM hz) (hMx z hz) (DifferentiableAt.congr_of_eventuallyEq ?_
      (zeroExt_symm_eventuallyEq _ ((𝒰.φ 𝒰.o).map_source (hMx z hz))))
    exact (contDiffAt_cut (n := 1) L (trans_ne_ctr hj (ball_subset_closedBall hz.1)
      hz.2.1)).differentiableAt (by simp)
  rw [h1, ← 𝒰.trans_image_U, setIntegral_trans_image
    (𝒰.isOpen_inter_preimage_U j 𝒰.o).measurableSet hM hMx
    (a' := fun z ↦ ∇ (𝒰.corr c Complex.reCLM j) z + Complex.I * ∇ (𝒰.corr c Complex.imCLM j) z)
    (fun z hz ↦ by simp only [hcorr _ z hz]; ring)
    (fun z hz ↦ gradient_comp_symm (hM hz) (hMx z hz)
      (differentiableAt_smoothFun _ _ ((𝒰.φ 𝒰.o).map_source (hMx z hz)))),
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (t := 𝒰.B j) isOpen_ball.measurableSet
      inter_subset_left fun z hz ↦ ?_]
  · exact setIntegral_congr_fun (𝒰.isOpen_inter_preimage_U j 𝒰.o).measurableSet fun z hz ↦ by
      simp only [𝒰.gradient_ext_of_mem hψ hc hs hz.1]
  · have hzo : (𝒰.φ j).symm z ∉ 𝒰.U 𝒰.o := fun h ↦ hz.2 ⟨hz.1, h⟩
    rw [gradient_corr_of_notMem _ hj hz.1 hzo, gradient_corr_of_notMem _ hj hz.1 hzo, mul_zero,
      add_zero, inner_zero_left]

/-- **Weak solution of the Dirichlet problem.** There are smooth functions `g n` on `X` whose
gradients converge in `L²` in each disc, such that the limit plus the gradient of the correction
has no divergence and no curl in the sense of distributions. -/
private lemma exists_weak_solution : ∃ g : ℕ → smoothFun X, ∀ j, ∃ L : ℂ → ℂ,
    MemLp L 2 (volume.restrict (𝒰.B j)) ∧
    Tendsto (fun n ↦ eLpNorm (∇ ((g n : X → ℝ) ∘ (𝒰.φ j).symm) - L) 2
      (volume.restrict (𝒰.B j))) atTop (𝓝 0) ∧
    ∀ ψ : ℂ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ 𝒰.B j →
      ∫ z in 𝒰.B j, inner ℝ (L z + ∇ (𝒰.corr c Complex.reCLM j) z) (∇ ψ z) = 0 ∧
      ∫ z in 𝒰.B j, inner ℝ (L z + ∇ (𝒰.corr c Complex.reCLM j) z) (Complex.I * ∇ ψ z) = 0 := by
  obtain ⟨g, hgC, hgl⟩ := exists_seq_tendsto_bilin 𝒰.dirichlet
    (fun u v ↦ by simp only [dirichlet_apply, real_inner_comm])
    (fun v ↦ by
      rw [dirichlet_apply]
      exact Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ real_inner_self_nonneg)
    (𝒰.source c) (𝒰.sq_source_le c)
  refine ⟨g, fun j ↦ ?_⟩
  set μ : Measure ℂ := volume.restrict (𝒰.B j)
  set G : ℕ → ℂ → ℂ := fun n ↦ ∇ ((g n : X → ℝ) ∘ (𝒰.φ j).symm) with hG
  have hGm : ∀ n, MemLp (G n) 2 μ := fun n ↦ memLp_restrict_ball
    ((continuousOn_gradient_smoothFun (g n) _).mono (𝒰.closedBall_subset j))
  obtain ⟨L, hLm, hL, hLb⟩ := exists_memLp_tendsto hGm fun ε hε ↦ by
    obtain ⟨N, hN⟩ := hgC ε hε
    refine ⟨N, fun m hm n hn ↦ lt_of_le_of_lt ?_ (hN m hm n hn)⟩
    refine le_trans (le_of_eq ?_) (𝒰.setIntegral_B_le_dirichlet (g m - g n) j)
    exact setIntegral_congr_fun isOpen_ball.measurableSet fun z hz ↦ by
      simp only [gradient_smoothFun_sub (g m) (g n) _ (𝒰.B_subset j hz), hG]
  have hcm : ∀ L, MemLp (∇ (𝒰.corr c L j)) 2 μ := fun L ↦
    memLp_restrict_ball (continuousOn_gradient_corr L j)
  have hcC : ∀ L, ContDiffOn ℝ 1 (𝒰.corr c L j) (𝒰.B j) := fun L z hz ↦
    (contDiffAt_corr (n := 1) L j (ball_subset_closedBall hz)).contDiffWithinAt
  have hrot : ∀ a b : ℂ, inner ℝ a (Complex.I * b) = -inner ℝ (Complex.I * a) b := by
    intro a b
    simp only [Complex.inner, map_mul, Complex.conj_I]
    simp
    ring
  refine ⟨L, hLm, hL, fun ψ hψ hc hs ↦ ?_⟩
  have hψm : MemLp (∇ ψ) 2 μ := memLp_restrict_ball (continuous_gradient hψ).continuousOn
  have hψI : MemLp (fun z ↦ Complex.I * ∇ ψ z) 2 μ :=
    memLp_restrict_ball (continuous_const.mul (continuous_gradient hψ)).continuousOn
  constructor
  · -- no divergence: the variational equation
    have h1 := hLb _ hψm
    have h2 := hgl (𝒰.ext j hψ hc hs)
    simp only [dirichlet_ext] at h2
    have h3 := tendsto_nhds_unique h1 h2
    rw [source_ext] at h3
    simp only [inner_add_left] at h3 ⊢
    rw [integral_add (integrable_inner (hcm _) hψm)
      (integrable_inner ((hcm _).const_mul Complex.I) hψm),
      setIntegral_inner_I_mul_gradient (hcC _) hψ hc hs, add_zero] at h3
    rw [integral_add (integrable_inner hLm hψm) (integrable_inner (hcm _) hψm), h3,
      neg_add_cancel]
  · -- no curl: a limit of gradients
    have h1 := hLb _ hψI
    have h2 : ∀ n, ∫ z, inner ℝ (G n z) (Complex.I * ∇ ψ z) ∂μ = 0 := by
      intro n
      simp_rw [hrot]
      rw [integral_neg, neg_eq_zero]
      exact setIntegral_inner_I_mul_gradient
        ((((g n).2 _).mono (𝒰.B_subset j)).of_le (by simp)) hψ hc hs
    simp_rw [h2] at h1
    simp only [inner_add_left]
    rw [integral_add (integrable_inner hLm hψI) (integrable_inner (hcm _) hψI),
      ← tendsto_nhds_unique tendsto_const_nhds h1, zero_add]
    simp_rw [hrot]
    rw [integral_neg, setIntegral_inner_I_mul_gradient (hcC _) hψ hc hs, neg_zero]

/-- **Regularity.** There are smooth functions `g n` on `X` such that in each disc of a quarter of
the radius, up to additive constants, `g n` plus the correction converges in `L¹` to the real part
of a holomorphic function. -/
private lemma exists_approx : ∃ (g : ℕ → smoothFun X) (f : Fin 𝒰.n → ℂ → ℂ)
    (K : Fin 𝒰.n → ℕ → ℝ), ∀ j, DifferentiableOn ℂ (f j) (ball (𝒰.ctr j) (𝒰.R j / 4)) ∧
      Tendsto (fun n ↦ ∫⁻ z in ball (𝒰.ctr j) (𝒰.R j / 4), ‖((g n : X → ℝ) ((𝒰.φ j).symm z) +
        𝒰.corr c Complex.reCLM j z - (f j z).re) - K j n‖ₑ) atTop (𝓝 0) := by
  obtain ⟨g, hg⟩ := 𝒰.exists_weak_solution c
  suffices H : ∀ j, ∃ (f : ℂ → ℂ) (K : ℕ → ℝ),
      DifferentiableOn ℂ f (ball (𝒰.ctr j) (𝒰.R j / 4)) ∧
      Tendsto (fun n ↦ ∫⁻ z in ball (𝒰.ctr j) (𝒰.R j / 4), ‖((g n : X → ℝ) ((𝒰.φ j).symm z) +
        𝒰.corr c Complex.reCLM j z - (f z).re) - K n‖ₑ) atTop (𝓝 0) by
    choose f K h using H
    exact ⟨g, f, K, h⟩
  intro j
  obtain ⟨L, hLm, hL, hw⟩ := hg j
  have hRj := 𝒰.R_pos j
  set μ : Measure ℂ := volume.restrict (𝒰.B j)
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  set G : ℕ → ℂ → ℂ := fun n ↦ ∇ ((g n : X → ℝ) ∘ (𝒰.φ j).symm) with hG
  have hGm : ∀ n, MemLp (G n) 2 μ := fun n ↦ memLp_restrict_ball
    ((continuousOn_gradient_smoothFun (g n) _).mono (𝒰.closedBall_subset j))
  set b : Set ℂ := ball (𝒰.ctr j) (𝒰.R j / 4)
  have hb : b ⊆ 𝒰.B j := ball_subset_ball (by linarith)
  -- Weyl's lemma
  obtain ⟨H, hHd, hH⟩ :=
    Complex.exists_differentiableOn_ae_eq_conj_of_integral_inner_gradient_eq_zero
      (R' := 𝒰.R j / 4) (by linarith)
      ((hLm.add (memLp_restrict_ball (continuousOn_gradient_corr _ j))).integrable one_le_two)
      (fun ψ hψ hc hs ↦ (hw ψ hψ hc hs).1) (fun ψ hψ hc hs ↦ (hw ψ hψ hc hs).2)
  obtain ⟨f, hf⟩ := hHd.isExactOn_ball
  have hfd : DifferentiableOn ℂ f b := fun z hz ↦ (hf z hz).differentiableAt.differentiableWithinAt
  -- the difference and its gradient
  set h : ℕ → ℂ → ℝ := fun n z ↦
    (g n : X → ℝ) ((𝒰.φ j).symm z) + 𝒰.corr c Complex.reCLM j z - (f z).re
  have hhC : ∀ n, ContDiffOn ℝ 1 (h n) b := by
    intro n
    refine ContDiffOn.sub (ContDiffOn.add ?_ fun z hz ↦ ?_) ?_
    · exact (((g n).2 _).mono (hb.trans (𝒰.B_subset j))).of_le (by simp)
    · exact (contDiffAt_corr (n := 1) _ j (ball_subset_closedBall (hb hz))).contDiffWithinAt
    · exact Complex.reCLM.contDiff.comp_contDiffOn
        ((hfd.contDiffOn isOpen_ball).restrict_scalars ℝ)
  have hhg : ∀ n, ∀ᵐ z, z ∈ b → ‖fderiv ℝ (h n) z‖ₑ = ‖G n z - L z‖ₑ := by
    intro n
    filter_upwards [hH] with z hz hzb
    have d1 := differentiableAt_smoothFun (g n) _ (𝒰.B_subset j (hb hzb))
    have d2 := (contDiffAt_corr (c := c) (n := 1) Complex.reCLM j
      (ball_subset_closedBall (hb hzb))).differentiableAt (by simp)
    have d3 := Complex.hasGradientAt_re (hf z hzb)
    have e : ∇ (h n) z = G n z - L z := by
      have e1 : ∇ (h n) z = G n z + ∇ (𝒰.corr c Complex.reCLM j) z - conj (H z) := by
        have := ((d1.hasFDerivAt.add d2.hasFDerivAt).sub d3.differentiableAt.hasFDerivAt).fderiv
        rw [← d3.gradient]
        simp only [hG, gradient, ← map_add, ← map_sub]
        exact congrArg _ this
      rw [e1, ← hz hzb, Pi.add_apply]
      ring
    rw [← e, ← ofReal_norm, ← ofReal_norm, ← toDual_gradient, LinearIsometryEquiv.norm_map]
  have hsmall : Tendsto (fun n ↦ ∫⁻ z in b, ‖fderiv ℝ (h n) z‖ₑ) atTop (𝓝 0) := by
    have h1 : ∀ n, ∫⁻ z in b, ‖fderiv ℝ (h n) z‖ₑ ≤
        eLpNorm (G n - L) 2 μ * μ univ ^ (1 / 2 : ℝ) := by
      intro n
      have hm := ((hGm n).sub hLm).aestronglyMeasurable
      calc ∫⁻ z in b, ‖fderiv ℝ (h n) z‖ₑ
          = ∫⁻ z in b, ‖G n z - L z‖ₑ :=
            setLIntegral_congr_fun_ae isOpen_ball.measurableSet (hhg n)
        _ ≤ ∫⁻ z in 𝒰.B j, ‖G n z - L z‖ₑ := lintegral_mono_set hb
        _ = eLpNorm (G n - L) 1 μ := (eLpNorm_one_eq_lintegral_eNorm hm).symm
        _ ≤ _ := by
            have := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := 2) one_le_two hm
            norm_num at this ⊢
            exact this
    have h2 := ENNReal.Tendsto.mul_const hL (Or.inr (ENNReal.rpow_ne_top_of_nonneg
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (measure_ne_top μ univ)))
    rw [zero_mul] at h2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ ↦ zero_le) h1
  -- the Poincaré inequality
  choose K hK using fun n ↦ Complex.exists_setLIntegral_eNorm_sub_le (hhC n)
  have hlast := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (8 * (𝒰.R j / 4))) hsmall
    (Or.inr ENNReal.ofReal_ne_top)
  rw [mul_zero] at hlast
  exact ⟨f, K, hfd, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlast
    (fun _ ↦ zero_le) hK⟩

/-- A sequence of functions that converges in each disc of a quarter of the radius, almost
everywhere and up to additive constants, has limits that agree on the overlaps after a change of
the constants. -/
private lemma exists_adjust [ConnectedSpace X] (u : ℕ → X → ℝ) (κ : Fin 𝒰.n → ℕ → ℝ)
    (ρ : Fin 𝒰.n → X → ℝ)
    (h : ∀ j, ∀ᵐ z, z ∈ ball (𝒰.ctr j) (𝒰.R j / 4) → Tendsto
      (fun k ↦ u k ((𝒰.φ j).symm z) - κ j k) atTop (𝓝 (ρ j ((𝒰.φ j).symm z))))
    (hρ : ∀ j, ∀ q ∈ coordDisc (𝒰.pt j) (𝒰.R j / 4), q ≠ 𝒰.pt 𝒰.o → ContinuousAt (ρ j) q) :
    ∃ E : Fin 𝒰.n → ℝ, ∀ i j, ∀ q ∈ coordDisc (𝒰.pt i) (𝒰.R i / 4) ∩
      coordDisc (𝒰.pt j) (𝒰.R j / 4), q ≠ 𝒰.pt 𝒰.o → ρ i q + E i = ρ j q + E j := by
  set V : Fin 𝒰.n → Set X := fun j ↦ coordDisc (𝒰.pt j) (𝒰.R j / 4)
  have hr : ∀ j, 0 < 𝒰.R j / 4 := fun j ↦ by have := 𝒰.R_pos j; positivity
  have hrt : ∀ j, ball (𝒰.ctr j) (𝒰.R j / 4) ⊆ (𝒰.φ j).target := fun j ↦
    (ball_subset_ball (by have := 𝒰.R_pos j; linarith)).trans (𝒰.B_subset j)
  have hVo : ∀ j, IsOpen (V j) := fun j ↦ isOpen_coordDisc _ _
  -- open subsets of `X` read in the disc of index `j`
  have hopen : ∀ j (T : Set X), IsOpen T →
      IsOpen (ball (𝒰.ctr j) (𝒰.R j / 4) ∩ (𝒰.φ j).symm ⁻¹' T) := fun j T hT ↦
    ((𝒰.φ j).continuousOn_symm.mono (hrt j)).isOpen_inter_preimage isOpen_ball hT
  -- on an overlap both sequences converge almost everywhere
  have hboth : ∀ i j, ∀ᵐ z, z ∈ ball (𝒰.ctr j) (𝒰.R j / 4) ∩ (𝒰.φ j).symm ⁻¹' V i →
      Tendsto (fun k ↦ u k ((𝒰.φ j).symm z) - κ i k) atTop (𝓝 (ρ i ((𝒰.φ j).symm z))) ∧
      Tendsto (fun k ↦ u k ((𝒰.φ j).symm z) - κ j k) atTop (𝓝 (ρ j ((𝒰.φ j).symm z))) := by
    intro i j
    set N : Set ℂ := {w | w ∈ ball (𝒰.ctr i) (𝒰.R i / 4) ∧
      (𝒰.φ i).symm w ∈ (𝒰.φ j).source ∧ ¬ Tendsto (fun k ↦ u k ((𝒰.φ i).symm w) - κ i k) atTop
        (𝓝 (ρ i ((𝒰.φ i).symm w)))}
    have hN : volume N = 0 := by
      refine measure_mono_null (fun w hw ↦ ?_) (ae_iff.mp (h i))
      exact fun h' ↦ hw.2.2 (h' hw.1)
    have hNi : volume (trans (𝒰.pt j) (𝒰.pt i) '' N) = 0 :=
      addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume (fun w hw ↦
        ((analyticAt_trans (hrt i hw.1) hw.2.1).differentiableAt.restrictScalars
          ℝ).differentiableWithinAt) hN
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hNi, h j] with z hz hzj hzW
    refine ⟨not_not.mp fun hcon ↦ hz ?_, hzj hzW.1⟩
    have hq : (𝒰.φ i).symm (𝒰.φ i ((𝒰.φ j).symm z)) = (𝒰.φ j).symm z :=
      (𝒰.φ i).left_inv hzW.2.1
    refine ⟨𝒰.φ i ((𝒰.φ j).symm z), ⟨hzW.2.2, ?_, ?_⟩, ?_⟩
    · rw [hq]; exact (𝒰.φ j).map_target (hrt j hzW.1)
    · rw [hq]; exact hcon
    · rw [trans, Function.comp_apply, hq, (𝒰.φ j).right_inv (hrt j hzW.1)]
  -- hence the constants of two discs that meet differ by a convergent sequence
  have hdiff : ∀ i j, (V i ∩ V j).Nonempty →
      ∃ L, Tendsto (fun k ↦ κ i k - κ j k) atTop (𝓝 L) := by
    rintro i j ⟨q, hqi, hqj⟩
    have hne : (ball (𝒰.ctr j) (𝒰.R j / 4) ∩ (𝒰.φ j).symm ⁻¹' V i).Nonempty :=
      ⟨𝒰.φ j q, hqj.2, by rwa [mem_preimage, (𝒰.φ j).left_inv hqj.1]⟩
    have hf : ∃ᵐ z, z ∈ ball (𝒰.ctr j) (𝒰.R j / 4) ∩ (𝒰.φ j).symm ⁻¹' V i :=
      frequently_ae_mem_iff.mpr ((hopen j _ (hVo i)).measure_pos volume hne).ne'
    obtain ⟨z, hz, hz'⟩ := (hf.and_eventually (hboth i j)).exists
    exact ⟨_, ((hz' hz).2.sub (hz' hz).1).congr fun k ↦ by ring⟩
  -- since `X` is connected, this holds for any two discs
  have hall : ∀ i, ∃ L, Tendsto (fun k ↦ κ i k - κ 𝒰.o k) atTop (𝓝 L) := by
    set J : Set (Fin 𝒰.n) := {i | ∃ L, Tendsto (fun k ↦ κ i k - κ 𝒰.o k) atTop (𝓝 L)}
    by_contra! hcon
    obtain ⟨i₁, hi₁⟩ := hcon
    have hi₁J : i₁ ∈ Jᶜ := fun ⟨L, hL⟩ ↦ hi₁ L hL
    obtain ⟨q, -, hqA, hqB⟩ := isPreconnected_univ (α := X) (⋃ i ∈ J, V i) (⋃ i ∈ Jᶜ, V i)
      (isOpen_biUnion fun i _ ↦ hVo i) (isOpen_biUnion fun i _ ↦ hVo i)
      (fun q _ ↦ by
        obtain ⟨i, hi⟩ := 𝒰.cover q
        by_cases hiJ : i ∈ J
        · exact Or.inl (mem_biUnion hiJ hi)
        · exact Or.inr (mem_biUnion (show i ∈ Jᶜ from hiJ) hi))
      ⟨𝒰.pt 𝒰.o, mem_univ _, mem_biUnion (show 𝒰.o ∈ J from ⟨0, by simp⟩)
        (mem_coordDisc_self _ (hr _))⟩
      ⟨𝒰.pt i₁, mem_univ _, mem_biUnion hi₁J (mem_coordDisc_self _ (hr _))⟩
    simp only [mem_iUnion, exists_prop] at hqA hqB
    obtain ⟨i, ⟨L, hL⟩, hqi⟩ := hqA
    obtain ⟨j, hjJ, hqj⟩ := hqB
    obtain ⟨L', hL'⟩ := hdiff j i ⟨q, hqj, hqi⟩
    exact hjJ ⟨L' + L, (hL'.add hL).congr fun k ↦ by ring⟩
  choose E hE using hall
  refine ⟨E, fun i j q hq hqp ↦ ?_⟩
  -- the adjusted limits agree almost everywhere on the overlap, hence everywhere by continuity
  set W : Set ℂ := ball (𝒰.ctr j) (𝒰.R j / 4) ∩ (𝒰.φ j).symm ⁻¹' (V i ∩ {𝒰.pt 𝒰.o}ᶜ)
  have hW : IsOpen W := hopen j _ ((hVo i).inter isOpen_compl_singleton)
  have hcts : ∀ l, (∀ z ∈ W, (𝒰.φ j).symm z ∈ V l) →
      ContinuousOn (fun z ↦ ρ l ((𝒰.φ j).symm z) + E l) W := fun l hl z hz ↦
    ((ContinuousAt.comp (hρ l _ (hl z hz) hz.2.2) ((𝒰.φ j).continuousAt_symm
      (hrt j hz.1))).add continuousAt_const).continuousWithinAt
  have heq := Measure.eqOn_open_of_ae_eq (μ := volume) (U := W)
    (f := fun z ↦ ρ i ((𝒰.φ j).symm z) + E i) (g := fun z ↦ ρ j ((𝒰.φ j).symm z) + E j)
    (by
      rw [Filter.EventuallyEq, ae_restrict_iff' hW.measurableSet]
      filter_upwards [hboth i j] with z hz hzW
      obtain ⟨h1, h2⟩ := hz ⟨hzW.1, hzW.2.1⟩
      exact tendsto_nhds_unique (h1.add (hE i)) ((h2.add (hE j)).congr fun k ↦ by ring)) hW
    (hcts i fun z hz ↦ hz.2.1) (hcts j fun z hz ↦ symm_mem_coordDisc (hrt j) hz.1)
  have hqj : (𝒰.φ j).symm (𝒰.φ j q) = q := (𝒰.φ j).left_inv hq.2.1
  have := heq (x := 𝒰.φ j q) ⟨hq.2.2, by rw [mem_preimage, hqj]; exact ⟨hq.1, hqp⟩⟩
  simpa only [hqj] using this

end Source

end DiscCover

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [T2Space X] [CompactSpace X]

/-- Every point of a compact surface is the distinguished centre of some `DiscCover`. -/
private lemma exists_discCover (p : X) : ∃ 𝒰 : DiscCover X, 𝒰.pt 𝒰.o = p := by
  classical
  have hex : ∀ x : X, ∃ R > 0, closedBall (chartAt ℂ x x) R ⊆ (chartAt ℂ x).target ∧
      (x ≠ p → ∀ z ∈ closedBall (chartAt ℂ x x) R, (chartAt ℂ x).symm z ≠ p) := by
    intro x
    have hx := mem_chart_target ℂ x
    have h1 : ∀ᶠ z in 𝓝 (chartAt ℂ x x), z ∈ (chartAt ℂ x).target ∧
        (x ≠ p → (chartAt ℂ x).symm z ≠ p) := by
      refine ((chartAt ℂ x).open_target.eventually_mem hx).and ?_
      by_cases hxp : x = p
      · simp [hxp]
      · have h3 : ∀ᶠ y in 𝓝 ((chartAt ℂ x).symm (chartAt ℂ x x)), y ≠ p := by
          rw [(chartAt ℂ x).left_inv (mem_chart_source ℂ x)]
          exact isOpen_ne.eventually_mem hxp
        exact (((chartAt ℂ x).continuousAt_symm hx).eventually h3).mono fun z hz _ ↦ hz
    obtain ⟨R, hR, hRs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp h1
    exact ⟨R, hR, fun z hz ↦ (hRs hz).1, fun hxp z hz ↦ (hRs hz).2 hxp⟩
  choose R hR hRt hRp using hex
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover (fun x ↦ coordDisc x (R x / 4))
    fun x ↦ (isOpen_coordDisc x _).mem_nhds (mem_coordDisc_self x (by have := hR x; positivity))
  have hcov : ∀ q, ∃ x ∈ t, q ∈ coordDisc x (R x / 4) := fun q ↦ by
    have : q ∈ (⊤ : Set X) := mem_univ q
    rw [← ht] at this
    simpa using this
  have hpt : p ∈ t := by
    obtain ⟨x, hx, hpx⟩ := hcov p
    by_cases hxp : x = p
    · rwa [← hxp]
    · refine absurd ((chartAt ℂ x).left_inv hpx.1) (hRp x hxp _ ?_)
      exact ball_subset_closedBall (ball_subset_ball (by have := hR x; linarith) hpx.2)
  exact ⟨{
    n := t.card
    pt := fun i ↦ t.equivFin.symm i
    R := fun i ↦ R (t.equivFin.symm i)
    R_pos := fun i ↦ hR _
    closedBall_subset := fun i ↦ hRt _
    cover := fun q ↦ by
      obtain ⟨x, hx, hq⟩ := hcov q
      exact ⟨t.equivFin ⟨x, hx⟩, by simpa using hq⟩
    o := t.equivFin ⟨p, hpt⟩
    symm_ne := fun j hj z hz ↦ by
      have h1 : (t.equivFin.symm j : X) ≠ p := fun h ↦ hj (by
        rw [← Equiv.symm_apply_eq]
        exact Subtype.ext h)
      simpa using hRp _ h1 z hz }, by simp⟩

variable [IsManifold 𝓘(ℂ) 1 X] [ConnectedSpace X]

/-- **Harmonic functions with a prescribed simple pole.** Let `X` be a compact connected Riemann
surface, that is, a compact connected Hausdorff space with a holomorphic atlas modelled on `ℂ`, let
`p` be a point of `X` and let `c` be a complex number. Then there is a function `u : X → ℝ` such
that, in the preferred chart at each point `x ≠ p`, `u` is harmonic at `x`, and such that, in the
preferred chart at `p`, with `z₀` the coordinate of `p`, `u` equals `Re (c / (z - z₀)) + h z` for
all `z ≠ z₀` near `z₀`, where `h` is a function harmonic at `z₀`. -/
public theorem exists_harmonicAt_eventually_eq_re_div_add (p : X) (c : ℂ) :
    ∃ u : X → ℝ, (∀ x, x ≠ p → HarmonicAt (u ∘ (chartAt ℂ x).symm) (chartAt ℂ x x)) ∧
      ∃ h : ℂ → ℝ, HarmonicAt h (chartAt ℂ p p) ∧ ∀ᶠ z in 𝓝[≠] (chartAt ℂ p p),
        u ((chartAt ℂ p).symm z) = (c / (z - chartAt ℂ p p)).re + h z := by
  obtain ⟨𝒰, rfl⟩ := exists_discCover p
  obtain ⟨g, f, K, hf⟩ := 𝒰.exists_approx c
  have hr : ∀ j, 0 < 𝒰.R j / 4 := fun j ↦ by have := 𝒰.R_pos j; positivity
  have hrB : ∀ j, ball (𝒰.ctr j) (𝒰.R j / 4) ⊆ 𝒰.B j := fun j ↦
    ball_subset_ball (by have := 𝒰.R_pos j; linarith)
  have hrt : ∀ j, ball (𝒰.ctr j) (𝒰.R j / 4) ⊆ (𝒰.φ j).target := fun j ↦
    (hrB j).trans (𝒰.B_subset j)
  -- the local limits, as real parts of holomorphic functions of the coordinate
  set F : Fin 𝒰.n → ℂ → ℂ := fun j z ↦ f j z + if j = 𝒰.o then 𝒰.pole c z else 0 with hF
  have hFa : ∀ j, ∀ q ∈ coordDisc (𝒰.pt j) (𝒰.R j / 4), q ≠ 𝒰.pt 𝒰.o →
      AnalyticAt ℂ (F j) (𝒰.φ j q) := by
    intro j q hq hqp
    refine ((hf j).1.analyticAt (isOpen_ball.mem_nhds hq.2)).add ?_
    by_cases hj : j = 𝒰.o
    · subst hj
      simp only [ite_true]
      have hne : 𝒰.φ 𝒰.o q ≠ 𝒰.ctr 𝒰.o := fun h ↦
        hqp ((𝒰.φ 𝒰.o).injOn hq.1 (mem_chart_source ℂ _) h)
      exact analyticAt_const.div (analyticAt_id.sub analyticAt_const) (sub_ne_zero.mpr hne)
    · simpa only [hj, ite_false] using analyticAt_const
  obtain ⟨σ, hσ, hae⟩ := exists_subseq_forall_ae_tendsto
    (fun j ↦ volume.restrict (ball (𝒰.ctr j) (𝒰.R j / 4)))
    (fun j n z ↦ ((g n : X → ℝ) ((𝒰.φ j).symm z) + 𝒰.corr c Complex.reCLM j z - (f j z).re) - K j n)
    (fun j n ↦ by
      refine ContinuousOn.aestronglyMeasurable ?_ isOpen_ball.measurableSet
      refine ((ContinuousOn.add ?_ fun z hz ↦ ?_).sub ?_).sub continuousOn_const
      · exact (((g n).2 (𝒰.pt j)).continuousOn).mono (hrt j)
      · exact (DiscCover.contDiffAt_corr (n := 0) _ j
          (ball_subset_closedBall (hrB j hz))).continuousAt.continuousWithinAt
      · exact Complex.continuous_re.comp_continuousOn (hf j).1.continuousOn)
    fun j ↦ (hf j).2
  obtain ⟨E, hE⟩ := 𝒰.exists_adjust
    (fun k q ↦ (g (σ k) : X → ℝ) q + zeroExt (𝒰.pt 𝒰.o) (𝒰.cut c Complex.reCLM) q)
    (fun j k ↦ K j (σ k)) (fun j q ↦ (F j (𝒰.φ j q)).re)
    (fun j ↦ by
      filter_upwards [(ae_restrict_iff' isOpen_ball.measurableSet).mp (hae j)] with z hz hzb
      have h1 := (hz hzb).add_const (F j z).re
      rw [zero_add] at h1
      rw [(𝒰.φ j).right_inv (hrt j hzb)]
      refine h1.congr fun k ↦ ?_
      by_cases hj : j = 𝒰.o
      · subst hj
        simp only [hF, DiscCover.corr_o, zeroExt_symm _ (hrt _ hzb), DiscCover.cut, ite_true,
          Complex.add_re, Complex.reCLM_apply]
        ring
      · simp only [hF, DiscCover.corr_of_ne _ hj, hj, ite_false, Function.comp_apply, add_zero]
        ring)
    (fun j q hq hqp ↦ Complex.continuous_re.continuousAt.comp
      ((hFa j q hq hqp).continuousAt.comp ((𝒰.φ j).continuousAt hq.1)))
  choose idx hidx using 𝒰.cover
  -- the global function agrees with each local one
  have hu : ∀ j, ∀ q ∈ coordDisc (𝒰.pt j) (𝒰.R j / 4), q ≠ 𝒰.pt 𝒰.o →
      (F (idx q) (𝒰.φ (idx q) q)).re + E (idx q) = (F j (𝒰.φ j q)).re + E j :=
    fun j q hq hqp ↦ hE (idx q) j q ⟨hidx q, hq⟩ hqp
  refine ⟨fun q ↦ (F (idx q) (𝒰.φ (idx q) q)).re + E (idx q), fun x hx ↦ ?_,
    fun z ↦ (f 𝒰.o z).re + E 𝒰.o, ?_, ?_⟩
  · have hxj := hidx x
    have hsymm : ∀ᶠ z in 𝓝 (chartAt ℂ x x), (chartAt ℂ x).symm z ∈
        coordDisc (𝒰.pt (idx x)) (𝒰.R (idx x) / 4) ∧ (chartAt ℂ x).symm z ≠ 𝒰.pt 𝒰.o := by
      have h1 := (chartAt ℂ x).continuousAt_symm (mem_chart_target ℂ x)
      rw [ContinuousAt, (chartAt ℂ x).left_inv (mem_chart_source ℂ x)] at h1
      exact h1.eventually (((isOpen_coordDisc _ _).eventually_mem hxj).and
        (isOpen_ne.eventually_mem hx))
    have hself : (chartAt ℂ x).symm (chartAt ℂ x x) = x :=
      (chartAt ℂ x).left_inv (mem_chart_source ℂ x)
    have ha : AnalyticAt ℂ (fun z ↦ F (idx x) (trans (𝒰.pt (idx x)) x z) + (E (idx x) : ℂ))
        (chartAt ℂ x x) := by
      have h1 : AnalyticAt ℂ (F (idx x)) (trans (𝒰.pt (idx x)) x (chartAt ℂ x x)) := by
        rw [trans, Function.comp_apply, hself]
        exact hFa _ x hxj hx
      exact (h1.comp (analyticAt_trans (mem_chart_target ℂ x) (by rw [hself]; exact hxj.1))).add
        analyticAt_const
    refine (harmonicAt_congr_nhds ?_).mp ha.harmonicAt_re
    filter_upwards [hsymm] with z hz
    simpa using (hu _ _ hz.1 hz.2).symm
  · have ha : AnalyticAt ℂ (fun z ↦ f 𝒰.o z + (E 𝒰.o : ℂ)) (𝒰.ctr 𝒰.o) :=
      ((hf 𝒰.o).1.analyticAt (ball_mem_nhds _ (hr _))).add analyticAt_const
    simpa using ha.harmonicAt_re
  · rw [eventually_nhdsWithin_iff]
    filter_upwards [ball_mem_nhds (𝒰.ctr 𝒰.o) (hr _)] with z hz hzo
    have hzt := hrt _ hz
    have hqp : (𝒰.φ 𝒰.o).symm z ≠ 𝒰.pt 𝒰.o := fun h ↦ hzo (by
      rw [mem_singleton_iff, ← (𝒰.φ 𝒰.o).right_inv hzt, h])
    refine (hu 𝒰.o _ (symm_mem_coordDisc (hrt _) hz) hqp).trans ?_
    rw [(𝒰.φ 𝒰.o).right_inv hzt]
    simp only [hF, ite_true, Complex.add_re, DiscCover.pole]
    ring

end RiemannSurface
