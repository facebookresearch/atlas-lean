/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import MathlibExt.Analysis.PDE.PoissonDirichlet
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import MathlibExt.Analysis.Distribution.TestFunctionPartitionOfUnity

/-!
# Uniqueness for homogeneous boundary value problems in divergence form

Let `Ω ⊆ ℝⁿ` be bounded and open, and let a scalar function `u` and a vector field `J`, the flux,
satisfy `div J = 0` and `c |∇u|² ≤ J · ∇u` in `Ω` for some `c > 0`; for instance `J = A ∇u` with `A`
uniformly elliptic. Homogeneous boundary conditions leave only trivial solutions.

* `ae_const_of_weak_neumann`: let `Ω` be connected with `C¹` boundary, and let `u`, its weak
  gradient `∇u` and `J` lie in `L²(Ω)`. If `∫_Ω J · ∇φ = 0` for every `φ ∈ C_c^∞(ℝⁿ)`, then `∇u = 0`
  almost everywhere and `u` is almost everywhere constant.
* `ae_zero_of_weak_dirichlet`: let `n ≥ 1`, `u ∈ H¹₀(Ω)` and `J ∈ L²(Ω)`. If `∫_Ω J · ∇φ = 0` for
  every `φ ∈ C_c^∞(Ω)`, then `∇u = 0` and `u = 0` almost everywhere.
* `const_of_classical_neumann`: let `Ω` be connected with `C¹` boundary, and let `u` and `J` be
  differentiable in `Ω` and continuous on its closure. If `J` is tangent to the boundary, then `u`
  is constant in `Ω`.
* `zero_of_classical_dirichlet`: let `n ≥ 1`, let `u` and `J` be differentiable in `Ω`, and let `u`
  be continuous on the closure of `Ω`. If `u = 0` on the boundary, then `u = 0` in `Ω`.

In the classical statements the derivatives of `u` and `J` exist at every point of `Ω` but need not
be continuous.

## Conventions

* `ℝⁿ` is `E n = EuclideanSpace ℝ (Fin n)`. Test functions, weak partial derivatives and `H¹₀(Ω)`
  are `IsTestFunctionOn`, `IsWeakPartialDerivOn` and `MemH10On`, and `div J = ∑ᵢ ∂ᵢJᵢ`.
* The boundary is `C¹` when near each `p ∈ ∂Ω` the set `Ω` is `{ρ < 0}` for a function `ρ` that is
  `C¹` at `p` with `Dρ(p) ≠ 0`. The vector `J(p)` is tangent to the boundary when `Dρ(p) J(p) = 0`.
-/

public section

namespace MathlibExt.Analysis.PDE.DivergenceFormUniqueness

open MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace Convolution Gradient Distributions
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted
  (IsTestFunctionOn IsWeakPartialDerivOn MemH10On)
open MathlibExt.Analysis.Distribution.TestFunctionPartitionOfUnityWanted

variable {n : ℕ} {Ω : Set (E n)}

/-! ### Gradients -/

private theorem gradient_apply (φ : E n → ℝ) (x : E n) (i : Fin n) :
    gradient φ x i = partialDeriv i φ x := by
  have h := inner_gradient_left (𝕜 := ℝ) (f := φ) (x := x) (y := EuclideanSpace.single i 1)
  rw [EuclideanSpace.inner_single_right] at h
  simpa [partialDeriv] using h

private theorem inner_gradient_eq_sum (v : E n) (φ : E n → ℝ) (x : E n) :
    ⟪v, gradient φ x⟫ = ∑ i, v i * partialDeriv i φ x := by
  simp only [PiLp.inner_apply, gradient_apply]
  exact Finset.sum_congr rfl fun i _ => by simp [mul_comm]

private theorem inner_gradient (f : E n → ℝ) (x y : E n) : ⟪y, gradient f x⟫ = fderiv ℝ f x y := by
  rw [real_inner_comm, inner_gradient_left]

private theorem norm_gradient (f : E n → ℝ) (x : E n) : ‖gradient f x‖ = ‖fderiv ℝ f x‖ := by
  simp [gradient]

private theorem continuous_gradient {φ : E n → ℝ} (hφ : ContDiff ℝ 1 φ) : Continuous (gradient φ) :=
  (InnerProductSpace.toDual ℝ (E n)).symm.continuous.comp (hφ.continuous_fderiv one_ne_zero)

private theorem hasCompactSupport_gradient {φ : E n → ℝ} (hφ : HasCompactSupport φ) :
    HasCompactSupport (gradient φ) :=
  (hφ.fderiv ℝ).comp_left (map_zero _)

private theorem eq_zero_of_single {L : E n →L[ℝ] ℝ}
    (h : ∀ i, L (EuclideanSpace.single i 1) = 0) : L = 0 := by
  have h0 : L.toLinearMap = 0 :=
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.ext fun i => by simpa using h i
  exact ContinuousLinearMap.coe_injective h0

-- A coercive flux dominates the gradient.
private theorem norm_le_of_coercive {c : ℝ} (hc : 0 < c) {v J : E n} (h : c * ‖v‖ ^ 2 ≤ ⟪J, v⟫) :
    ‖v‖ ≤ ‖J‖ / c := by
  rw [le_div_iff₀ hc]
  rcases (norm_nonneg v).eq_or_lt with h0 | h0
  · rw [← h0]; simp
  · have := h.trans (real_inner_le_norm J v)
    nlinarith

/-! ### Functions with vanishing gradient -/

-- A locally integrable function with zero weak gradient is constant near each point.
private theorem exists_ball_ae_const {u : E n → ℝ} (hΩ : IsOpen Ω) (hu : LocallyIntegrableOn u Ω)
    (hw : ∀ i, IsWeakPartialDerivOn Ω i u (fun _ => 0)) {p : E n} (hp : p ∈ Ω) :
    ∃ r > 0, ∃ k : ℝ, ∀ᵐ x, x ∈ Metric.ball p r → u x = k := by
  obtain ⟨R, hR, hRΩ⟩ := Metric.isOpen_iff.1 hΩ p hp
  set r := R / 3 with hr
  have hr0 : 0 < r := by positivity
  have hsub : Metric.closedBall p (2 * r) ⊆ Ω :=
    (Metric.closedBall_subset_ball (by rw [hr]; linarith)).trans hRΩ
  -- cut `u` off outside the closed ball
  set v : E n → ℝ := (Metric.closedBall p (2 * r)).indicator u with hv
  have hvi : LocallyIntegrable v :=
    ((hu.integrableOn_compact_subset hsub (isCompact_closedBall p _)).integrable_indicator
      Metric.isClosed_closedBall.measurableSet).locallyIntegrable
  let B (m : ℕ) : ContDiffBump (0 : E n) :=
    ⟨r / (m + 2) / 2, r / (m + 2), by positivity, half_lt_self (by positivity)⟩
  have hB (m : ℕ) : (B m).rOut ≤ r := by
    change r / ((m : ℝ) + 2) ≤ r
    exact div_le_self hr0.le (by linarith [Nat.cast_nonneg (α := ℝ) m])
  have hlim : Tendsto (fun m => (B m).rOut) atTop (𝓝 0) := by
    change Tendsto (fun m : ℕ => r / ((m : ℝ) + 2)) atTop (𝓝 0)
    exact tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  let K (m : ℕ) : E n → ℝ := (B m).normed volume
  let w (m : ℕ) : E n → ℝ := v ⋆[ContinuousLinearMap.mul ℝ ℝ] K m
  have hKs (m : ℕ) : ContDiff ℝ ∞ (K m) := (B m).contDiff_normed
  have hKc (m : ℕ) : HasCompactSupport (K m) := (B m).hasCompactSupport_normed
  have hderiv (m : ℕ) (x : E n) : HasFDerivAt (w m)
      ((v ⋆[(ContinuousLinearMap.mul ℝ ℝ).precompR (E n)] fderiv ℝ (K m)) x) x :=
    (hKc m).hasFDerivAt_convolution_right _ hvi ((hKs m).of_le (by simp)) x
  have hzero (m : ℕ) (x : E n) (hx : x ∈ Metric.ball p r) : fderiv ℝ (w m) x = 0 := by
    refine eq_zero_of_single fun i => ?_
    rw [(hderiv m x).fderiv, convolution_precompR_apply _ hvi ((hKc m).fderiv ℝ)
      ((hKs m).continuous_fderiv (by simp)), convolution_mul]
    let φ : E n → ℝ := fun z => K m (x - z)
    have hφs : tsupport φ ⊆ Metric.closedBall p (2 * r) := by
      refine closure_minimal (fun z hz => ?_) Metric.isClosed_closedBall
      have hz' : x - z ∈ Function.support (K m) := hz
      rw [(B m).support_normed_eq, mem_ball_zero_iff, ← dist_eq_norm] at hz'
      rw [Metric.mem_closedBall, dist_comm]
      have h1 := dist_triangle p x z
      have h2 := Metric.mem_ball'.1 hx
      linarith [hB m]
    have hφ : IsTestFunctionOn Ω φ :=
      ⟨(hKs m).comp (contDiff_const.sub contDiff_id),
        (hKc m).comp_homeomorph (Homeomorph.subLeft x), hφs.trans hsub⟩
    have hD (z : E n) : partialDeriv i φ z =
        -fderiv ℝ (K m) (x - z) (EuclideanSpace.single i 1) := by
      have h1 : HasFDerivAt φ ((fderiv ℝ (K m) (x - z)).comp (-ContinuousLinearMap.id ℝ (E n))) z :=
        ((hKs m).differentiable (by simp) (x - z)).hasFDerivAt.comp z
          ((hasFDerivAt_id z).const_sub x)
      simp [partialDeriv, h1.fderiv]
    have h := hw i φ hφ
    rw [← integral_indicator hΩ.measurableSet] at h
    have hEq : (fun z => v z * fderiv ℝ (K m) (x - z) (EuclideanSpace.single i 1)) =
        fun z => -Ω.indicator (fun z => u z * partialDeriv i φ z) z := by
      funext z
      by_cases hz : z ∈ Metric.closedBall p (2 * r)
      · simp [hv, indicator_of_mem hz, indicator_of_mem (hsub hz), hD]
      · have h0 : partialDeriv i φ z = 0 := by
          have : z ∉ tsupport φ := fun h => hz (hφs h)
          simp [partialDeriv, fderiv_of_notMem_tsupport ℝ this]
        have h1 : fderiv ℝ (K m) (x - z) (EuclideanSpace.single i 1) = 0 := by
          rw [hD] at h0; linarith
        simp [h1, h0, indicator]
    rw [hEq, integral_neg, h]
    simp
  have hconst (m : ℕ) {x y : E n} (hx : x ∈ Metric.ball p r) (hy : y ∈ Metric.ball p r) :
      w m x = w m y :=
    Metric.isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball p r).isPreconnected
      (fun z _ => (hderiv m z).differentiableAt.differentiableWithinAt) (fun z hz => hzero m z hz)
      hx hy
  have hae : ∀ᵐ x, Tendsto (fun m => w m x) atTop (𝓝 (v x)) := by
    have h := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (φ := B) (K := 2)
      hlim (.of_forall fun m => by change _ ≤ 2 * (r / ((m : ℝ) + 2) / 2); simp [B]; linarith) hvi
    filter_upwards [h] with x hx
    refine hx.congr fun m => ?_
    change _ = (v ⋆[ContinuousLinearMap.mul ℝ ℝ] K m) x
    rw [convolution_lsmul_swap, convolution_mul]
    exact integral_congr_ae (.of_forall fun z => by simp [K, mul_comm])
  obtain ⟨y, hy, hyt⟩ := ((frequently_ae_mem_iff.2
    (Metric.measure_ball_pos volume p hr0).ne').and_eventually hae).exists
  refine ⟨r, hr0, v y, ?_⟩
  filter_upwards [hae] with x hx hxp
  have hx' : v x = u x := indicator_of_mem
    (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hxp)) u
  rw [← hx']
  exact tendsto_nhds_unique (hx.congr fun m => hconst m hxp hy) hyt

-- A locally integrable function with zero weak gradient on a connected open set is constant.
private theorem ae_const_of_weakGradient_zero {u : E n → ℝ} (hΩ : IsOpen Ω) (hc : IsPreconnected Ω)
    (hu : LocallyIntegrableOn u Ω) (hw : ∀ i, IsWeakPartialDerivOn Ω i u (fun _ => 0)) :
    ∃ k : ℝ, ∀ᵐ x ∂volume.restrict Ω, u x = k := by
  choose! r hr k hk using fun p (hp : p ∈ Ω) => exists_ball_ae_const hΩ hu hw hp
  have hloc (p : E n) (hp : p ∈ Ω) : k =ᶠ[𝓝 p] fun _ => k p := by
    filter_upwards [Metric.ball_mem_nhds p (hr p hp), hΩ.mem_nhds hp] with q hq hqΩ
    have hpos : volume (Metric.ball p (r p) ∩ Metric.ball q (r q)) ≠ 0 :=
      ((Metric.isOpen_ball.inter Metric.isOpen_ball).measure_pos volume
        ⟨q, hq, Metric.mem_ball_self (hr q hqΩ)⟩).ne'
    obtain ⟨z, hz, h1, h2⟩ := ((frequently_ae_mem_iff.2 hpos).and_eventually
      ((hk p hp).and (hk q hqΩ))).exists
    rw [← h1 hz.1, ← h2 hz.2]
  obtain ⟨a, ha⟩ := hΩ.exists_is_const_of_fderiv_eq_zero (𝕜 := ℝ) (f := k) hc
    (fun p hp => ((hloc p hp).differentiableAt_iff.2
      (differentiableAt_const _)).differentiableWithinAt)
    (fun p hp => by rw [(hloc p hp).fderiv_eq]; simp)
  refine ⟨a, (ae_restrict_iff' hΩ.measurableSet).2 ?_⟩
  refine measure_null_of_locally_null _ fun x hx => ?_
  simp only [mem_compl_iff, mem_ofPred_eq, Classical.not_imp] at hx
  refine ⟨Metric.ball x (r x) ∩ {y | ¬ (y ∈ Ω → u y = a)}, ?_, ?_⟩
  · rw [inter_comm]
    exact inter_mem_nhdsWithin _ (Metric.ball_mem_nhds x (hr x hx.1))
  · refine measure_mono_null (fun y hy => ?_) (hk x hx.1)
    simp only [mem_compl_iff, mem_ofPred_eq, Classical.not_imp]
    refine ⟨hy.1, fun h => ?_⟩
    have := hy.2
    simp only [mem_ofPred_eq, Classical.not_imp] at this
    exact this.2 (h.trans (ha x hx.1))

private theorem integrable_mul_of_tsupport {f g : E n → ℝ} (hf : ContinuousOn f Ω)
    (hg : Continuous g) (hgc : HasCompactSupport g) (hgs : tsupport g ⊆ Ω) :
    Integrable fun x => f x * g x := by
  have hs : Function.support (fun x => f x * g x) ⊆ tsupport g := fun x hx =>
    subset_tsupport g fun h => hx (by simp [h])
  exact (integrableOn_iff_integrable_of_support_subset hs).1
    (((hf.mono hgs).mul hg.continuousOn).integrableOn_compact hgc)

-- The partial derivatives of a differentiable function with bounded gradient are its weak partial
-- derivatives.
private theorem isWeakPartialDerivOn_of_differentiableOn (hΩ : IsOpen Ω) {u : E n → ℝ} {C : ℝ}
    (hu : DifferentiableOn ℝ u Ω) (hC : ∀ᵐ x ∂volume.restrict Ω, ‖fderiv ℝ u x‖ ≤ C) (i : Fin n) :
    IsWeakPartialDerivOn Ω i u (partialDeriv i u) := by
  intro φ hφ
  have hz (x : E n) (hx : x ∉ Ω) : x ∉ tsupport φ := fun h => hx (hφ.2.2 h)
  have hd : Continuous fun x => fderiv ℝ φ x (EuclideanSpace.single i 1) :=
    (hφ.1.continuous_fderiv (by simp)).clm_apply continuous_const
  have hi : Integrable fun x => fderiv ℝ u x (EuclideanSpace.single i 1) * φ x := by
    refine ((hφ.1.continuous.integrable_of_hasCompactSupport hφ.2.1).norm.const_mul C).mono'
      (((measurable_fderiv_apply_const ℝ u _).aestronglyMeasurable).mul
        hφ.1.continuous.aestronglyMeasurable) ?_
    filter_upwards [(ae_restrict_iff' hΩ.measurableSet).1 hC] with x hx
    by_cases hxΩ : x ∈ Ω
    · rw [norm_mul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      simpa using (fderiv ℝ u x).le_of_opNorm_le (hx hxΩ) (EuclideanSpace.single i (1 : ℝ))
    · simp [image_eq_zero_of_notMem_tsupport (hz x hxΩ)]
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (f := u) (g := φ)
    (v := EuclideanSpace.single i 1) hi
    (integrable_mul_of_tsupport hu.continuousOn hd (hφ.2.1.fderiv_apply (𝕜 := ℝ) _)
      ((tsupport_fderiv_apply_subset ℝ _).trans hφ.2.2))
    (integrable_mul_of_tsupport hu.continuousOn hφ.1.continuous hφ.2.1 hφ.2.2)
    (fun x hx => hu.differentiableAt (hΩ.mem_nhds (hφ.2.2 hx)))
    (fun x _ => hφ.1.differentiable (by simp) x)
  rwa [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      simp [partialDeriv, fderiv_of_notMem_tsupport ℝ (hz x hx)],
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      simp [image_eq_zero_of_notMem_tsupport (hz x hx)]]

-- A differentiable function whose derivative vanishes almost everywhere is constant.
private theorem const_of_ae_fderiv_eq_zero {w : E n → ℝ} (hΩ : IsOpen Ω) (hc : IsPreconnected Ω)
    (hw : DifferentiableOn ℝ w Ω) (h0 : ∀ᵐ x ∂volume.restrict Ω, fderiv ℝ w x = 0) :
    ∃ k : ℝ, ∀ x ∈ Ω, w x = k := by
  obtain ⟨k, hk⟩ := ae_const_of_weakGradient_zero hΩ hc
    (hw.continuousOn.locallyIntegrableOn hΩ.measurableSet) fun i φ hφ => by
      rw [isWeakPartialDerivOn_of_differentiableOn hΩ hw (C := 0)
        (h0.mono fun x hx => by simp [hx]) i φ hφ]
      refine congrArg _ (integral_congr_ae ?_)
      filter_upwards [h0] with x hx
      simp [partialDeriv, hx]
  exact ⟨k, Measure.eqOn_open_of_ae_eq hk hΩ hw.continuousOn continuousOn_const⟩

/-! ### Divergence-free fluxes and compactly supported functions -/

-- The divergence of a compactly supported differentiable field integrates to zero.
private theorem integral_divergence_eq_zero {V : E n → E n} (hV : Differentiable ℝ V)
    (hc : HasCompactSupport V)
    (hi : Integrable fun x => ∑ i, fderiv ℝ V x (EuclideanSpace.single i 1) i) :
    ∫ x, ∑ i, fderiv ℝ V x (EuclideanSpace.single i 1) i = 0 := by
  cases n with
  | zero => simp
  | succ m =>
    obtain ⟨R, hR, hVR⟩ := hc.isCompact.isBounded.exists_pos_norm_le
    have hV0 (x : E (m + 1)) (i : Fin (m + 1)) (hx : R + 1 ≤ |x i|) : x ∉ tsupport V := fun h => by
      have h1 : |x i| ≤ ‖x‖ := by simpa using PiLp.norm_apply_le x i
      linarith [hVR x h]
    let e := EuclideanSpace.equiv (Fin (m + 1)) ℝ
    have hmp := PiLp.volume_preserving_toLp (Fin (m + 1))
    have hemb : MeasurableEmbedding (WithLp.toLp 2 : (Fin (m + 1) → ℝ) → E (m + 1)) :=
      (MeasurableEquiv.toLp 2 (Fin (m + 1) → ℝ)).measurableEmbedding
    let f : (Fin (m + 1) → ℝ) → Fin (m + 1) → ℝ := fun y => e (V (e.symm y))
    let f' (y : Fin (m + 1) → ℝ) : (Fin (m + 1) → ℝ) →L[ℝ] Fin (m + 1) → ℝ :=
      (e : E (m + 1) →L[ℝ] _).comp ((fderiv ℝ V (e.symm y)).comp (e.symm : _ →L[ℝ] E (m + 1)))
    have hf (y : Fin (m + 1) → ℝ) : HasFDerivAt f (f' y) y :=
      e.hasFDerivAt.comp y ((hV _).hasFDerivAt.comp y e.symm.hasFDerivAt)
    have hsum (y : Fin (m + 1) → ℝ) : ∑ i, f' y (Pi.single i 1) i =
        ∑ i, fderiv ℝ V (WithLp.toLp 2 y) (EuclideanSpace.single i 1) i := rfl
    have key := integral_divergence_of_hasFDerivAt_off_countable
      (fun _ => -(R + 1)) (fun _ => R + 1) (fun _ => by linarith) f f' ∅ countable_empty
      (fun y _ => (hf y).continuousAt.continuousWithinAt) (fun y _ => hf y)
      (by simp only [hsum]; exact ((hmp.integrable_comp_emb hemb).2 hi).integrableOn)
    have hface (i : Fin (m + 1)) (c : ℝ) (hc : R + 1 ≤ |c|) (y : Fin m → ℝ) :
        f (i.insertNth c y) i = 0 := by
      have h := image_eq_zero_of_notMem_tsupport
        (hV0 (e.symm (i.insertNth c y)) i (by simpa [e] using hc))
      simp [f, h]
    have hR1 : R + 1 ≤ |R + 1| := le_abs_self _
    simp only [hsum, hface _ _ hR1, hface _ _ (hR1.trans_eq (abs_neg _).symm), integral_zero,
      sub_zero, Finset.sum_const_zero] at key
    rw [← hmp.integral_comp hemb, ← key]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_).symm
    obtain ⟨i, hi⟩ : ∃ i, R + 1 ≤ |y i| := by
      by_contra! h
      exact hy ⟨fun i => (abs_lt.1 (h i)).1.le, fun i => (abs_lt.1 (h i)).2.le⟩
    simp [fderiv_of_notMem_tsupport ℝ (hV0 (WithLp.toLp 2 y) i hi)]

-- A divergence-free flux is orthogonal to the gradient of a function compactly supported in `Ω`.
private theorem integral_inner_gradient_eq_zero {J : E n → E n} {g : E n → ℝ} {C : ℝ}
    (hΩ : IsOpen Ω) (hJ : DifferentiableOn ℝ J Ω)
    (hdiv : ∀ x ∈ Ω, ∑ i, fderiv ℝ J x (EuclideanSpace.single i 1) i = 0)
    (hg : DifferentiableOn ℝ g Ω) (hgc : HasCompactSupport g) (hgs : tsupport g ⊆ Ω)
    (hgb : ∀ x ∈ Ω, ‖gradient g x‖ ≤ C) :
    Integrable (fun x => ⟪J x, gradient g x⟫) ∧ ∫ x, ⟪J x, gradient g x⟫ = 0 := by
  let V : E n → E n := fun x => g x • J x
  have hVs : tsupport V ⊆ tsupport g := closure_mono fun x hx hx0 => hx (by simp [V, hx0])
  have hV : Differentiable ℝ V := fun x => by
    by_cases hx : x ∈ tsupport g
    · have hn := hΩ.mem_nhds (hgs hx)
      exact (hg.differentiableAt hn).smul (hJ.differentiableAt hn)
    · exact (HasFDerivAt.of_notMem_tsupport ℝ fun h => hx (hVs h)).differentiableAt
  have hdivV (x : E n) : ∑ i, fderiv ℝ V x (EuclideanSpace.single i 1) i =
      ⟪J x, gradient g x⟫ := by
    by_cases hx : x ∈ tsupport g
    · have hn := hΩ.mem_nhds (hgs hx)
      have h1 := (hg.differentiableAt hn).hasFDerivAt.smul (hJ.differentiableAt hn).hasFDerivAt
      have h2 : fderiv ℝ V x = _ := h1.fderiv
      rw [h2, inner_gradient_eq_sum]
      simp only [add_apply, smul_apply,
        ContinuousLinearMap.smulRight_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        Finset.sum_add_distrib, ← Finset.mul_sum, hdiv x (hgs hx), mul_zero, zero_add, partialDeriv]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    · have h1 : fderiv ℝ V x = 0 := fderiv_of_notMem_tsupport ℝ fun h => hx (hVs h)
      simp [h1, gradient, fderiv_of_notMem_tsupport ℝ hx]
  have hi : Integrable fun x => ⟪J x, gradient g x⟫ := by
    have hs : Function.support (fun x => ⟪J x, gradient g x⟫) ⊆ tsupport g := fun x hx => by
      by_contra h
      exact hx (by simp [gradient, fderiv_of_notMem_tsupport ℝ h])
    have hJc : ContinuousOn J (tsupport g) := hJ.continuousOn.mono hgs
    obtain ⟨M, hM⟩ := hgc.isCompact.exists_bound_of_continuousOn hJc
    refine (integrableOn_iff_integrable_of_support_subset hs).1 (IntegrableOn.of_bound
      hgc.isCompact.measure_lt_top ((hJc.aestronglyMeasurable hgc.isCompact.measurableSet).inner
        ((InnerProductSpace.toDual ℝ (E n)).symm.continuous.measurable.comp
          (measurable_fderiv ℝ g)).aestronglyMeasurable) (M * C) ?_)
    filter_upwards [ae_restrict_mem hgc.isCompact.measurableSet] with x hx
    exact (norm_inner_le_norm _ _).trans (mul_le_mul (hM x hx) (hgb x (hgs hx)) (norm_nonneg _)
      ((norm_nonneg _).trans (hM x hx)))
  refine ⟨hi, ?_⟩
  have h := integral_divergence_eq_zero hV (hgc.mono' ?_) (by simpa only [hdivV] using hi)
  · simpa only [hdivV] using h
  · exact (subset_tsupport V).trans hVs

/-! ### Localization -/

private theorem integrable_inner {μ : Measure (E n)} {F G : E n → E n} (hF : MemLp F 2 μ)
    (hG : MemLp G 2 μ) : Integrable (fun x => ⟪F x, G x⟫) μ :=
  (hF.norm.integrable_mul hG.norm).mono' (hF.aestronglyMeasurable.inner hG.aestronglyMeasurable)
    (.of_forall fun x => norm_inner_le_norm (F x) (G x))

private theorem memLp_cutoff {μ : Measure (E n)} {u φ : E n → ℝ} {G : E n → E n}
    (hu : MemLp u 2 μ) (hG : MemLp G 2 μ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    MemLp (fun x => φ x • G x + u x • gradient φ x) 2 μ := by
  have hφ' := continuous_gradient (hφ.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞))
  obtain ⟨C, hC⟩ := hφ.continuous.bounded_above_of_compact_support hφc
  obtain ⟨C', hC'⟩ := hφ'.bounded_above_of_compact_support (hasCompactSupport_gradient hφc)
  refine (hG.of_le_mul (c := C) (hφ.continuous.aestronglyMeasurable.smul hG.aestronglyMeasurable)
    (.of_forall fun x => ?_)).add (hu.of_le_mul (c := C')
      (hu.aestronglyMeasurable.smul hφ'.aestronglyMeasurable) (.of_forall fun x => ?_))
  · rw [Pi.smul_apply', norm_smul]
    exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)
  · rw [norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hC' x) (norm_nonneg _)

-- If `F` is orthogonal to the gradients of the localizations `χ u`, for `χ` supported near any
-- given point of the closure, then it is orthogonal to the gradient `G` of `u`.
private theorem integral_inner_eq_zero_of_local (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {u : E n → ℝ} {F G : E n → E n}
    (hu : MemLp u 2 (volume.restrict Ω)) (hF : MemLp F 2 (volume.restrict Ω))
    (hG : MemLp G 2 (volume.restrict Ω))
    (hloc : ∀ p ∈ closure Ω, ∃ U : Set (E n), IsOpen U ∧ p ∈ U ∧ ∀ χ : E n → ℝ,
      IsTestFunctionOn U χ → ∫ x in Ω, ⟪F x, χ x • G x + u x • gradient χ x⟫ = 0) :
    ∫ x in Ω, ⟪F x, G x⟫ = 0 := by
  choose! U hUo hpU hU using hloc
  obtain ⟨t, ht, hcov⟩ := hb.isCompact_closure.elim_nhds_subcover U
    fun p hp => (hUo p hp).mem_nhds (hpU p hp)
  obtain ⟨φ, -, hφs, hφ1⟩ := testFunction_partitionOfUnity (ι := t) hb.isCompact_closure
    (U := fun i => ⟨U i, hUo i (ht i i.2)⟩) fun x hx => by
      obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (hcov hx)
      exact mem_iUnion.2 ⟨⟨i, hi⟩, hxi⟩
  have hsum (x : E n) (hx : x ∈ Ω) : ∑ i, gradient (φ i) x = 0 := by
    have h1 : (fun y => ∑ i, φ i y) =ᶠ[𝓝 x] fun _ => 1 := by
      filter_upwards [hΩ.mem_nhds hx] with y hy using hφ1 y (subset_closure hy)
    have h2 : fderiv ℝ (fun y => ∑ i, φ i y) x = 0 := by
      rw [h1.fderiv_eq]; simp
    rw [fderiv_fun_sum fun i _ => (φ i).contDiff.differentiable (by simp) x] at h2
    simp only [gradient, ← map_sum, h2, map_zero]
  have hEq : ∫ x in Ω, ⟪F x, G x⟫ =
      ∫ x in Ω, ∑ i, ⟪F x, φ i x • G x + u x • gradient (φ i) x⟫ := by
    refine setIntegral_congr_fun hΩ.measurableSet fun x hx => ?_
    rw [← inner_sum, Finset.sum_add_distrib, ← Finset.sum_smul, ← Finset.smul_sum, hsum x hx,
      hφ1 x (subset_closure hx), one_smul, smul_zero, add_zero]
  rw [hEq, integral_finsetSum _ fun i _ => integrable_inner hF
    (memLp_cutoff hu hG (φ i).contDiff (φ i).hasCompactSupport)]
  exact Finset.sum_eq_zero fun i _ => hU i (ht i i.2) _
    ⟨(φ i).contDiff, (φ i).hasCompactSupport, hφs i⟩

/-! ### The boundary -/

private theorem eventually_pos_of_fderiv {f : E n → ℝ} {L : E n →L[ℝ] ℝ} {q v : E n}
    (h : HasFDerivAt f L q) (h0 : f q = 0) (hv : 0 < L v) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < f (q + s • v) := by
  have h1 := (hasDerivAt_iff_tendsto_slope_zero.1 (h.hasLineDerivAt v)).mono_left
    (nhdsWithin_mono 0 (show Ioi (0 : ℝ) ⊆ {0}ᶜ from fun s hs => ne_of_gt hs))
  filter_upwards [h1.eventually_const_lt hv, self_mem_nhdsWithin] with s hs hs0
  have hs0' : (0 : ℝ) < s := hs0
  simp only [zero_add, zero_smul, add_zero, h0, sub_zero, smul_eq_mul] at hs
  exact (pos_iff_pos_of_mul_pos hs).1 (inv_pos.2 hs0')

-- The tangent hyperplane of the boundary does not depend on the defining function.
private theorem tangent_of_tangent {ρ₁ ρ₂ : E n → ℝ} {L₁ L₂ : E n →L[ℝ] ℝ} {q v : E n}
    (h1 : HasFDerivAt ρ₁ L₁ q) (h2 : HasFDerivAt ρ₂ L₂ q) (hz1 : ρ₁ q = 0) (hz2 : ρ₂ q = 0)
    (hne : L₂ ≠ 0) (hiff : ∀ᶠ x in 𝓝 q, ρ₁ x < 0 → ρ₂ x < 0) (hv : L₂ v = 0) : L₁ v = 0 := by
  obtain ⟨z, hz⟩ : ∃ z, 0 < L₂ z := by
    obtain ⟨z, hz⟩ := DFunLike.ne_iff.1 hne
    rcases lt_or_gt_of_ne hz with h | h
    · exact ⟨-z, by simpa using h⟩
    · exact ⟨z, h⟩
  -- a direction decreasing `ρ₁` cannot increase `ρ₂`
  have key (y : E n) (hy : L₁ y < 0) (hy2 : 0 < L₂ y) : False := by
    have e1 := eventually_pos_of_fderiv (f := fun x => -ρ₁ x) (v := y) h1.neg (by simp [hz1])
      (by simpa using hy)
    have e2 := eventually_pos_of_fderiv h2 hz2 hy2
    have hc : Tendsto (fun s : ℝ => q + s • y) (𝓝[>] 0) (𝓝 q) := by
      have : ContinuousAt (fun s : ℝ => q + s • y) 0 := by fun_prop
      simpa using this.tendsto.mono_left nhdsWithin_le_nhds
    obtain ⟨s, h3, h4, h5⟩ := (e1.and (e2.and (hc.eventually hiff))).exists
    linarith [h5 (by linarith)]
  -- perturb `±v` by a small multiple of `z`
  have key2 (y : E n) (hy : L₁ y < 0) (hy0 : L₂ y = 0) : False := by
    have hc : Tendsto (fun s : ℝ => L₁ (y + s • z)) (𝓝[>] 0) (𝓝 (L₁ y)) := by
      have : ContinuousAt (fun s : ℝ => L₁ (y + s • z)) 0 := by fun_prop
      simpa using this.tendsto.mono_left nhdsWithin_le_nhds
    obtain ⟨s, h3, h4⟩ := ((hc.eventually_lt_const hy).and self_mem_nhdsWithin).exists
    refine key _ h3 ?_
    have h4' : (0 : ℝ) < s := h4
    simpa [hy0] using mul_pos h4' hz
  rcases lt_trichotomy (L₁ v) 0 with h | h | h
  · exact (key2 v h hv).elim
  · exact h
  · exact (key2 (-v) (by simpa using h) (by simp [hv])).elim

private theorem eq_zero_on_frontier (hΩ : IsOpen Ω) {q : E n} {ρ : E n → ℝ} (hq : q ∈ frontier Ω)
    (hc : ContinuousAt ρ q) (h : ∀ᶠ x in 𝓝 q, x ∈ Ω ↔ ρ x < 0) : ρ q = 0 := by
  have hqΩ : q ∉ Ω := by simpa [hΩ.interior_eq] using hq.2
  refine le_antisymm ?_ (not_lt.1 fun h0 => hqΩ (h.self_of_nhds.2 h0))
  by_contra! h0
  obtain ⟨x, hx, hx1, hx2⟩ := ((mem_closure_iff_frequently.1 hq.1).and_eventually
    (h.and (hc.eventually_const_lt h0))).exists
  exact (hx1.1 hx).not_gt hx2

-- Near a boundary point the defining function increases at a definite rate along some `ν`.
private theorem exists_chart {p : E n} {ρ : E n → ℝ} (h : ContDiffAt ℝ 1 ρ p)
    (h1 : fderiv ℝ ρ p ≠ 0)
    (h2 : ∀ᶠ x in 𝓝 p, x ∈ Ω ↔ ρ x < 0) :
    ∃ (U : Set (E n)) (ν : E n), IsOpen U ∧ p ∈ U ∧ ContDiffOn ℝ 1 ρ U ∧
      (∀ x ∈ U, x ∈ Ω ↔ ρ x < 0) ∧ ∀ x ∈ U, 1 / 2 ≤ fderiv ℝ ρ x ν := by
  obtain ⟨z, hz⟩ := DFunLike.ne_iff.1 h1
  have hz' : fderiv ℝ ρ p z ≠ 0 := hz
  let ν : E n := (fderiv ℝ ρ p z)⁻¹ • z
  have hν : fderiv ℝ ρ p ν = 1 := by simp [ν, inv_mul_cancel₀ hz']
  have hc : ContinuousAt (fun x => fderiv ℝ ρ x ν) p :=
    (h.fderiv_right (m := 0) (by norm_num)).continuousAt.clm_apply continuousAt_const
  have hev : ∀ᶠ x in 𝓝 p, ContDiffAt ℝ 1 ρ x ∧ (x ∈ Ω ↔ ρ x < 0) ∧ 1 / 2 ≤ fderiv ℝ ρ x ν :=
    (h.eventually (by simp)).and (h2.and ((hc.eventually_const_lt
      (by rw [hν]; norm_num : (1 / 2 : ℝ) < fderiv ℝ ρ p ν)).mono fun x hx => hx.le))
  exact ⟨interior {x | _}, ν, isOpen_interior, mem_interior_iff_mem_nhds.2 hev,
    fun x hx => (interior_subset hx).1.contDiffWithinAt, fun x hx => (interior_subset hx).2.1,
    fun x hx => (interior_subset hx).2.2⟩

-- Near a boundary point, small shifts by `-δ ν` lead from `Ω` into `Ω`.
private theorem exists_shift {p : E n} {ρ : E n → ℝ} (h : ContDiffAt ℝ 1 ρ p)
    (h1 : fderiv ℝ ρ p ≠ 0)
    (h2 : ∀ᶠ x in 𝓝 p, x ∈ Ω ↔ ρ x < 0) :
    ∃ r > 0, ∃ (ν : E n), ∃ κ > 0, ∃ δ₀ > 0, ∀ δ ∈ Ioo 0 δ₀, ∀ x ∈ Ω, ∀ z ∈ Metric.ball p r,
      ‖x - z - δ • ν‖ ≤ κ * δ → z ∈ Ω := by
  obtain ⟨w, hw⟩ := DFunLike.ne_iff.1 h1
  have hw' : fderiv ℝ ρ p w ≠ 0 := hw
  set L := fderiv ℝ ρ p with hL
  let ν : E n := (L w)⁻¹ • w
  have hν : L ν = 1 := by simp [ν, inv_mul_cancel₀ hw']
  set ε : ℝ := 1 / (4 * (‖ν‖ + 1)) with hε
  set κ : ℝ := 1 / (4 * (‖L‖ + 1)) with hκ
  have hν0 := norm_nonneg ν
  have hL0 := norm_nonneg L
  have hκ1 : κ ≤ 1 := by
    rw [hκ, div_le_one (by positivity)]; linarith
  have hLκ : ‖L‖ * κ ≤ 1 / 4 := by
    rw [hκ, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hεν : ε * (‖ν‖ + 1) = 1 / 4 := by rw [hε]; field_simp
  have hs := (h.hasStrictFDerivAt_fderiv one_ne_zero).isLittleO.def (by positivity : 0 < ε)
  obtain ⟨R, hR, hRs⟩ := Metric.eventually_nhds_iff_ball.1
    ((hs.and (((continuous_fst.tendsto (p, p)).eventually h2).and
      ((continuous_snd.tendsto (p, p)).eventually h2))))
  refine ⟨R / 2, by positivity, ν, κ, by positivity, R / (2 * (‖ν‖ + 1)), by positivity,
    fun δ hδ x hx z hz hxz => ?_⟩
  have hδ0 : 0 < δ := hδ.1
  have h3 : ‖x - z‖ ≤ δ * (‖ν‖ + 1) := by
    calc ‖x - z‖ = ‖(x - z - δ • ν) + δ • ν‖ := by rw [sub_add_cancel]
      _ ≤ κ * δ + δ * ‖ν‖ := (norm_add_le _ _).trans (add_le_add hxz
          (by rw [norm_smul, Real.norm_of_nonneg hδ0.le]))
      _ ≤ δ * (‖ν‖ + 1) := by nlinarith
  have h4 : ‖x - z‖ < R / 2 := by
    refine h3.trans_lt ?_
    have := (lt_div_iff₀ (by positivity)).1 hδ.2
    linarith
  have hzp : dist z p < R / 2 := hz
  have hxp : dist x p < R := by
    have := dist_triangle x z p
    rw [dist_eq_norm x z] at this
    linarith
  obtain ⟨h5, h6, h7⟩ := hRs (x, z) (by
    rw [Metric.mem_ball, Prod.dist_eq]; exact max_lt hxp (by linarith))
  have h8 : ρ x < 0 := h6.1 hx
  refine h7.2 ?_
  simp only at h5 ⊢
  have h9 : L (x - z) = δ + L (x - z - δ • ν) := by
    rw [map_sub L (x - z) (δ • ν), map_smul, hν]; simp
  have h10 : -(‖L‖ * (κ * δ)) ≤ L (x - z - δ • ν) :=
    (abs_le.1 ((L.le_opNorm _).trans (mul_le_mul_of_nonneg_left hxz hL0))).1
  have h11 := (abs_le.1 h5).1
  have h12 : ε * ‖x - z‖ ≤ δ / 4 := by
    calc ε * ‖x - z‖ ≤ ε * (δ * (‖ν‖ + 1)) := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = δ / 4 := by linear_combination δ * hεν
  nlinarith

/-! ### Classical fluxes tangent to the boundary -/

-- A smooth function of `ρ`, equal to `0` where `ρ ≥ -1/N` and to `1` where `ρ ≤ -2/N`.
private noncomputable abbrev layer (ρ : E n → ℝ) (N : ℝ) (x : E n) : ℝ :=
  Real.smoothTransition (-(N * ρ x) - 1)

private theorem hasFDerivAt_layer {ρ : E n → ℝ} {N : ℝ} {x : E n} (h : DifferentiableAt ℝ ρ x) :
    HasFDerivAt (layer ρ N)
      (-(N * deriv Real.smoothTransition (-(N * ρ x) - 1)) • fderiv ℝ ρ x) x := by
  have h1 : HasDerivAt Real.smoothTransition _ (-(N * ρ x) - 1) :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt
  refine (h1.comp_hasFDerivAt x ((h.hasFDerivAt.const_mul N).neg.sub_const 1)).congr_fderiv ?_
  ext v
  simp only [smul_apply, neg_apply, smul_eq_mul]
  ring

-- The integral of the gradient of the layer stays bounded as its width shrinks.
private theorem layer_mass {U : Set (E n)} (hU : IsOpen U) {ρ ζ : E n → ℝ} {ν : E n}
    (hρ : ContDiffOn ℝ 1 ρ U) (hν : ∀ x ∈ U, 1 / 2 ≤ fderiv ℝ ρ x ν)
    (hζ : IsTestFunctionOn U ζ) (hζ0 : ∀ x, 0 ≤ ζ x) {N : ℝ} (hN : 0 < N) :
    Integrable (fun x => N * deriv Real.smoothTransition (-(N * ρ x) - 1) * ζ x) ∧
      ∫ x, N * deriv Real.smoothTransition (-(N * ρ x) - 1) * ζ x ≤
        2 * ∫ x, |fderiv ℝ ζ x ν| := by
  have hτd : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff
  have hin : ContDiffOn ℝ 1 (fun x => -(N * ρ x) - 1) U :=
    (contDiffOn_const.mul hρ).neg.sub contDiffOn_const
  have hlayer : ContDiffOn ℝ 1 (layer ρ N) U := hτd.comp_contDiffOn hin
  let Φ : E n → ℝ := fun x => ζ x * layer ρ N x
  have hΦs : tsupport Φ ⊆ tsupport ζ := closure_mono fun x hx h0 => hx (by simp [Φ, h0])
  have hΦ : ContDiff ℝ 1 Φ := contDiff_iff_contDiffAt.2 fun x => by
    by_cases hx : x ∈ tsupport ζ
    · exact (hζ.1.of_le (by simp)).contDiffAt.mul (hlayer.contDiffAt (hU.mem_nhds (hζ.2.2 hx)))
    · refine contDiffAt_const (c := (0 : ℝ)) |>.congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport ζ).isOpen_compl.mem_nhds hx] with y hy
      simp [Φ, image_eq_zero_of_notMem_tsupport hy]
  have hΦc : HasCompactSupport Φ := hζ.2.1.of_isClosed_subset (isClosed_tsupport Φ) hΦs
  have hζd : Continuous fun x => fderiv ℝ ζ x ν :=
    (hζ.1.continuous_fderiv (by simp)).clm_apply continuous_const
  have hζi : Integrable fun x => fderiv ℝ ζ x ν :=
    hζd.integrable_of_hasCompactSupport (hζ.2.1.fderiv_apply (𝕜 := ℝ) ν)
  have hΦi : Integrable fun x => fderiv ℝ Φ x ν :=
    ((hΦ.continuous_fderiv one_ne_zero).clm_apply continuous_const).integrable_of_hasCompactSupport
      (hΦc.fderiv_apply (𝕜 := ℝ) ν)
  have h0 : ∫ x, fderiv ℝ Φ x ν = 0 := by
    simpa using integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
      (f := fun _ : E n => (1 : ℝ)) (g := Φ) (v := ν) (by simp) (by simpa using hΦi)
      (by simpa using hΦ.continuous.integrable_of_hasCompactSupport hΦc) (fun _ _ => by simp)
      (fun x _ => hΦ.differentiable one_ne_zero x)
  have hTi : Integrable fun x => layer ρ N x * fderiv ℝ ζ x ν :=
    integrable_mul_of_tsupport hlayer.continuousOn hζd
      (hζ.2.1.fderiv_apply (𝕜 := ℝ) ν) ((tsupport_fderiv_apply_subset ℝ ν).trans hζ.2.2)
  have hIi : Integrable fun x => N * deriv Real.smoothTransition (-(N * ρ x) - 1) * ζ x :=
    integrable_mul_of_tsupport (continuousOn_const.mul
      ((hτd.continuous_deriv le_rfl).comp_continuousOn hin.continuousOn))
      hζ.1.continuous hζ.2.1 hζ.2.2
  have hle (x : E n) : N * deriv Real.smoothTransition (-(N * ρ x) - 1) * ζ x ≤
      2 * (layer ρ N x * fderiv ℝ ζ x ν - fderiv ℝ Φ x ν) := by
    by_cases hx : x ∈ tsupport ζ
    · have h1 := (hζ.1.differentiable (by simp) x).hasFDerivAt.fun_mul (hasFDerivAt_layer (N := N)
        ((hρ.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds (hζ.2.2 hx))))
      have h2 := mul_nonneg (mul_nonneg (mul_nonneg hN.le
        (Real.smoothTransition.monotone.deriv_nonneg (x := -(N * ρ x) - 1))) (hζ0 x))
        (sub_nonneg.2 (hν x (hζ.2.2 hx)))
      rw [h1.fderiv]
      simp only [add_apply, smul_apply, smul_eq_mul]
      linarith
    · simp [image_eq_zero_of_notMem_tsupport hx, fderiv_of_notMem_tsupport ℝ hx,
        fderiv_of_notMem_tsupport ℝ fun h => hx (hΦs h)]
  refine ⟨hIi, (integral_mono hIi ((hTi.sub hΦi).const_mul 2) hle).trans ?_⟩
  have h3 : ∫ x, 2 * (layer ρ N x * fderiv ℝ ζ x ν - fderiv ℝ Φ x ν) =
      2 * ∫ x, layer ρ N x * fderiv ℝ ζ x ν := by
    rw [integral_const_mul, integral_sub hTi hΦi, h0, sub_zero]
  refine h3.le.trans (mul_le_mul_of_nonneg_left (integral_mono hTi hζi.abs fun x => ?_) zero_le_two)
  refine (le_abs_self _).trans ?_
  rw [abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact mul_le_of_le_one_left (abs_nonneg _) (Real.smoothTransition.le_one _)

-- The normal component of a tangential field is uniformly small near the boundary.
private theorem small_normal {U K : Set (E n)} {ρ : E n → ℝ} {J : E n → E n} (hU : IsOpen U)
    (hK : IsCompact K) (hKU : K ⊆ U) (hJ : ContinuousOn J (closure Ω)) (hρ : ContDiffOn ℝ 1 ρ U)
    (hρΩ : ∀ x ∈ U, x ∈ Ω ↔ ρ x < 0)
    (htan : ∀ q ∈ frontier Ω, q ∈ U → fderiv ℝ ρ q (J q) = 0) (hΩ : IsOpen Ω)
    {η : ℝ} (hη : 0 < η) :
    ∃ m > 0, ∀ x ∈ K, x ∈ Ω → -m < ρ x → |fderiv ℝ ρ x (J x)| ≤ η := by
  have hcont : ContinuousOn (fun x => |fderiv ℝ ρ x (J x)|) (K ∩ closure Ω) :=
    (((hρ.continuousOn_fderiv_of_isOpen hU le_rfl).mono
      (inter_subset_left.trans hKU)).clm_apply (hJ.mono inter_subset_right)).abs
  have hS : IsCompact (K ∩ closure Ω ∩ (fun x => |fderiv ℝ ρ x (J x)|) ⁻¹' Ici η) :=
    (hK.inter_right isClosed_closure).of_isClosed_subset (hcont.preimage_isClosed_of_isClosed
      (hK.inter_right isClosed_closure).isClosed isClosed_Ici) inter_subset_left
  rcases (K ∩ closure Ω ∩ (fun x => |fderiv ℝ ρ x (J x)|) ⁻¹' Ici η).eq_empty_or_nonempty
    with h | h
  · refine ⟨1, one_pos, fun x hxK hxΩ _ => ?_⟩
    by_contra! hx
    exact (h.subset ⟨⟨hxK, subset_closure hxΩ⟩, hx.le⟩ : x ∈ (∅ : Set (E n)))
  · obtain ⟨x₀, hx₀, hmax⟩ := hS.exists_isMaxOn h
      ((hρ.continuousOn).mono ((inter_subset_left.trans inter_subset_left).trans hKU))
    have hneg : ρ x₀ < 0 := by
      refine (hρΩ x₀ (hKU hx₀.1.1)).1 ?_
      by_contra hn
      have h1 := htan x₀ ⟨hx₀.1.2, by rwa [hΩ.interior_eq]⟩ (hKU hx₀.1.1)
      have h2 : η ≤ |fderiv ℝ ρ x₀ (J x₀)| := hx₀.2
      rw [h1, abs_zero] at h2
      linarith
    refine ⟨-ρ x₀, neg_pos.2 hneg, fun x hxK hxΩ hx => ?_⟩
    by_contra! hx'
    have := hmax (show x ∈ _ from ⟨⟨hxK, subset_closure hxΩ⟩, hx'.le⟩)
    simp only [mem_ofPred_eq] at this
    linarith

-- The flux is almost orthogonal to `∇χ` weighted by a layer.
private theorem layer_pairing_le (hΩ : IsOpen Ω) {ρ χ ζ : E n → ℝ} {J : E n → E n} {C η m N : ℝ}
    {U : Set (E n)} (hJd : DifferentiableOn ℝ J Ω)
    (hdiv : ∀ x ∈ Ω, ∑ i, fderiv ℝ J x (EuclideanSpace.single i 1) i = 0)
    (hU : IsOpen U) (hρ : ContDiffOn ℝ 1 ρ U) (hρΩ : ∀ x ∈ U, x ∈ Ω ↔ ρ x < 0)
    (hχ : IsTestFunctionOn U χ) (hC : ∀ x, ‖χ x‖ ≤ C) (hζ0 : ∀ x, 0 ≤ ζ x)
    (hζ1 : ∀ x ∈ tsupport χ, ζ x = 1) (hη : 0 ≤ η)
    (hm : ∀ x ∈ tsupport χ, x ∈ Ω → -m < ρ x → |fderiv ℝ ρ x (J x)| ≤ η)
    (hN : 0 < N) (hNm : 2 < N * m)
    (hmass : Integrable fun x => N * deriv Real.smoothTransition (-(N * ρ x) - 1) * ζ x)
    (hint : IntegrableOn (fun x => layer ρ N x * ⟪J x, gradient χ x⟫) Ω) :
    ‖∫ x in Ω, layer ρ N x * ⟪J x, gradient χ x⟫‖ ≤
      C * η * ∫ x, N * deriv Real.smoothTransition (-(N * ρ x) - 1) * ζ x := by
  have hKU := hχ.2.2
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  let g : E n → ℝ := fun x => layer ρ N x * χ x
  let K : Set (E n) := tsupport χ ∩ ρ ⁻¹' Iic (-(1 / N))
  have hK : IsCompact K := hχ.2.1.isCompact.of_isClosed_subset
    ((hρ.continuousOn.mono hKU).preimage_isClosed_of_isClosed (isClosed_tsupport χ) isClosed_Iic)
    inter_subset_left
  have hKΩ : K ⊆ Ω := fun x hx => (hρΩ x (hKU hx.1)).2
    (lt_of_le_of_lt (show ρ x ≤ -(1 / N) from hx.2) (by simp [hN]))
  have hgs : tsupport g ⊆ K := by
    refine closure_minimal (fun x hx => ⟨subset_tsupport χ fun h => hx (by simp [g, h]), ?_⟩)
      hK.isClosed
    by_contra h
    have h1 : N * -(1 / N) < N * ρ x := mul_lt_mul_of_pos_left (not_le.1 h) hN
    have h2 : N * -(1 / N) = -1 := by field_simp
    have h3 : layer ρ N x = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    exact hx (by simp [g, h3])
  have hg0 (x : E n) (hx : x ∉ K) : fderiv ℝ g x = 0 :=
    fderiv_of_notMem_tsupport ℝ fun h => hx (hgs h)
  let D : E n → E n →L[ℝ] ℝ := fun x =>
    -(N * deriv Real.smoothTransition (-(N * ρ x) - 1)) • fderiv ℝ ρ x
  have hgd (x : E n) : HasFDerivAt g (layer ρ N x • fderiv ℝ χ x + χ x • D x) x := by
    by_cases hxχ : x ∈ tsupport χ
    · exact (hasFDerivAt_layer ((hρ.differentiableOn one_ne_zero).differentiableAt
        (hU.mem_nhds (hKU hxχ)))).fun_mul (hχ.1.differentiable (by simp) x).hasFDerivAt
    · have h1 : HasFDerivAt g 0 x := HasFDerivAt.of_notMem_tsupport ℝ fun h => hxχ (hgs h).1
      simpa [image_eq_zero_of_notMem_tsupport hxχ, fderiv_of_notMem_tsupport ℝ hxχ] using h1
  have hinner (x : E n) : ⟪J x, gradient g x⟫ = layer ρ N x * ⟪J x, gradient χ x⟫ -
      χ x * (N * deriv Real.smoothTransition (-(N * ρ x) - 1) * fderiv ℝ ρ x (J x)) := by
    rw [inner_gradient, (hgd x).fderiv, inner_gradient]
    simp only [D, add_apply, smul_apply, smul_eq_mul]
    ring
  -- the test function has bounded gradient, so it is admissible
  have hDc : ContinuousOn D (tsupport χ) :=
    (continuousOn_const.mul (((Real.smoothTransition.contDiff (n := 1)).continuous_deriv
      le_rfl).comp_continuousOn ((continuousOn_const.mul (hρ.continuousOn.mono hKU)).neg.sub
        continuousOn_const))).neg.smul ((hρ.continuousOn_fderiv_of_isOpen hU le_rfl).mono hKU)
  obtain ⟨CD, hCD⟩ := hK.exists_bound_of_continuousOn (f := fderiv ℝ g) (by
    refine ContinuousOn.congr (f := fun x => layer ρ N x • fderiv ℝ χ x + χ x • D x) ?_
      fun x _ => (hgd x).fderiv
    exact ((Real.smoothTransition.continuous.comp_continuousOn ((continuousOn_const.mul
      (hρ.continuousOn.mono hKU)).neg.sub continuousOn_const)).smul
        (hχ.1.continuous_fderiv (by simp)).continuousOn |>.add
          (hχ.1.continuous.continuousOn.smul hDc)).mono inter_subset_left)
  obtain ⟨hi, h0⟩ := integral_inner_gradient_eq_zero (C := |CD|) hΩ hJd hdiv
    (fun x _ => (hgd x).differentiableAt.differentiableWithinAt)
    (hK.of_isClosed_subset (isClosed_tsupport g) hgs) (hgs.trans hKΩ) fun x _ => by
      rw [norm_gradient]
      by_cases hx : x ∈ K
      · exact (hCD x hx).trans (le_abs_self _)
      · simp [hg0 x hx]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω) fun x hx => by
    simp [gradient, hg0 x fun h => hx (hKΩ h)]] at h0
  have hEq : ∫ x in Ω, layer ρ N x * ⟪J x, gradient χ x⟫ = ∫ x in Ω, χ x *
      (N * deriv Real.smoothTransition (-(N * ρ x) - 1) * fderiv ℝ ρ x (J x)) := by
    rw [← sub_zero (∫ x in Ω, layer ρ N x * _), ← h0, ← integral_sub hint hi.integrableOn]
    exact integral_congr_ae (.of_forall fun x => by simp only [hinner x]; ring)
  have hτ0 (x : E n) : 0 ≤ N * deriv Real.smoothTransition (-(N * ρ x) - 1) :=
    mul_nonneg hN.le Real.smoothTransition.monotone.deriv_nonneg
  rw [hEq]
  refine (norm_integral_le_of_norm_le ((hmass.const_mul (C * η)).integrableOn (s := Ω))
    ((ae_restrict_iff' hΩ.measurableSet).2 (.of_forall fun x hx => ?_))).trans ?_
  · by_cases hxχ : x ∈ tsupport χ
    · rw [hζ1 x hxχ, mul_one, norm_mul, norm_mul, Real.norm_of_nonneg (hτ0 x)]
      have h1 : N * deriv Real.smoothTransition (-(N * ρ x) - 1) * ‖fderiv ℝ ρ x (J x)‖ ≤
          η * (N * deriv Real.smoothTransition (-(N * ρ x) - 1)) := by
        by_cases h2 : -m < ρ x
        · rw [mul_comm η]
          exact mul_le_mul_of_nonneg_left (hm x hxχ hx h2) (hτ0 x)
        · have h3 : deriv Real.smoothTransition (-(N * ρ x) - 1) = 0 := by
            have h4 : 1 < -(N * ρ x) - 1 := by nlinarith [not_lt.1 h2]
            have h5 : Real.smoothTransition =ᶠ[𝓝 (-(N * ρ x) - 1)] fun _ => 1 := by
              filter_upwards [lt_mem_nhds h4] with s hs using
                Real.smoothTransition.one_of_one_le hs.le
            rw [h5.deriv_eq, deriv_const]
          simp [h3]
      rw [mul_assoc C]
      exact mul_le_mul (hC x) h1 (mul_nonneg (hτ0 x) (norm_nonneg _)) hC0
    · rw [image_eq_zero_of_notMem_tsupport hxχ]
      simpa using mul_nonneg (mul_nonneg hC0 hη) (mul_nonneg (hτ0 x) (hζ0 x))
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (setIntegral_le_integral hmass
      (.of_forall fun x => mul_nonneg (hτ0 x) (hζ0 x))) (mul_nonneg hC0 hη)

-- Near the boundary, a divergence-free flux tangent to the boundary is orthogonal to gradients.
private theorem integral_inner_gradient_eq_zero_of_boundary (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) {ρ χ : E n → ℝ} {J : E n → E n} {U : Set (E n)} {ν : E n}
    (hJ : ContinuousOn J (closure Ω)) (hJd : DifferentiableOn ℝ J Ω)
    (hdiv : ∀ x ∈ Ω, ∑ i, fderiv ℝ J x (EuclideanSpace.single i 1) i = 0)
    (hU : IsOpen U) (hρ : ContDiffOn ℝ 1 ρ U) (hρΩ : ∀ x ∈ U, x ∈ Ω ↔ ρ x < 0)
    (hν : ∀ x ∈ U, 1 / 2 ≤ fderiv ℝ ρ x ν)
    (htan : ∀ q ∈ frontier Ω, q ∈ U → fderiv ℝ ρ q (J q) = 0) (hχ : IsTestFunctionOn U χ) :
    ∫ x in Ω, ⟪J x, gradient χ x⟫ = 0 := by
  obtain ⟨φ, hφ0, hφs, hφ1⟩ := testFunction_partitionOfUnity (ι := Unit) (K := tsupport χ)
    hχ.2.1 (U := fun _ => ⟨U, hU⟩) fun x hx => mem_iUnion.2 ⟨(), hχ.2.2 hx⟩
  let ζ : E n → ℝ := ⇑(φ ())
  have hζ : IsTestFunctionOn U ζ := ⟨(φ ()).contDiff, (φ ()).hasCompactSupport, hφs ()⟩
  have hζ1 : ∀ x ∈ tsupport χ, ζ x = 1 := fun x hx => by simpa using hφ1 x hx
  have hχ' := continuous_gradient (hχ.1.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞))
  obtain ⟨C, hC⟩ := hχ.1.continuous.bounded_above_of_compact_support hχ.2.1
  set f : E n → ℝ := fun x => ⟪J x, gradient χ x⟫ with hf
  have hf0 (x : E n) (hx : x ∉ U) : f x = 0 := by
    simp [hf, gradient, fderiv_of_notMem_tsupport ℝ fun h => hx (hχ.2.2 h)]
  have hfi : IntegrableOn f Ω :=
    ((ContinuousOn.inner (𝕜 := ℝ) hJ hχ'.continuousOn).integrableOn_compact
      hb.isCompact_closure).mono_set subset_closure
  have hFm (N : ℝ) : AEStronglyMeasurable (fun x => layer ρ N x * f x) (volume.restrict Ω) := by
    have h1 : AEStronglyMeasurable (U.indicator (layer ρ N)) (volume.restrict Ω) :=
      ((aestronglyMeasurable_indicator_iff hU.measurableSet).2
        ((Real.smoothTransition.continuous.comp_continuousOn ((continuousOn_const.mul
          hρ.continuousOn).neg.sub continuousOn_const)).aestronglyMeasurable
            hU.measurableSet)).restrict
    refine (h1.mul hfi.aestronglyMeasurable).congr (.of_forall fun x => ?_)
    by_cases hx : x ∈ U
    · simp [indicator_of_mem hx]
    · simp [hf0 x hx]
  have hFb (N : ℝ) (x : E n) : ‖layer ρ N x * f x‖ ≤ ‖f x‖ := by
    rw [norm_mul, Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)
  have hlim : Tendsto (fun N : ℕ => ∫ x in Ω, layer ρ N x * f x) atTop (𝓝 (∫ x in Ω, f x)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖f x‖) (fun N => hFm N) hfi.norm
      (fun N => .of_forall (hFb N)) ?_
    filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hx
    by_cases hxU : x ∈ U
    · have hneg := (hρΩ x hxU).1 hx
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (2 / -ρ x)]
        with N hN
      have h1 : 2 ≤ N * -ρ x := (div_le_iff₀ (neg_pos.2 hneg)).1 hN
      rw [show layer ρ N x = 1 from Real.smoothTransition.one_of_one_le (by linarith), one_mul]
    · simp [hf0 x hxU]
  set B := C * (2 * ∫ x, |fderiv ℝ ζ x ν|) with hB
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hB0 : 0 ≤ B :=
    mul_nonneg hC0 (mul_nonneg zero_le_two (integral_nonneg fun x => abs_nonneg _))
  have key (η : ℝ) (hη : 0 < η) : ‖∫ x in Ω, f x‖ ≤ B * η := by
    obtain ⟨m, hm, hmη⟩ := small_normal hU hχ.2.1.isCompact hχ.2.2 hJ hρ hρΩ htan hΩ hη
    refine le_of_tendsto hlim.norm ?_
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop (2 / m)] with N hN
    have hN0 : (0 : ℝ) < N := (by positivity : 0 < 2 / m).trans hN
    obtain ⟨hmi, hmass⟩ := layer_mass hU hρ hν hζ (hφ0 ()) hN0
    refine (layer_pairing_le hΩ hJd hdiv hU hρ hρΩ hχ hC (hφ0 ()) hζ1 hη.le hmη hN0
      ((div_lt_iff₀ hm).1 hN) hmi (hfi.norm.mono' (hFm N) (.of_forall (hFb N)))).trans ?_
    calc _ ≤ C * η * (2 * ∫ x, |fderiv ℝ ζ x ν|) :=
          mul_le_mul_of_nonneg_left hmass (mul_nonneg hC0 hη.le)
      _ = B * η := by rw [hB]; ring
  refine norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_)
  rw [zero_add]
  refine (key (ε / (B + 1)) (by positivity)).trans ?_
  rw [mul_div_assoc', div_le_iff₀ (by positivity)]
  nlinarith

/-! ### Weak fluxes and mollification up to the boundary -/

-- The `L²` pairing of a field with the translates of another field is continuous.
private theorem continuous_pairing_translate {F H : E n → E n} (hF : MemLp F 2) (hH : MemLp H 2) :
    Continuous fun y => ∫ x, ⟪F x, H (x - y)⟫ := by
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  have hcont : Continuous fun y : E n =>
      ⟪hF.toLp F, DomAddAct.mk (-y) +ᵥ hH.toLp H⟫ :=
    continuous_const.inner ((DomAddAct.continuous_mk.comp continuous_neg).vadd continuous_const)
  refine hcont.congr fun y => ?_
  rw [DomAddAct.mk_vadd_toLp, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hF.coeFn_toLp, (hH.comp_measurePreserving
    (measurePreserving_vadd (-y) volume)).coeFn_toLp] with x h1 h2
  rw [h1]
  refine congrArg _ (h2.trans ?_)
  simp [sub_eq_neg_add]

-- The gradient of the mollified zero extension of `χ u` is the mollified zero extension of the weak
-- gradient of `χ u`, at points of `Ω` where the kernel does not reach the boundary.
private theorem gradient_mollify (hΩ : IsOpen Ω) {u χ k : E n → ℝ} {G : E n → E n}
    (hu : MemLp u 2 (volume.restrict Ω)) (hG : MemLp G 2 (volume.restrict Ω))
    (hw : ∀ i, IsWeakPartialDerivOn Ω i u fun x => G x i) (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) (hk : ContDiff ℝ ∞ k) (hkc : HasCompactSupport k) {x : E n}
    (hx : ∀ z ∈ tsupport χ, x - z ∈ tsupport k → z ∈ Ω) :
    gradient (Ω.indicator (fun z => χ z * u z) ⋆[ContinuousLinearMap.mul ℝ ℝ] k) x =
      (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ]
        Ω.indicator fun z => χ z • G z + u z • gradient χ z) x := by
  set W : E n → ℝ := Ω.indicator fun z => χ z * u z with hW
  set H : E n → E n := Ω.indicator fun z => χ z • G z + u z • gradient χ z with hH
  have huc : ∀ {f : E n → ℝ}, Continuous f → HasCompactSupport f →
      Integrable (fun z => u z * f z) (volume.restrict Ω) := fun hf hfc =>
    hu.integrable_mul (hf.memLp_of_hasCompactSupport (p := 2) hfc)
  have hGc : ∀ {f : E n → ℝ} (i : Fin n), Continuous f → HasCompactSupport f →
      Integrable (fun z => G z i * f z) (volume.restrict Ω) := fun i hf hfc =>
    ((EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' hG).integrable_mul
      (hf.memLp_of_hasCompactSupport (p := 2) hfc)
  have hWi : LocallyIntegrable W := by
    refine ((integrable_indicator_iff hΩ.measurableSet).2 ?_).locallyIntegrable
    simpa only [IntegrableOn, mul_comm] using huc hχ.continuous hχc
  have hHi : LocallyIntegrable H :=
    ((memLp_indicator_iff_restrict hΩ.measurableSet.nullMeasurableSet).2
      (memLp_cutoff hu hG hχ hχc)).locallyIntegrable (by norm_num)
  have hd := hkc.hasFDerivAt_convolution_right (ContinuousLinearMap.mul ℝ ℝ) hWi
    (hk.of_le (by simp)) x
  ext i
  have hint : Integrable fun z => k (x - z) • H z :=
    (hkc.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ) hk.continuous hHi x).integrable_swap
  rw [gradient_apply, partialDeriv, hd.fderiv, convolution_precompR_apply _ hWi
    (hkc.fderiv ℝ) (hk.continuous_fderiv (by simp)), convolution_mul, convolution_lsmul_swap]
  have hproj := (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hint
  simp only [EuclideanSpace.coe_proj, PiLp.smul_apply, smul_eq_mul] at hproj
  rw [← hproj]
  -- the admissible test function
  let ψ : E n → ℝ := fun z => χ z * k (x - z)
  have hkx : ContDiff ℝ ∞ fun z => k (x - z) := hk.comp (contDiff_const.sub contDiff_id)
  have hψ : IsTestFunctionOn Ω ψ := by
    refine ⟨hχ.mul hkx, hχc.mul_right, fun z hz => hx z (tsupport_mul_subset_left hz) ?_⟩
    have h1 : z ∈ tsupport (k ∘ Homeomorph.subLeft x) := tsupport_mul_subset_right hz
    rwa [tsupport_comp_eq_preimage] at h1
  let e : E n := EuclideanSpace.single i 1
  have hdk : Continuous fun z => fderiv ℝ k (x - z) e :=
    ((hk.continuous_fderiv (by simp)).comp (continuous_const.sub continuous_id)).clm_apply
      continuous_const
  have hdχ : Continuous fun z => fderiv ℝ χ z e :=
    (hχ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hD (z : E n) : partialDeriv i ψ z =
      fderiv ℝ χ z e * k (x - z) - χ z * fderiv ℝ k (x - z) e := by
    have h1 : HasFDerivAt (fun z => k (x - z))
        ((fderiv ℝ k (x - z)).comp (-ContinuousLinearMap.id ℝ (E n))) z :=
      (hk.differentiable (by simp) (x - z)).hasFDerivAt.comp z ((hasFDerivAt_id z).const_sub x)
    have h2 := (hχ.differentiable (by simp) z).hasFDerivAt.fun_mul h1
    rw [partialDeriv, h2.fderiv]
    simp [e]; ring
  have hA := huc (f := fun z => χ z * fderiv ℝ k (x - z) e) (hχ.continuous.mul hdk) hχc.mul_right
  have hB := huc (f := fun z => fderiv ℝ χ z e * k (x - z)) (hdχ.mul hkx.continuous)
    (hχc.fderiv_apply (𝕜 := ℝ) e).mul_right
  have hC := hGc (f := ψ) i hψ.1.continuous hψ.2.1
  have key := hw i ψ hψ
  rw [setIntegral_congr_fun hΩ.measurableSet (g := fun z => u z * (fderiv ℝ χ z e * k (x - z)) -
    u z * (χ z * fderiv ℝ k (x - z) e)) fun z _ => by simp only [hD]; ring,
    integral_sub hB hA] at key
  have h1 : ∫ z, W z * fderiv ℝ k (x - z) e = ∫ z in Ω, u z * (χ z * fderiv ℝ k (x - z) e) := by
    rw [← integral_indicator hΩ.measurableSet]
    refine integral_congr_ae (.of_forall fun z => ?_)
    by_cases hz : z ∈ Ω
    · simp only [hW, indicator_of_mem hz]; ring
    · simp [hW, indicator_of_notMem hz]
  have h2 : ∫ z, k (x - z) * H z i =
      ∫ z in Ω, (u z * (fderiv ℝ χ z e * k (x - z)) + G z i * ψ z) := by
    rw [← integral_indicator hΩ.measurableSet]
    refine integral_congr_ae (.of_forall fun z => ?_)
    by_cases hz : z ∈ Ω
    · simp only [hH, indicator_of_mem hz, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        gradient_apply, partialDeriv, ψ, e]
      ring
    · simp [hH, indicator_of_notMem hz]
  rw [h1, h2, integral_add hB hC]
  linarith

-- A field orthogonal to the gradients of all test functions on `ℝⁿ` is orthogonal to the weak
-- gradient of `χ u`, if small shifts by `-δ ν` that reach the support of `χ` from `Ω` stay in `Ω`.
private theorem integral_inner_cutoff_eq_zero (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {u χ : E n → ℝ} {F G : E n → E n} (hu : MemLp u 2 (volume.restrict Ω))
    (hF : MemLp F 2 (volume.restrict Ω)) (hG : MemLp G 2 (volume.restrict Ω))
    (hw : ∀ i, IsWeakPartialDerivOn Ω i u fun x => G x i)
    (hF0 : ∀ φ, IsTestFunctionOn univ φ → ∫ x in Ω, ⟪F x, gradient φ x⟫ = 0)
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) {ν : E n} {κ δ₀ : ℝ} (hκ : 0 < κ)
    (hδ₀ : 0 < δ₀) (hshift : ∀ δ ∈ Ioo 0 δ₀, ∀ x ∈ Ω, ∀ z ∈ tsupport χ,
      ‖x - z - δ • ν‖ ≤ κ * δ → z ∈ Ω) :
    ∫ x in Ω, ⟪F x, χ x • G x + u x • gradient χ x⟫ = 0 := by
  set W : E n → ℝ := Ω.indicator fun z => χ z * u z with hW
  set H : E n → E n := Ω.indicator fun z => χ z • G z + u z • gradient χ z with hH
  set F' : E n → E n := Ω.indicator F with hF'
  have hΩm := hΩ.measurableSet
  have hF2 : MemLp F' 2 := (memLp_indicator_iff_restrict hΩm.nullMeasurableSet).2 hF
  have hH2 : MemLp H 2 := (memLp_indicator_iff_restrict hΩm.nullMeasurableSet).2
    (memLp_cutoff hu hG hχ hχc)
  have hfin : IsFiniteMeasure (volume.restrict Ω) := ⟨by
    rw [Measure.restrict_apply_univ]; exact hb.measure_lt_top⟩
  have hF1 : Integrable F' := (integrable_indicator_iff hΩm).2 (hF.integrable (by norm_num))
  have hH1 : Integrable H := (integrable_indicator_iff hΩm).2
    ((memLp_cutoff hu hG hχ hχc).integrable (by norm_num))
  let c : E n → ℝ := fun y => ∫ x, ⟪F' x, H (x - y)⟫
  have hc : Continuous c := continuous_pairing_translate hF2 hH2
  -- kernels supported in the admissible cone annihilate `c`
  have key (k : E n → ℝ) (hk : ContDiff ℝ ∞ k) (hkc : HasCompactSupport k)
      (hks : ∀ x ∈ Ω, ∀ z ∈ tsupport χ, x - z ∈ tsupport k → z ∈ Ω) : ∫ y, k y * c y = 0 := by
    have hWi : LocallyIntegrable W := by
      refine ((integrable_indicator_iff hΩm).2 ?_).locallyIntegrable
      exact (hu.integrable_mul (hχ.continuous.memLp_of_hasCompactSupport (p := 2) hχc)).congr
        (.of_forall fun z => mul_comm _ _)
    have hWc : HasCompactSupport W := hχc.mono fun x hx h => hx (by simp [hW, indicator, h])
    have hφ : IsTestFunctionOn univ (W ⋆[ContinuousLinearMap.mul ℝ ℝ] k) :=
      ⟨hkc.contDiff_convolution_right _ hWi hk, hWc.convolution _ hkc, subset_univ _⟩
    have h0 : ∫ x in Ω, ⟪F x, (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ] H) x⟫ = 0 := by
      rw [← hF0 _ hφ]
      exact setIntegral_congr_fun hΩm fun x hx => congrArg (inner ℝ (F x))
        (gradient_mollify hΩ hu hG hw hχ hχc hk hkc (hks x hx)).symm
    have hI : Integrable (Function.uncurry fun y x => k y * ⟪F' x, H (x - y)⟫)
        (volume.prod volume) := by
      have h1 := Integrable.convolution_integrand
        (isBoundedBilinearMap_inner (𝕜 := ℝ) (E := E n)).toContinuousLinearMap hF1 hH1.comp_neg
      obtain ⟨C, hC⟩ := hk.continuous.bounded_above_of_compact_support hkc
      refine (h1.bdd_mul (c := C) (f := fun p : E n × E n => k p.1)
        (hk.continuous.comp continuous_fst).aestronglyMeasurable
        (.of_forall fun p => hC p.1)).congr (.of_forall fun p => ?_)
      simp [Function.uncurry]
    have h1 := integral_integral_swap hI
    calc ∫ y, k y * c y = ∫ y, ∫ x, k y * ⟪F' x, H (x - y)⟫ := by
          simp only [c, integral_const_mul]
      _ = ∫ x, ∫ y, k y * ⟪F' x, H (x - y)⟫ := h1
      _ = ∫ x, ⟪F' x, (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ] H) x⟫ := by
          refine integral_congr_ae (.of_forall fun x => ?_)
          have hint : Integrable fun y => k y • H (x - y) :=
            hkc.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ) hk.continuous
              hH1.locallyIntegrable x
          simp only [convolution_lsmul]
          rw [← integral_inner hint]
          simp only [inner_smul_right]
      _ = ∫ x in Ω, ⟪F x, (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ] H) x⟫ := by
          rw [← integral_indicator hΩm]
          refine integral_congr_ae (.of_forall fun x => ?_)
          by_cases hx : x ∈ Ω <;> simp [hF', hx]
      _ = 0 := h0
  have hc0 : c 0 = ∫ x in Ω, ⟪F x, χ x • G x + u x • gradient χ x⟫ := by
    rw [← integral_indicator hΩm]
    refine integral_congr_ae (.of_forall fun x => ?_)
    by_cases hx : x ∈ Ω <;> simp [hF', hH, hx]
  rw [← hc0]
  by_contra hne
  have hpos : ∀ᶠ y in 𝓝 0, 0 < c y * c 0 :=
    (hc.mul continuous_const).continuousAt.eventually_const_lt (mul_self_pos.2 hne)
  obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff_ball.1 hpos
  set δ := min (δ₀ / 2) (r / (2 * (‖ν‖ + κ))) with hδ
  have hν0 := norm_nonneg ν
  have hδ0 : 0 < δ := lt_min (by positivity) (by positivity)
  let B : ContDiffBump (δ • ν) := ⟨κ * δ / 2, κ * δ, by positivity, half_lt_self (by positivity)⟩
  have hBr (y : E n) (hy : y ∈ tsupport B) : ‖y - δ • ν‖ ≤ κ * δ := by
    rw [B.tsupport_eq, mem_closedBall_iff_norm] at hy
    exact hy
  have hB0 := key B B.contDiff B.hasCompactSupport fun x hx z hz hxz =>
    hshift δ ⟨hδ0, (min_le_left _ _).trans_lt (by linarith)⟩ x hx z hz (hBr _ hxz)
  have hsmall (y : E n) (hy : y ∈ tsupport B) : 0 < c y * c 0 := by
    refine hr' y (mem_ball_zero_iff.2 ?_)
    have h1 : δ * (2 * (‖ν‖ + κ)) ≤ r :=
      (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    calc ‖y‖ = ‖(y - δ • ν) + δ • ν‖ := by rw [sub_add_cancel]
      _ ≤ κ * δ + δ * ‖ν‖ := (norm_add_le _ _).trans (add_le_add (hBr y hy)
          (by rw [norm_smul, Real.norm_of_nonneg hδ0.le]))
      _ < r := by nlinarith
  have hcenter : δ • ν ∈ tsupport B := by
    rw [B.tsupport_eq]; exact Metric.mem_closedBall_self (by positivity)
  have hgt : 0 < ∫ y, B y * (c y * c 0) := by
    have hcont : Continuous fun y => B y * (c y * c 0) :=
      B.continuous.mul (hc.mul continuous_const)
    refine hcont.integral_pos_of_hasCompactSupport_nonneg_ne_zero
      B.hasCompactSupport.mul_right (fun y => ?_) (x := δ • ν) ?_
    · by_cases hy : y ∈ tsupport B
      · exact mul_nonneg B.nonneg (hsmall y hy).le
      · simp [image_eq_zero_of_notMem_tsupport hy]
    · rw [B.one_of_mem_closedBall (Metric.mem_closedBall_self B.rIn_pos.le), one_mul]
      exact (hsmall _ hcenter).ne'
  have hzero : ∫ y, B y * (c y * c 0) = 0 := by
    simp only [← mul_assoc]
    rw [integral_mul_const, hB0, zero_mul]
  exact hgt.ne' hzero

private theorem tendsto_integral_mul {μ : Measure (E n)} {f g : E n → ℝ} {w : ℕ → E n → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (hw : ∀ k, MemLp (w k) 2 μ)
    (h : Tendsto (fun k => eLpNorm (w k - g) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun k => ∫ x, f x * w k x ∂μ) atTop (𝓝 (∫ x, f x * g x ∂μ)) := by
  have hpair {v : E n → ℝ} (hv : MemLp v 2 μ) : ⟪hf.toLp f, hv.toLp v⟫ = ∫ x, f x * v x ∂μ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp, hv.coeFn_toLp] with x h1 h2
    simp [h1, h2, mul_comm]
  simpa only [hpair, hpair (hw _)] using Filter.Tendsto.inner (𝕜 := ℝ)
    (tendsto_const_nhds (x := hf.toLp f)) ((Lp.tendsto_Lp_iff_tendsto_eLpNorm'' w hw g hg).2 h)

-- Square integrable weak gradients are unique.
private theorem weakGradient_unique (hΩ : IsOpen Ω) {u : E n → ℝ} {G G' : E n → E n}
    (hG : MemLp G 2 (volume.restrict Ω)) (hG' : MemLp G' 2 (volume.restrict Ω))
    (hw : ∀ i, IsWeakPartialDerivOn Ω i u fun x => G x i)
    (hw' : ∀ i, IsWeakPartialDerivOn Ω i u fun x => G' x i) : G =ᵐ[volume.restrict Ω] G' := by
  have hD := hG.sub hG'
  have h := hΩ.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (locallyIntegrableOn_of_locallyIntegrable_restrict (hD.locallyIntegrable (by norm_num)))
    fun φ h1 h2 h3 => ?_
  · filter_upwards [(ae_restrict_iff' hΩ.measurableSet).2 h] with x hx using sub_eq_zero.1 hx
  have hφ : MemLp φ 2 (volume.restrict Ω) := h1.continuous.memLp_of_hasCompactSupport h2
  have hint {K : E n → E n} (hK : MemLp K 2 (volume.restrict Ω)) (i : Fin n) :
      Integrable (fun x => K x i * φ x) (volume.restrict Ω) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' hK).integrable_mul hφ
  have hI : IntegrableOn (fun x => φ x • (G - G') x) Ω :=
    (hφ.norm.integrable_mul hD.norm).mono'
      (hφ.aestronglyMeasurable.smul hD.aestronglyMeasurable)
      (.of_forall fun x => (norm_smul _ _).le)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω) fun x hx => by
    rw [image_eq_zero_of_notMem_tsupport fun h => hx (h3 h), zero_smul]]
  ext i
  have h4 := (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hI
  simp only [EuclideanSpace.coe_proj] at h4
  rw [← h4]
  have h5 := (hw i φ ⟨h1, h2, h3⟩).symm.trans (hw' i φ ⟨h1, h2, h3⟩)
  calc ∫ x in Ω, (φ x • (G - G') x) i = ∫ x in Ω, (G x i * φ x - G' x i * φ x) := by
        refine integral_congr_ae (.of_forall fun x => ?_)
        simp only [PiLp.smul_apply, Pi.sub_apply, PiLp.sub_apply, smul_eq_mul]; ring
    _ = 0 := by rw [integral_sub (hint hG i) (hint hG' i)]; linarith
    _ = _ := by simp

-- Zero energy and coercivity force the gradient to vanish.
private theorem ae_eq_zero_of_energy {μ : Measure (E n)} {F G : E n → E n} {c : ℝ} (hc : 0 < c)
    (hF : MemLp F 2 μ) (hG : MemLp G 2 μ) (hcoer : ∀ᵐ x ∂μ, c * ‖G x‖ ^ 2 ≤ ⟪F x, G x⟫)
    (h0 : ∫ x, ⟪F x, G x⟫ ∂μ = 0) : G =ᵐ[μ] 0 := by
  have hnn : 0 ≤ᵐ[μ] fun x => ⟪F x, G x⟫ := hcoer.mono fun x hx =>
    (mul_nonneg hc.le (sq_nonneg _)).trans hx
  filter_upwards [hcoer, (integral_eq_zero_iff_of_nonneg_ae hnn (integrable_inner hF hG)).1 h0]
    with x h1 h2
  rw [show ⟪F x, G x⟫ = 0 from h2] at h1
  have h3 : ‖G x‖ ^ 2 ≤ 0 := by nlinarith
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h3 (sq_nonneg _)))

/-! ### Uniqueness -/

-- **Weak Neumann problem.** Let `Ω ⊆ ℝⁿ` be bounded, open and connected with `C¹` boundary, let
-- `u ∈ L²(Ω)` have the weak gradient `G ∈ L²(Ω)`, and let the flux `J ∈ L²(Ω)` satisfy
-- `∫_Ω J · ∇φ = 0` for every `φ ∈ C_c^∞(ℝⁿ)` and `c |G|² ≤ J · G` almost everywhere, `c > 0`.
-- Then `G = 0`, and `u` is constant, almost everywhere on `Ω`.
theorem ae_const_of_weak_neumann (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hc : IsPreconnected Ω)
    (hbd : ∀ p ∈ frontier Ω, ∃ ρ : E n → ℝ, ContDiffAt ℝ 1 ρ p ∧ fderiv ℝ ρ p ≠ 0 ∧
      ∀ᶠ x in 𝓝 p, x ∈ Ω ↔ ρ x < 0)
    {u : E n → ℝ} {J G : E n → E n} {c : ℝ} (hc0 : 0 < c)
    (hu : MemLp u 2 (volume.restrict Ω)) (hJ : MemLp J 2 (volume.restrict Ω))
    (hG : MemLp G 2 (volume.restrict Ω)) (hw : ∀ i, IsWeakPartialDerivOn Ω i u fun x => G x i)
    (hJ0 : ∀ φ, IsTestFunctionOn univ φ → ∫ x in Ω, ⟪J x, gradient φ x⟫ = 0)
    (hcoer : ∀ᵐ x ∂volume.restrict Ω, c * ‖G x‖ ^ 2 ≤ ⟪J x, G x⟫) :
    G =ᵐ[volume.restrict Ω] 0 ∧ ∃ k : ℝ, ∀ᵐ x ∂volume.restrict Ω, u x = k := by
  have h0 : ∫ x in Ω, ⟪J x, G x⟫ = 0 := by
    refine integral_inner_eq_zero_of_local hΩ hb hu hJ hG fun p hp => ?_
    by_cases hpΩ : p ∈ Ω
    · exact ⟨Ω, hΩ, hpΩ, fun χ hχ => integral_inner_cutoff_eq_zero hΩ hb hu hJ hG hw hJ0 hχ.1
        hχ.2.1 (ν := 0) one_pos one_pos fun _ _ _ _ z hz _ => hχ.2.2 hz⟩
    · obtain ⟨ρ, h1, h2, h3⟩ := hbd p ⟨hp, by rwa [hΩ.interior_eq]⟩
      obtain ⟨r, hr, ν, κ, hκ, δ₀, hδ₀, hs⟩ := exists_shift h1 h2 h3
      exact ⟨Metric.ball p r, Metric.isOpen_ball, Metric.mem_ball_self hr, fun χ hχ =>
        integral_inner_cutoff_eq_zero hΩ hb hu hJ hG hw hJ0 hχ.1 hχ.2.1 hκ hδ₀
          fun δ hδ x hx z hz => hs δ hδ x hx z (hχ.2.2 hz)⟩
  have hG0 := ae_eq_zero_of_energy hc0 hJ hG hcoer h0
  refine ⟨hG0, ae_const_of_weakGradient_zero hΩ hc
    (locallyIntegrableOn_of_locallyIntegrable_restrict (hu.locallyIntegrable (by norm_num)))
    fun i φ hφ => ?_⟩
  rw [hw i φ hφ]
  refine congrArg _ (integral_congr_ae ?_)
  filter_upwards [hG0] with x hx
  simp [hx]

-- **Weak Dirichlet problem.** Let `n ≥ 1`, let `Ω ⊆ ℝⁿ` be bounded and open, let `u ∈ H¹₀(Ω)` have
-- the weak gradient `G ∈ L²(Ω)`, and let the flux `J ∈ L²(Ω)` satisfy `∫_Ω J · ∇φ = 0` for every
-- `φ ∈ C_c^∞(Ω)` and `c |G|² ≤ J · G` almost everywhere, `c > 0`. Then `G = 0` and `u = 0` almost
-- everywhere on `Ω`.
theorem ae_zero_of_weak_dirichlet (hn : 0 < n) (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {u : E n → ℝ} {J G : E n → E n} {c : ℝ} (hc0 : 0 < c) (hu : MemH10On Ω u)
    (hJ : MemLp J 2 (volume.restrict Ω)) (hG : MemLp G 2 (volume.restrict Ω))
    (hw : ∀ i, IsWeakPartialDerivOn Ω i u fun x => G x i)
    (hJ0 : ∀ φ, IsTestFunctionOn Ω φ → ∫ x in Ω, ⟪J x, gradient φ x⟫ = 0)
    (hcoer : ∀ᵐ x ∂volume.restrict Ω, c * ‖G x‖ ^ 2 ≤ ⟪J x, G x⟫) :
    G =ᵐ[volume.restrict Ω] 0 ∧ u =ᵐ[volume.restrict Ω] 0 := by
  have hΩm := hΩ.measurableSet
  obtain ⟨hu2, Du, hDu, φ, hφ, hlim, hlimD⟩ := hu
  let D : E n → E n := fun x => WithLp.toLp 2 fun i => Du i x
  have hD : MemLp D 2 (volume.restrict Ω) := memLp_piLp_iff.2 fun i => (hDu i).1
  have hDG := weakGradient_unique hΩ hD hG (fun i => (hDu i).2) hw
  have hd {ψ : E n → ℝ} (hψ : ContDiff ℝ ∞ ψ) (i : Fin n) : Continuous (partialDeriv i ψ) :=
    (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hφ2 (k : ℕ) : MemLp (φ k) 2 (volume.restrict Ω) :=
    (hφ k).1.continuous.memLp_of_hasCompactSupport (hφ k).2.1
  have hφD (k : ℕ) (i : Fin n) : MemLp (partialDeriv i (φ k)) 2 (volume.restrict Ω) :=
    (hd (hφ k).1 i).memLp_of_hasCompactSupport ((hφ k).2.1.fderiv_apply (𝕜 := ℝ) _)
  have hJi (i : Fin n) : MemLp (fun x => J x i) 2 (volume.restrict Ω) := memLp_piLp_iff.1 hJ i
  -- the flux is orthogonal to the gradient of `u`
  have h0 : ∫ x in Ω, ⟪J x, G x⟫ = 0 := by
    have h1 := tendsto_finsetSum Finset.univ fun i _ =>
      tendsto_integral_mul (hJi i) (hDu i).1 (fun k => hφD k i) (hlimD i)
    have h2 (k : ℕ) : ∑ i, ∫ x in Ω, J x i * partialDeriv i (φ k) x = 0 := by
      have h3 (i : Fin n) : Integrable (fun x => J x i * partialDeriv i (φ k) x)
          (volume.restrict Ω) := (hJi i).integrable_mul (hφD k i)
      rw [← integral_finsetSum _ fun i _ => h3 i, ← hJ0 _ (hφ k)]
      exact integral_congr_ae (.of_forall fun x => (inner_gradient_eq_sum _ _ _).symm)
    simp only [h2] at h1
    calc ∫ x in Ω, ⟪J x, G x⟫ = ∫ x in Ω, ∑ i, J x i * Du i x := by
          refine integral_congr_ae ?_
          filter_upwards [hDG] with x hx
          rw [← hx, PiLp.inner_apply]
          exact Finset.sum_congr rfl fun i _ => by simp [D, mul_comm]
      _ = ∑ i, ∫ x in Ω, J x i * Du i x :=
          integral_finsetSum _ fun i _ => (hJi i).integrable_mul (hDu i).1
      _ = 0 := (tendsto_nhds_unique h1 tendsto_const_nhds)
  have hG0 := ae_eq_zero_of_energy hc0 hJ hG hcoer h0
  have hDu0 (i : Fin n) : Du i =ᵐ[volume.restrict Ω] 0 := by
    filter_upwards [hDG, hG0] with x h1 h2
    have h3 : D x i = 0 := by rw [h1, h2]; simp
    exact h3
  refine ⟨hG0, ?_⟩
  -- the zero extension has zero weak gradient on the whole space
  have hv : LocallyIntegrable (Ω.indicator u) :=
    ((memLp_indicator_iff_restrict hΩm.nullMeasurableSet).2 hu2).locallyIntegrable (by norm_num)
  obtain ⟨k, hk⟩ := ae_const_of_weakGradient_zero isOpen_univ isPreconnected_univ
    (hv.locallyIntegrableOn univ) fun i ψ hψ => by
      have hψ2 : MemLp ψ 2 (volume.restrict Ω) :=
        hψ.1.continuous.memLp_of_hasCompactSupport hψ.2.1
      have hψD : MemLp (partialDeriv i ψ) 2 (volume.restrict Ω) :=
        (hd hψ.1 i).memLp_of_hasCompactSupport (hψ.2.1.fderiv_apply (𝕜 := ℝ) _)
      have h1 := tendsto_integral_mul hψD hu2 hφ2 hlim
      have h2 := (tendsto_integral_mul hψ2 (hDu i).1 (fun k => hφD k i) (hlimD i)).neg
      have h3 (k : ℕ) : ∫ x in Ω, partialDeriv i ψ x * φ k x =
          -∫ x in Ω, ψ x * partialDeriv i (φ k) x := by
        have hz (x : E n) (hx : x ∉ Ω) : x ∉ tsupport (φ k) := fun h => hx ((hφ k).2.2 h)
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
            rw [image_eq_zero_of_notMem_tsupport (hz x hx), mul_zero],
          setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
            rw [partialDeriv, fderiv_of_notMem_tsupport ℝ (hz x hx)]; simp]
        have h4 := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (f := ψ)
          (g := φ k) (v := EuclideanSpace.single i 1)
          (((hd hψ.1 i).mul (hφ k).1.continuous).integrable_of_hasCompactSupport
            (hφ k).2.1.mul_left)
          ((hψ.1.continuous.mul (hd (hφ k).1 i)).integrable_of_hasCompactSupport
            hψ.2.1.mul_right)
          ((hψ.1.continuous.mul (hφ k).1.continuous).integrable_of_hasCompactSupport
            hψ.2.1.mul_right) (fun x _ => hψ.1.differentiable (by simp) x)
          (fun x _ => (hφ k).1.differentiable (by simp) x)
        simp only [partialDeriv]
        linarith
      have h5 : ∫ x in Ω, ψ x * Du i x = 0 := by
        rw [integral_congr_ae (g := fun _ => 0) ?_, integral_zero]
        filter_upwards [hDu0 i] with x hx
        simp [hx]
      rw [h5, neg_zero] at h2
      have h6 := tendsto_nhds_unique h1 (h2.congr fun k => (h3 k).symm)
      rw [Measure.restrict_univ]
      simp only [zero_mul, integral_zero, neg_zero]
      rw [← h6, ← integral_indicator hΩm]
      refine integral_congr_ae (.of_forall fun x => ?_)
      by_cases hx : x ∈ Ω <;> simp [hx, mul_comm]
  rw [Measure.restrict_univ] at hk
  -- the constant vanishes, since the complement of `Ω` is not negligible
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hcompl : volume Ωᶜ ≠ 0 := fun h => by
    have h1 : volume (univ : Set (E n)) ≤ volume Ω + volume Ωᶜ := by
      rw [← union_compl_self Ω]; exact measure_union_le _ _
    rw [h, add_zero, measure_univ_of_isAddLeftInvariant] at h1
    exact (hb.measure_lt_top.trans_le h1).false
  obtain ⟨y, hy, hyk⟩ := ((frequently_ae_mem_iff.2 hcompl).and_eventually hk).exists
  rw [indicator_of_notMem hy] at hyk
  filter_upwards [ae_restrict_of_ae hk, ae_restrict_mem hΩm] with x hx hxΩ
  rw [indicator_of_mem hxΩ, ← hyk] at hx
  exact hx

-- **Classical Neumann problem.** Let `Ω ⊆ ℝⁿ` be bounded, open and connected with `C¹` boundary,
-- let `u` be continuous on the closure and differentiable in `Ω`, and let the flux `J` be
-- continuous on the closure, differentiable with `div J = 0` in `Ω` and tangent to the boundary,
-- with `c |∇u|² ≤ J · ∇u` in `Ω`, `c > 0`. Then `u` is constant on `Ω`.
theorem const_of_classical_neumann (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hc : IsPreconnected Ω)
    {u : E n → ℝ} {J : E n → E n} {c : ℝ} (hc0 : 0 < c)
    (hbd : ∀ p ∈ frontier Ω, ∃ ρ : E n → ℝ, ContDiffAt ℝ 1 ρ p ∧ fderiv ℝ ρ p ≠ 0 ∧
      (∀ᶠ x in 𝓝 p, x ∈ Ω ↔ ρ x < 0) ∧ fderiv ℝ ρ p (J p) = 0)
    (hu : ContinuousOn u (closure Ω)) (hud : DifferentiableOn ℝ u Ω)
    (hJ : ContinuousOn J (closure Ω)) (hJd : DifferentiableOn ℝ J Ω)
    (hdiv : ∀ x ∈ Ω, ∑ i, fderiv ℝ J x (EuclideanSpace.single i 1) i = 0)
    (hcoer : ∀ x ∈ Ω, c * ‖gradient u x‖ ^ 2 ≤ ⟪J x, gradient u x⟫) :
    ∃ k : ℝ, ∀ x ∈ Ω, u x = k := by
  have hΩm := hΩ.measurableSet
  obtain ⟨CJ, hCJ⟩ := hb.isCompact_closure.exists_bound_of_continuousOn hJ
  have hgrad (x : E n) (hx : x ∈ Ω) : ‖gradient u x‖ ≤ CJ / c :=
    (norm_le_of_coercive hc0 (hcoer x hx)).trans
      (div_le_div_of_nonneg_right (hCJ x (subset_closure hx)) hc0.le)
  have hfin : IsFiniteMeasure (volume.restrict Ω) := ⟨by
    rw [Measure.restrict_apply_univ]; exact hb.measure_lt_top⟩
  have hmem {F : Type} [NormedAddCommGroup F] {f : E n → F} (hf : ContinuousOn f (closure Ω)) :
      MemLp f 2 (volume.restrict Ω) := by
    obtain ⟨C, hC⟩ := hb.isCompact_closure.exists_bound_of_continuousOn hf
    exact MemLp.of_bound ((hf.mono subset_closure).aestronglyMeasurable hΩm) C
      ((ae_restrict_iff' hΩm).2 (.of_forall fun x hx => hC x (subset_closure hx)))
  have hG2 : MemLp (gradient u) 2 (volume.restrict Ω) :=
    MemLp.of_bound ((InnerProductSpace.toDual ℝ (E n)).symm.continuous.measurable.comp
      (measurable_fderiv ℝ u)).aestronglyMeasurable (CJ / c)
      ((ae_restrict_iff' hΩm).2 (.of_forall hgrad))
  -- the flux is orthogonal to the gradient of every test function
  have hJ0 (φ : E n → ℝ) (hφ : IsTestFunctionOn univ φ) : ∫ x in Ω, ⟪J x, gradient φ x⟫ = 0 := by
    have hφ' := continuous_gradient (hφ.1.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞))
    refine integral_inner_eq_zero_of_local hΩ hb
      (hφ.1.continuous.memLp_of_hasCompactSupport hφ.2.1) (hmem hJ)
      (hφ'.memLp_of_hasCompactSupport (hasCompactSupport_gradient hφ.2.1)) fun p hp => ?_
    have hprod (χ : E n → ℝ) (hχ : ContDiff ℝ ∞ χ) (x : E n) :
        χ x • gradient φ x + φ x • gradient χ x = gradient (fun y => χ y * φ y) x := by
      simp [gradient, ((hχ.differentiable (by simp) x).hasFDerivAt.fun_mul
        (hφ.1.differentiable (by simp) x).hasFDerivAt).fderiv]
    -- it suffices to test with functions supported near `p`
    suffices h : ∃ U : Set (E n), IsOpen U ∧ p ∈ U ∧ ∀ χ, IsTestFunctionOn U χ →
        ∫ x in Ω, ⟪J x, gradient χ x⟫ = 0 by
      obtain ⟨U, hU, hpU, h⟩ := h
      refine ⟨U, hU, hpU, fun χ hχ => ?_⟩
      simp only [hprod χ hχ.1]
      exact h _ ⟨hχ.1.mul hφ.1, hχ.2.1.mul_right, tsupport_mul_subset_left.trans hχ.2.2⟩
    by_cases hpΩ : p ∈ Ω
    · refine ⟨Ω, hΩ, hpΩ, fun χ hχ => ?_⟩
      obtain ⟨C, hC⟩ := (continuous_gradient (hχ.1.of_le
        (by simp : (1 : WithTop ℕ∞) ≤ ∞))).bounded_above_of_compact_support
          (hasCompactSupport_gradient hχ.2.1)
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        simp [gradient, fderiv_of_notMem_tsupport ℝ fun h => hx (hχ.2.2 h)]]
      exact (integral_inner_gradient_eq_zero hΩ hJd hdiv
        (hχ.1.differentiable (by simp)).differentiableOn hχ.2.1 hχ.2.2 fun x _ => hC x).2
    · obtain ⟨ρ, h1, h2, h3, -⟩ := hbd p ⟨hp, by rwa [hΩ.interior_eq]⟩
      obtain ⟨U, ν, hU, hpU, hρ, hρΩ, hν⟩ := exists_chart h1 h2 h3
      refine ⟨U, hU, hpU, fun χ hχ => integral_inner_gradient_eq_zero_of_boundary hΩ hb hJ hJd hdiv
        hU hρ hρΩ hν (fun q hq hqU => ?_) hχ⟩
      obtain ⟨ρ', h1', h2', h3', h4'⟩ := hbd q hq
      have hqU' := hU.mem_nhds hqU
      have hev : ∀ᶠ x in 𝓝 q, x ∈ Ω ↔ ρ x < 0 := by
        filter_upwards [hqU'] with x hx using hρΩ x hx
      have hd := (hρ.differentiableOn one_ne_zero).differentiableAt hqU'
      exact tangent_of_tangent hd.hasFDerivAt (h1'.differentiableAt one_ne_zero).hasFDerivAt
        (eq_zero_on_frontier hΩ hq hd.continuousAt hev)
        (eq_zero_on_frontier hΩ hq h1'.continuousAt h3') h2'
        (by filter_upwards [hev, h3'] with x h5 h6 h7 using h6.1 (h5.2 h7)) h4'
  obtain ⟨-, k, hk⟩ := ae_const_of_weak_neumann hΩ hb hc (fun p hp => by
      obtain ⟨ρ, h1, h2, h3, -⟩ := hbd p hp
      exact ⟨ρ, h1, h2, h3⟩) hc0 (hmem hu) (hmem hJ) hG2
    (fun i => by
      simp only [gradient_apply]
      exact isWeakPartialDerivOn_of_differentiableOn hΩ hud (C := CJ / c)
        ((ae_restrict_iff' hΩm).2 (.of_forall fun x hx => by
          rw [← norm_gradient]; exact hgrad x hx)) i)
    hJ0 ((ae_restrict_iff' hΩm).2 (.of_forall hcoer))
  exact ⟨k, Measure.eqOn_open_of_ae_eq hk hΩ hud.continuousOn continuousOn_const⟩

private theorem le_of_classical_dirichlet (hn : 0 < n) (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {u : E n → ℝ} {J : E n → E n} {c : ℝ} (hc : 0 < c) (hu : ContinuousOn u (closure Ω))
    (hu0 : ∀ p ∈ frontier Ω, u p = 0) (hud : DifferentiableOn ℝ u Ω)
    (hJ : DifferentiableOn ℝ J Ω)
    (hdiv : ∀ x ∈ Ω, ∑ i, fderiv ℝ J x (EuclideanSpace.single i 1) i = 0)
    (hcoer : ∀ x ∈ Ω, c * ‖gradient u x‖ ^ 2 ≤ ⟪J x, gradient u x⟫) {ε : ℝ} (hε : 0 < ε) :
    ∀ x ∈ Ω, u x ≤ ε := by
  let γ : ℝ → ℝ := fun s => expNegInvGlue (s - ε)
  have hγ : ContDiff ℝ 1 γ := expNegInvGlue.contDiff.comp (contDiff_id.sub contDiff_const)
  have hγm : Monotone γ := fun a b h => expNegInvGlue.monotone (sub_le_sub_right h ε)
  let K : Set (E n) := closure Ω ∩ u ⁻¹' Ici ε
  have hK : IsCompact K :=
    hb.isCompact_closure.of_isClosed_subset (hu.preimage_isClosed_of_isClosed isClosed_closure
      isClosed_Ici) inter_subset_left
  have hKΩ : K ⊆ Ω := fun x hx => by
    by_contra h
    have := hu0 x ⟨hx.1, by rwa [hΩ.interior_eq]⟩
    have h2 : ε ≤ u x := hx.2
    linarith
  let g : E n → ℝ := Ω.indicator fun x => γ (u x)
  have hgs : tsupport g ⊆ K := by
    refine closure_minimal (fun x hx => ?_) hK.isClosed
    have hxΩ : x ∈ Ω := by_contra fun h => hx (indicator_of_notMem h _)
    refine ⟨subset_closure hxΩ, ?_⟩
    by_contra h
    exact hx ((indicator_of_mem hxΩ _).trans (expNegInvGlue.zero_of_nonpos
      (by simp only [mem_preimage, mem_Ici, not_le] at h; linarith)))
  have hgc : HasCompactSupport g := hK.of_isClosed_subset (isClosed_tsupport g) hgs
  have hgd (x : E n) (hx : x ∈ Ω) :
      HasFDerivAt g (deriv γ (u x) • fderiv ℝ u x) x := by
    have h1 := ((hγ.differentiable one_ne_zero (u x)).hasDerivAt.comp_hasFDerivAt x
      (hud.differentiableAt (hΩ.mem_nhds hx)).hasFDerivAt)
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [hΩ.mem_nhds hx] with y hy using indicator_of_mem hy _
  have hgrad (x : E n) (hx : x ∈ Ω) : gradient g x = deriv γ (u x) • gradient u x := by
    simp [gradient, (hgd x hx).fderiv]
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hJ.continuousOn.mono hKΩ)
  obtain ⟨M', hM'⟩ := hK.exists_bound_of_continuousOn
    ((hγ.continuous_deriv le_rfl).comp_continuousOn (hu.mono inter_subset_left))
  have hbd (x : E n) (_ : x ∈ Ω) : ‖gradient g x‖ ≤ |M'| * (|M| / c) := by
    by_cases hxK : x ∈ K
    · rw [hgrad x (hKΩ hxK), norm_smul]
      refine mul_le_mul ((hM' x hxK).trans (le_abs_self _)) ((norm_le_of_coercive hc
        (hcoer x (hKΩ hxK))).trans ?_) (norm_nonneg _) (abs_nonneg _)
      gcongr
      exact (hM x hxK).trans (le_abs_self _)
    · have : gradient g x = 0 := by
        simp [gradient, fderiv_of_notMem_tsupport ℝ fun h => hxK (hgs h)]
      rw [this, norm_zero]
      positivity
  obtain ⟨hi, h0⟩ := integral_inner_gradient_eq_zero hΩ hJ hdiv
    (fun x hx => (hgd x hx).differentiableAt.differentiableWithinAt) hgc (hgs.trans hKΩ) hbd
  have hγ' (s : ℝ) : 0 ≤ deriv γ s := hγm.deriv_nonneg
  have hpos (x : E n) : 0 ≤ ⟪J x, gradient g x⟫ := by
    by_cases hx : x ∈ Ω
    · rw [hgrad x hx, inner_smul_right]
      exact mul_nonneg (hγ' _) ((mul_nonneg hc.le (sq_nonneg _)).trans (hcoer x hx))
    · simp [gradient, fderiv_of_notMem_tsupport ℝ fun h => hx (hKΩ (hgs h))]
  have hae := (integral_eq_zero_iff_of_nonneg hpos hi).1 h0
  have hdiff : Differentiable ℝ g := fun x => by
    by_cases hx : x ∈ Ω
    · exact (hgd x hx).differentiableAt
    · exact (HasFDerivAt.of_notMem_tsupport ℝ fun h => hx (hKΩ (hgs h))).differentiableAt
  obtain ⟨k, hk⟩ := const_of_ae_fderiv_eq_zero isOpen_univ isPreconnected_univ
    hdiff.differentiableOn (by
      rw [Measure.restrict_univ]
      filter_upwards [hae] with x hx
      by_cases hxΩ : x ∈ Ω
      · rw [(hgd x hxΩ).fderiv]
        simp only [Pi.zero_apply] at hx
        rw [hgrad x hxΩ, inner_smul_right] at hx
        rcases mul_eq_zero.1 hx with h | h
        · rw [h, zero_smul]
        · have h1 := hcoer x hxΩ
          rw [h] at h1
          have h2 : gradient u x = 0 := by
            have h3 : ‖gradient u x‖ ^ 2 ≤ 0 := by nlinarith
            exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h3 (sq_nonneg _)))
          have h3 : fderiv ℝ u x = 0 := by
            simpa [gradient] using h2
          rw [h3, smul_zero]
      · exact fderiv_of_notMem_tsupport ℝ fun h => hxΩ (hKΩ (hgs h)))
  have hne : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨y, hy⟩ := (ne_univ_iff_exists_notMem _).1 (hgc.isCompact.ne_univ)
  have hk0 : k = 0 := (hk y (mem_univ y)).symm.trans (image_eq_zero_of_notMem_tsupport hy)
  intro x hx
  by_contra! h
  have h1 := hk x (mem_univ x)
  rw [hk0] at h1
  have h2 : g x = γ (u x) := indicator_of_mem hx _
  exact (expNegInvGlue.pos_of_pos (sub_pos.2 h)).ne' (h2.symm.trans h1)

-- **Classical Dirichlet problem.** Let `n ≥ 1`, let `Ω ⊆ ℝⁿ` be bounded and open, let `u` be
-- continuous on the closure, zero on the boundary and differentiable in `Ω`, and let the flux `J`
-- be differentiable with `div J = 0` and `c |∇u|² ≤ J · ∇u` in `Ω`, `c > 0`. Then `u = 0` on `Ω`.
theorem zero_of_classical_dirichlet (hn : 0 < n) (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {u : E n → ℝ} {J : E n → E n} {c : ℝ} (hc : 0 < c) (hu : ContinuousOn u (closure Ω))
    (hu0 : ∀ p ∈ frontier Ω, u p = 0) (hud : DifferentiableOn ℝ u Ω)
    (hJ : DifferentiableOn ℝ J Ω)
    (hdiv : ∀ x ∈ Ω, ∑ i, fderiv ℝ J x (EuclideanSpace.single i 1) i = 0)
    (hcoer : ∀ x ∈ Ω, c * ‖gradient u x‖ ^ 2 ≤ ⟪J x, gradient u x⟫) :
    ∀ x ∈ Ω, u x = 0 := by
  intro x hx
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_)
    (le_of_forall_pos_le_add fun ε hε => ?_)
  · rw [zero_add]
    exact le_of_classical_dirichlet hn hΩ hb hc hu hu0 hud hJ hdiv hcoer hε x hx
  · have hgn (y : E n) : gradient (fun z => -u z) y = -gradient u y := by
      simp [gradient, fderiv_fun_neg]
    have h := le_of_classical_dirichlet (u := fun y => -u y) (J := fun y => -J y) hn hΩ hb hc hu.neg
      (fun p hp => by simp [hu0 p hp]) hud.neg hJ.neg
      (fun y hy => by simpa [fderiv_fun_neg] using hdiv y hy)
      (fun y hy => by simpa [hgn] using hcoer y hy) hε x hx
    linarith

end MathlibExt.Analysis.PDE.DivergenceFormUniqueness
