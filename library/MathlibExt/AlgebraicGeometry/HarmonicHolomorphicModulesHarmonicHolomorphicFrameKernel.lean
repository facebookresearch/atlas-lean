/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.HarmonicHolomorphicFrameModels
import MathlibExt.Analysis.Complex.SeveralVariables.Analytic
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
import Mathlib.Topology.Algebra.Module.Star
import Mathlib.Tactic.NoncommRing

/-!
# Kernel coordinates in a holomorphic gauge

Let `B` be a smooth complex bundle of rank `r` with Hermitian metric `h` and smooth connection `A`
on a manifold smooth over both `ℝ` and `ℂ`. Assume `SectionCalculus B (unitaryPart B h A)` and
`BarMultiplicationCalculus B h A`. For each open `U` inside the domain of a supplied local
holomorphic frame, its inverse gauge gives an `𝒪(U)`-linear equivalence between the kernel of the
bar connection on `U` and `𝒪(U)ʳ`. These equivalences commute with restriction to smaller opens.

## References

* [C. Simpson, *The Hodge filtration on nonabelian cohomology* (arXiv:alg-geom/9604005v1,
  §2, pp. 9–11) (not read; unverified)][simpson1996hodge]
-/

public noncomputable section

open Set Filter TopologicalSpace
open MathlibExt.AlgebraicGeometry.KahlerClassGeometry
open MathlibExt.AlgebraicGeometry.ManifoldDifferentialForms
open MathlibExt.AlgebraicGeometry.SmoothHarmonicBundleGeometry
open MathlibExt.AlgebraicGeometry.HarmonicHorizontalSheaves
open MathlibExt.AlgebraicGeometry.HolomorphicCoefficientSheaves
open MathlibExt.AlgebraicGeometry.HarmonicHolomorphicSectionKernels
open MathlibExt.AlgebraicGeometry.HarmonicHolomorphicModuleModels
open MathlibExt.AlgebraicGeometry.HarmonicHolomorphicFrameModels
open scoped Manifold ContDiff Topology Matrix Matrix.Norms.Elementwise ComplexOrder

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
  {r : ℕ}

section Calculus

variable {E G K : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup K] [NormedSpace ℝ K]

private abbrev SmoothAt' (f : M → E) (x : M) :=
  ContMDiffAt 𝓘(ℝ, Coordinates n) 𝓘(ℝ, E) ∞ f x

local notation "SmoothAt" => SmoothAt' (n := n)

private abbrev D (f : M → E) (x : M) (u : Coordinates n) : E :=
  mfderiv 𝓘(ℝ, Coordinates n) 𝓘(ℝ, E) f x u

private theorem d_within {f : M → E} {S : Set M} {x : M} (hs : S ∈ 𝓝 x) (u : Coordinates n) :
    (show E from mfderivWithin 𝓘(ℝ, Coordinates n) 𝓘(ℝ, E) f S x u) = D f x u :=
  congr($(mfderivWithin_of_mem_nhds (I := 𝓘(ℝ, Coordinates n)) (I' := 𝓘(ℝ, E)) (f := f) hs) u)

private theorem d_congr {f g : M → E} {x : M} (he : f =ᶠ[𝓝 x] g) (u : Coordinates n) :
    D f x u = D g x u := congr($(he.mfderiv_eq (I := 𝓘(ℝ, Coordinates n)) (I' := 𝓘(ℝ, E))) u)

private theorem smooth_bilin (b : E →L[ℝ] G →L[ℝ] K) {f : M → E} {g : M → G} {x : M}
    (hf : SmoothAt f x) (hg : SmoothAt g x) : SmoothAt (fun y ↦ b (f y) (g y)) x :=
  b.isBoundedBilinearMap.contDiff.comp_contMDiffAt (hf.prodMk_space hg)

private theorem d_bilin (b : E →L[ℝ] G →L[ℝ] K) {f : M → E} {g : M → G} {x : M}
    (hf : SmoothAt f x) (hg : SmoothAt g x) (u : Coordinates n) :
    D (fun y ↦ b (f y) (g y)) x u = b (f x) (D g x u) + b (D f x u) (g x) := by
  have h₁ := (hf.mdifferentiableAt (by simp)).hasMFDerivAt
  have h₂ := (hg.mdifferentiableAt (by simp)).hasMFDerivAt
  let df : Coordinates n →L[ℝ] E := mfderiv 𝓘(ℝ, Coordinates n) 𝓘(ℝ, E) f x
  let dg : Coordinates n →L[ℝ] G := mfderiv 𝓘(ℝ, Coordinates n) 𝓘(ℝ, G) g x
  have hd : HasMFDerivAt 𝓘(ℝ, Coordinates n) 𝓘(ℝ, K) (fun y ↦ b (f y) (g y)) x
      (b.precompR (Coordinates n) (f x) dg + b.precompL (Coordinates n) df (g x)) := by
    refine ⟨b.isBoundedBilinearMap.continuous.continuousAt.comp (h₁.1.prodMk h₂.1), ?_⟩
    have hb := b.hasFDerivWithinAt_of_bilinear (f := f ∘ (extChartAt 𝓘(ℝ, Coordinates n) x).symm)
      (g := g ∘ (extChartAt 𝓘(ℝ, Coordinates n) x).symm) (f' := df) (g' := dg) h₁.2 h₂.2
    simpa only [Function.comp_apply, extChartAt_to_inv] using! hb
  exact congr($(hd.mfderiv) u)

private theorem d_linear (L : E →L[ℝ] G) {f : M → E} {x : M} (hf : SmoothAt f x)
    (u : Coordinates n) : D (fun y ↦ L (f y)) x u = L (D f x u) := by
  have hd := L.hasFDerivAt.hasMFDerivAt.comp x (hf.mdifferentiableAt (by simp)).hasMFDerivAt
  exact congr($(hd.mfderiv) u)

end Calculus

local notation "Sm" => SmoothAt' (n := n)

private abbrev mm : Matrices r →L[ℝ] Matrices r →L[ℝ] Matrices r :=
  (LinearMap.mul ℝ _).toContinuousBilinearMap

private abbrev mv : Matrices r →L[ℝ] FiberCoordinates r →L[ℝ] FiberCoordinates r :=
  (Matrix.mulVecBilin ℝ ℝ).toContinuousBilinearMap

private theorem smooth_inv {Q : M → Matrices r} {x : M} (hQ : Sm Q x) (hq : IsUnit (Q x)) :
    Sm (fun y ↦ (Q y)⁻¹) x := by
  have hdet : ContDiff ℝ ∞ (Matrix.det : Matrices r → ℂ) := by
    change ContDiff ℝ ∞ (fun z : Matrices r ↦ z.det)
    simp_rw [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
    fun_prop
  have hadj : ContDiff ℝ ∞ (Matrix.adjugate : Matrices r → Matrices r) := by
    apply contDiff_pi.mpr; intro i
    apply contDiff_pi.mpr; intro j
    simp only [Matrix.adjugate_apply]
    apply hdet.comp
    apply contDiff_pi.mpr; intro k
    change ContDiff ℝ ∞ (fun z : Matrices r ↦ Function.update z j (Pi.single i 1) k)
    by_cases hk : k = j
    · subst k
      convert! (contDiff_const (𝕜 := ℝ) (n := ∞) (E := Matrices r)
        (c := (Pi.single i 1 : FiberCoordinates r))) using 1
      exact funext fun z ↦ Function.update_self ..
    · convert! (ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin r ↦ FiberCoordinates r) k).contDiff
        (n := ∞) using 1
      exact funext fun z ↦ Function.update_of_ne hk _ _
  have hdq := hdet.comp_contMDiffAt hQ
  have hn := ((Q x).isUnit_iff_isUnit_det.mp hq).ne_zero
  have hu := hdq.continuousAt.eventually_ne hn
  have hs : ContDiff ℝ ∞ (fun p : ℂ × Matrices r ↦ p.1 • p.2) := contDiff_smul
  have hi : ContDiffAt ℝ ∞ (fun c : ℂ ↦ c⁻¹) (Q x).det := by fun_prop (disch := assumption)
  have hiq : Sm (fun y ↦ (Q y).det⁻¹) x := hi.comp_contMDiffAt (f := Matrix.det ∘ Q) hdq
  have haq : Sm (fun y ↦ (Q y).adjugate) x := hadj.comp_contMDiffAt (f := Q) hQ
  have h := hs.comp_contMDiffAt (hiq.prodMk_space haq)
  apply h.congr_of_eventuallyEq
  filter_upwards [hu] with y hy
  change (Q y)⁻¹ = (Q y).det⁻¹ • (Q y).adjugate
  simp [Matrix.nonsing_inv_apply _ (isUnit_iff_ne_zero.mpr hy)]

private abbrev barD {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : M → E) (x : M) (u : Coordinates n) : E :=
  (1 / 2 : ℂ) • (D f x u + Complex.I • D f x (Complex.I • u))

private theorem bar_mulVec {P : M → Matrices r} {v : M → FiberCoordinates r} {x : M}
    (hP : Sm P x) (hv : Sm v x) (u : Coordinates n) :
    barD (fun y ↦ P y *ᵥ v y) x u = P x *ᵥ barD v x u + barD P x u *ᵥ v x := by
  have hd (w : Coordinates n) : D (fun y ↦ P y *ᵥ v y) x w =
      P x *ᵥ D v x w + D P x w *ᵥ v x := d_bilin mv hP hv w
  simp only [barD, hd, Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.smul_mulVec, Matrix.add_mulVec]
  module

variable (B : SmoothComplexBundle n M r)

private theorem transition_apply (i j : Fin B.count) (y : M) (v : FiberCoordinates r) :
    transitionMatrix B i j y *ᵥ v = B.core.coordChange j i y v :=
  LinearMap.toMatrix'_mulVec _ _

private theorem transition_smooth (i j : Fin B.count) {y : M}
    (hi : y ∈ B.core.baseSet i) (hj : y ∈ B.core.baseSet j) : Sm (transitionMatrix B i j) y := by
  let L : (FiberCoordinates r →L[ℂ] FiberCoordinates r) →ₗ[ℂ] Matrices r :=
    LinearMap.toMatrix'.toLinearMap.comp LinearMap.toContinuousLinearMap.symm.toLinearMap
  exact ((LinearMap.toContinuousLinearMap L).restrictScalars ℝ).contDiff.comp_contMDiffAt
    (f := B.core.coordChange j i)
    ((B.smooth j i).contMDiffAt ((B.core.isOpen_baseSet j).inter (B.core.isOpen_baseSet i)
      |>.mem_nhds ⟨hj, hi⟩))

private theorem transition_unit (i j : Fin B.count) {y : M}
    (hi : y ∈ B.core.baseSet i) (hj : y ∈ B.core.baseSet j)
    : IsUnit (transitionMatrix B i j y) := by
  apply isUnit_iff_exists_inv.mpr
  refine ⟨transitionMatrix B j i y, ?_⟩
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro v
  change (transitionMatrix B i j y * transitionMatrix B j i y) *ᵥ v = (1 : Matrices r) *ᵥ v
  rw [← Matrix.mulVec_mulVec, transition_apply, transition_apply, Matrix.one_mulVec,
    B.core.coordChange_comp i j i y ⟨⟨hi, hj⟩, hi⟩, B.core.coordChange_self i y hi]

private theorem transition_metric_deriv (h : HermitianMetric B) (i j : Fin B.count) {y : M}
    (hi : y ∈ B.core.baseSet i) (hj : y ∈ B.core.baseSet j) (u : Coordinates n) :
    let T := transitionMatrix B i j
    D (h.matrix j) y u = (D T y u)ᴴ * h.matrix i y * T y +
      (T y)ᴴ * D (h.matrix i) y u * T y + (T y)ᴴ * h.matrix i y * D T y u := by
  let T := transitionMatrix B i j
  have ht : Sm T y := transition_smooth B i j hi hj
  have hh : Sm (h.matrix i) y := by
    apply ContMDiffOn.contMDiffAt (s := B.core.baseSet i)
    · exact h.smooth i
    · exact (B.core.isOpen_baseSet i).mem_nhds hi
  let ct : Matrices r →L[ℝ] Matrices r := (starL' ℝ).toContinuousLinearMap
  have hc : Sm (fun z ↦ ct (T z)) y := ct.contDiff.comp_contMDiffAt (f := T) ht
  have he : h.matrix j =ᶠ[𝓝 y] fun z ↦ (T z)ᴴ * h.matrix i z * T z :=
    eventuallyEq_of_mem (((B.core.isOpen_baseSet i).inter (B.core.isOpen_baseSet j)).mem_nhds
      ⟨hi, hj⟩) fun z hz ↦ h.transition i j z hz
  rw [d_congr he u]
  change D (fun z ↦ mm (mm (ct (T z)) (h.matrix i z)) (T z)) y u = _
  erw [d_bilin mm (smooth_bilin mm hc hh) ht u, d_bilin mm hc hh u, d_linear ct ht u]
  change ((T y)ᴴ * h.matrix i y) * D T y u +
    ((T y)ᴴ * D (h.matrix i) y u + (D T y u)ᴴ * h.matrix i y) * T y = _
  change _ = (D T y u)ᴴ * h.matrix i y * T y + (T y)ᴴ * D (h.matrix i) y u * T y +
    (T y)ᴴ * h.matrix i y * D T y u
  noncomm_ring

-- Differentiate the metric transformation and cancel the two derivative terms involving `Tᴴ`.
private theorem adjoint_change {T V H J dH dJ P R P' R' : Matrices r}
    (ht : IsUnit T) (hh : IsUnit H) (hm : J = Tᴴ * H * T)
    (hd : dJ = Vᴴ * H * T + Tᴴ * dH * T + Tᴴ * H * V)
    (ha : T * R = P * T + V) (hp : H * P' = dH - Pᴴ * H)
    (hr : J * R' = dJ - Rᴴ * J) : T * R' = P' * T + V := by
  have hc : Rᴴ * Tᴴ = Tᴴ * Pᴴ + Vᴴ := by
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_add] using
      congrArg Matrix.conjTranspose ha
  apply (((Matrix.isUnit_conjTranspose _).2 ht).mul hh).mul_right_inj.mp
  calc
    (Tᴴ * H) * (T * R') = J * R' := by rw [hm, mul_assoc (Tᴴ * H)]
    _ = dJ - Rᴴ * J := hr
    _ = (Tᴴ * H) * (P' * T + V) := by
      rw [hd, hm]
      linear_combination (norm := noncomm_ring) -hc * H * T - Tᴴ * hp * T

private theorem unitary_change (h : HermitianMetric B) (A : SmoothConnection B) (i j : Fin B.count)
    {y : M} (hi : y ∈ B.core.baseSet i) (hj : y ∈ B.core.baseSet j) (u : Coordinates n) :
    let T := transitionMatrix B i j
    T y * unitaryPart B h A j y u = unitaryPart B h A i y u * T y + D T y u := by
  let T := transitionMatrix B i j
  have ht := transition_unit B i j hi hj
  have hm := h.transition i j y ⟨hi, hj⟩
  have ha : T y * A.matrix j y u = A.matrix i y u * T y + D T y u := by
    rw [A.transition i j y ⟨hi, hj⟩ u]
    erw [d_within (f := T)
      (((B.core.isOpen_baseSet i).inter (B.core.isOpen_baseSet j)).mem_nhds ⟨hi, hj⟩) u]
    change T y * ((T y)⁻¹ * _ * T y + (T y)⁻¹ * D T y u) = _
    simp only [mul_add, ← mul_assoc,
      Matrix.mul_nonsing_inv _ ((T y).isUnit_iff_isUnit_det.mp ht), one_mul]
  have had (k : Fin B.count) (hk : y ∈ B.core.baseSet k) :
      h.matrix k y * adjointConnection B h A k y u =
        D (h.matrix k) y u - (A.matrix k y u)ᴴ * h.matrix k y := by
    rw [adjointConnection]
    simp only [mul_sub, ← mul_assoc, Matrix.mul_nonsing_inv _
      ((h.matrix k y).isUnit_iff_isUnit_det.mp (h.positive k y hk).isUnit), one_mul]
    exact congrArg (· - (A.matrix k y u)ᴴ * h.matrix k y)
      (d_within (f := h.matrix k) ((B.core.isOpen_baseSet k).mem_nhds hk) u)
  have hb := adjoint_change ht (h.positive i y hi).isUnit hm
    (transition_metric_deriv B h i j hi hj u)
    ha (had i hi) (had j hj)
  change T y * ((1 / 2 : ℂ) • (_ + _)) = ((1 / 2 : ℂ) • (_ + _)) * T y + D T y u
  change T y * adjointConnection B h A j y u = adjointConnection B h A i y u * T y + D T y u at hb
  simp only [Matrix.mul_smul, Matrix.smul_mul, mul_add, add_mul, ha, hb]
  module

private theorem bar_change (h : HermitianMetric B) (A : SmoothConnection B) (i j : Fin B.count)
    {y : M} (hi : y ∈ B.core.baseSet i) (hj : y ∈ B.core.baseSet j) (u : Coordinates n) :
    let T := transitionMatrix B i j
    T y * extractedBarConnection B h A j y u =
      extractedBarConnection B h A i y u * T y + barD T y u := by
  dsimp only [extractedBarConnection, typeZeroOne, barD]
  simp only [Matrix.mul_smul, Matrix.smul_mul, mul_add, add_mul, unitary_change B h A i j hi hj]
  module

variable {B} {h : HermitianMetric B} {A : SmoothConnection B} {x : M}
  (F : LocalHolomorphicFrame B h A x)

private theorem gauge_smooth {y : M} (hy : y ∈ F.domain) : Sm F.gauge y := by
  apply ContMDiffOn.contMDiffAt (s := (F.domain : Set M))
  · exact F.smooth
  · exact F.domain.isOpen.mem_nhds hy

private theorem gauge_bar {y : M} (hy : y ∈ F.domain) (u : Coordinates n) :
    barD F.gauge y u + extractedBarConnection B h A F.originalFrame y u * F.gauge y = 0 := by
  have e := F.bar ⟨y, hy⟩ u
  unfold barGaugeValue at e
  erw [d_within (f := F.gauge) (F.domain.isOpen.mem_nhds hy) u,
    d_within (f := F.gauge) (F.domain.isOpen.mem_nhds hy) (Complex.I • u)] at e
  exact e

private theorem kernel_value (U : Opens M) (s : RoughSection B U) (i : Fin B.count) (y : U)
    (hi : y.val ∈ B.core.baseSet i) (u : Coordinates n) :
    barConnectionValue B h A i U s y u = barD (coordinateSection B i U s) y.val u +
      extractedBarConnection B h A i y.val u *ᵥ coordinateSection B i U s y.val := by
  rw [barConnectionValue_formula]
  have hn := (U.isOpen.inter (B.core.isOpen_baseSet i)).mem_nhds ⟨y.property, hi⟩
  erw [d_within (f := coordinateSection B i U s) hn u,
    d_within (f := coordinateSection B i U s) hn (Complex.I • u)]

private def liftFrame (U : Opens M) (v : M → FiberCoordinates r) : RoughSection B U :=
  fun y ↦ B.core.coordChange F.originalFrame (B.core.indexAt y.val) y.val (v y.val)

private theorem lift_coord {U : Opens M} (a : U ≤ F.domain) (v : M → FiberCoordinates r)
    (i : Fin B.count) {y : M} (hy : y ∈ U) (hi : y ∈ B.core.baseSet i) :
    coordinateSection B i U (liftFrame F U v) y =
      transitionMatrix B i F.originalFrame y *ᵥ v y := by
  simp only [coordinateSection, dite_eq_left hy, VectorBundleCore.localTriv_apply,
    liftFrame, transition_apply]
  exact B.core.coordChange_comp _ _ _ y ⟨⟨F.inFrame (a hy), B.core.mem_baseSet_at y⟩, hi⟩ _

private theorem lift_mem {U : Opens M} (a : U ≤ F.domain) (v : M → FiberCoordinates r)
    (hs : ∀ y ∈ U, Sm v y)
    (hb : ∀ y ∈ U, ∀ u, barD v y u + extractedBarConnection B h A F.originalFrame y u *ᵥ v y = 0) :
    IsBarHolomorphic B h A U (liftFrame F U v) := by
  have loc (i : Fin B.count) (y : M) (hy : y ∈ U) (hi : y ∈ B.core.baseSet i) :
      coordinateSection B i U (liftFrame F U v) =ᶠ[𝓝 y]
        fun z ↦ transitionMatrix B i F.originalFrame z *ᵥ v z :=
    eventuallyEq_of_mem ((U.isOpen.inter (B.core.isOpen_baseSet i)).mem_nhds ⟨hy, hi⟩)
      fun _ hz ↦ lift_coord F a v i hz.1 hz.2
  constructor
  · intro i y hy
    exact ((smooth_bilin mv (transition_smooth B i F.originalFrame hy.2 (F.inFrame (a hy.1)))
      (hs y hy.1)).congr_of_eventuallyEq (loc i y hy.1 hy.2)).contMDiffWithinAt
  intro i y hi u
  let T := transitionMatrix B i F.originalFrame
  have hf := F.inFrame (a y.property)
  have e := loc i y.val y.property hi
  have eb : barD (coordinateSection B i U (liftFrame F U v)) y.val u =
      barD (fun z ↦ T z *ᵥ v z) y.val u := by simp only [barD, d_congr e, T]
  rw [kernel_value U _ i y hi u, eb, e.eq_of_nhds,
    bar_mulVec (transition_smooth B i _ hi hf) (hs _ y.property)]
  have eq := congrArg (fun P : Matrices r ↦ P *ᵥ v y.val) (bar_change B h A i _ hi hf u)
  simp only [Matrix.add_mulVec, ← Matrix.mulVec_mulVec] at eq
  have hz := congrArg (fun w ↦ T y.val *ᵥ w) (hb y.val y.property u)
  simp only [Matrix.mulVec_add, Matrix.mulVec_zero] at hz
  change T y.val *ᵥ _ + barD T y.val u *ᵥ v y.val + _ *ᵥ (T y.val *ᵥ v y.val) = 0
  rw [← hz, eq]; abel

private theorem gauge_product {v : M → FiberCoordinates r} {y : M} (hy : y ∈ F.domain)
    (hv : Sm v y) (u : Coordinates n) :
    barD (fun z ↦ F.gauge z *ᵥ v z) y u +
      extractedBarConnection B h A F.originalFrame y u *ᵥ (F.gauge y *ᵥ v y) =
        F.gauge y *ᵥ barD v y u := by
  rw [bar_mulVec (gauge_smooth F hy) hv, add_assoc, Matrix.mulVec_mulVec, ← Matrix.add_mulVec,
    gauge_bar F hy u, Matrix.zero_mulVec, add_zero]

section HolomorphicCoordinates

variable [IsManifold 𝓘(ℝ, Coordinates n) ∞ M]

-- The preferred real and complex charts have the same underlying maps.
private theorem scalar_mdifferentiable {f : M → ℂ} {y : M} (hs : Sm f y)
    (hb : ∀ u : Coordinates n, barD f y u = 0) :
    MDifferentiableAt 𝓘(ℂ, Coordinates n) 𝓘(ℂ, ℂ) f y := by
  let L : Coordinates n →L[ℝ] ℂ := mfderiv 𝓘(ℝ, Coordinates n) 𝓘(ℝ, ℂ) f y
  have hI (v : Coordinates n) : L (Complex.I • v) = Complex.I * L v := by
    have e := hb v
    change (1 / 2 : ℂ) * (L v + Complex.I * L (Complex.I • v)) = 0 at e
    linear_combination (-2 * Complex.I) * e + L (Complex.I • v) * Complex.I_sq
  let C : Coordinates n →L[ℂ] ℂ :=
    { toFun := L
      map_add' := L.map_add
      map_smul' := fun c v ↦ by
        have ec : c • v = c.re • v + c.im • (Complex.I • v) := by
          rw [← Complex.coe_smul, ← Complex.coe_smul, smul_smul, ← add_smul, Complex.re_add_im]
        rw [ec, L.map_add, L.map_smul, L.map_smul, hI]
        simp only [Complex.real_smul, smul_eq_mul, RingHom.id_apply]
        rw [← mul_assoc, ← add_mul, Complex.re_add_im]
      cont := L.continuous }
  let e := extChartAt 𝓘(ℝ, Coordinates n) y
  have hR : HasMFDerivAt 𝓘(ℝ, Coordinates n) 𝓘(ℝ, ℂ) f (e.symm (e y)) L := by
    rw [e.left_inv (mem_extChartAt_source y)]
    exact (hs.mdifferentiableAt (by simp)).hasMFDerivAt
  have hinv := (mdifferentiableWithinAt_extChartAt_symm (I := 𝓘(ℝ, Coordinates n))
    (mem_extChartAt_target y)).hasMFDerivWithinAt
  rw [mfderivWithin_range_extChartAt_symm] at hinv
  have hchart := (hR.comp_hasMFDerivWithinAt (e y) hinv).hasFDerivWithinAt
  have hC : HasMFDerivAt 𝓘(ℂ, Coordinates n) 𝓘(ℂ, ℂ) f y C :=
    ⟨hs.continuousAt, HasFDerivWithinAt.of_restrictScalars ℝ (f' := C) hchart rfl⟩
  exact hC.mdifferentiableAt

private theorem scalar_holomorphic [IsManifold 𝓘(ℂ, Coordinates n) ∞ M]
    (U : Opens M) (f : M → ℂ) (hs : ∀ y ∈ U, Sm f y)
    (hb : ∀ y ∈ U, ∀ u : Coordinates n, barD f y u = 0) :
    IsHolomorphic (Coordinates n) M (fun y : U ↦ f y.val) := by
  intro a
  let e := extChartAt 𝓘(ℂ, Coordinates n) a
  have ho : IsOpen (chartDomain ℂ (Coordinates n) M U a) :=
    (continuousOn_extChartAt_symm a).isOpen_inter_preimage (isOpen_extChartAt_target a) U.isOpen
  apply MathlibExt.SeveralComplexVariables.contDiffOn_of_differentiableOn_of_isOpen ho
  have hd : MDifferentiableOn 𝓘(ℂ, Coordinates n) 𝓘(ℂ, ℂ) f U :=
    fun y hy ↦ (scalar_mdifferentiable (hs y hy) (hb y hy)).mdifferentiableWithinAt
  have he : MDifferentiableOn 𝓘(ℂ, Coordinates n) 𝓘(ℂ, Coordinates n) e.symm e.target :=
    mdifferentiableOn_extChartAt_symm
  apply ((hd.comp (he.mono Set.inter_subset_left) fun _ hz ↦ hz.2).differentiableOn).congr
  intro z hz
  change z ∈ chartDomain ℂ (Coordinates n) M U a at hz
  simp only [chartFunction, dite_eq_left hz, Function.comp_apply, e]

variable [SectionCalculus B (unitaryPart B h A)] [BarMultiplicationCalculus B h A]

private abbrev coeff (U : Opens M) (s : RoughSection B U) (y : M) :=
  (F.gauge y)⁻¹ *ᵥ coordinateSection B F.originalFrame U s y

private theorem coeff_holo [IsManifold 𝓘(ℂ, Coordinates n) ∞ M] (U : Opens M) (a : U ≤ F.domain)
    (s : holomorphicKernel B h A U) (j : Fin r) :
    IsHolomorphic (Coordinates n) M (fun y : U ↦ coeff F U s.val y.val j) := by
  let v := coordinateSection B F.originalFrame U s.val
  let w := coeff F U s.val
  have hv (y : M) (hy : y ∈ U) : Sm v y := (s.property.1 F.originalFrame).contMDiffAt
    ((U.isOpen.inter (B.core.isOpen_baseSet F.originalFrame)).mem_nhds ⟨hy, F.inFrame (a hy)⟩)
  have hw (y : M) (hy : y ∈ U) : Sm w y := smooth_bilin mv
    (smooth_inv (gauge_smooth F (a hy)) (F.invertible ⟨y, a hy⟩)) (hv y hy)
  have he (y : M) (hy : y ∈ U) : F.gauge y *ᵥ w y = v y := by
    change F.gauge y *ᵥ ((F.gauge y)⁻¹ *ᵥ v y) = _
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _
      ((F.gauge y).isUnit_iff_isUnit_det.mp (F.invertible ⟨y, a hy⟩)), Matrix.one_mulVec]
  apply scalar_holomorphic U (fun y ↦ w y j)
  · exact fun y hy ↦ (ContinuousLinearMap.proj (R := ℝ) j).contDiff.comp_contMDiffAt
      (f := w) (hw y hy)
  intro y hy u
  have el := eventuallyEq_of_mem (U.isOpen.mem_nhds hy) he
  have ep := gauge_product F (a hy) (hw y hy) u
  have ez := s.property.2 F.originalFrame ⟨y, hy⟩ (F.inFrame (a hy)) u
  rw [kernel_value U _ F.originalFrame ⟨y, hy⟩ (F.inFrame (a hy)) u] at ez
  have hbar : barD (fun z ↦ F.gauge z *ᵥ w z) y u = barD v y u := by
    simp only [barD, d_congr el]
  rw [hbar, he y hy] at ep
  have hw0 : barD w y u = 0 := Matrix.mulVec_injective_of_isUnit (F.invertible ⟨y, a hy⟩)
    (by rw [← ep, Matrix.mulVec_zero]; exact ez)
  have proj (t : Coordinates n) : D (fun z ↦ w z j) y t = D w y t j :=
    d_linear (ContinuousLinearMap.proj (R := ℝ) j) (hw y hy) t
  simpa only [barD, proj] using! congrFun hw0 j

private def coordinateMap [IsManifold 𝓘(ℂ, Coordinates n) ∞ M] (U : Opens M) (a : U ≤ F.domain) :
    holomorphicKernel B h A U →ₗ[HolomorphicScalars (n := n) U]
      (Fin r → HolomorphicScalars (n := n) U) where
  toFun s j := ⟨fun y ↦ coeff F U s.val y.val j, coeff_holo F U a s j⟩
  map_add' s t := by
    funext j; apply Subtype.ext; funext y
    change coeff F U (s.val + t.val) y.val j = coeff F U s.val y.val j + coeff F U t.val y.val j
    simp only [coeff, coordinateSection, dite_eq_left y.property, VectorBundleCore.localTriv_apply]
    exact congrFun (map_add ((Matrix.mulVecLin ((F.gauge y.val)⁻¹)).comp
      (B.core.coordChange (B.core.indexAt y.val) F.originalFrame y.val).toLinearMap)
      (s.val y) (t.val y)) j
  map_smul' f s := by
    funext j; apply Subtype.ext; funext y
    change coeff F U (f • s.val) y.val j = f.val y * coeff F U s.val y.val j
    simp only [coeff, coordinateSection, dite_eq_left y.property, VectorBundleCore.localTriv_apply]
    exact congrFun (map_smul ((Matrix.mulVecLin ((F.gauge y.val)⁻¹)).comp
      (B.core.coordChange (B.core.indexAt y.val) F.originalFrame y.val).toLinearMap)
      (f.val y) (s.val y)) j

section Equivalence

variable [IsManifold 𝓘(ℂ, Coordinates n) ∞ M] (U : Opens M) (a : U ≤ F.domain)

private theorem coordinateMap_injective : Function.Injective (coordinateMap F U a) := by
  intro s t he
  apply Subtype.ext
  funext y
  have hval : coeff F U s.val y.val = coeff F U t.val y.val :=
    funext fun j ↦ congrArg (fun c : HolomorphicScalars (n := n) U ↦ c.val y) (congrFun he j)
  have hcoord := Matrix.mulVec_injective_of_isUnit (Matrix.isUnit_nonsing_inv_iff.mpr
    (F.invertible ⟨y.val, a y.property⟩)) hval
  let k := B.core.indexAt y.val
  have hk := B.core.mem_baseSet_at y.val
  have hi := F.inFrame (a y.property)
  have eq := congrArg (B.core.coordChange F.originalFrame k y.val) hcoord
  have back (v : FiberCoordinates r) : B.core.coordChange F.originalFrame k y.val
      (B.core.coordChange k F.originalFrame y.val v) = v :=
    (B.core.coordChange_comp k F.originalFrame k y.val ⟨⟨hk, hi⟩, hk⟩ v).trans
      (B.core.coordChange_self k y.val hk v)
  have ev (v : RoughSection B U) : coordinateSection B F.originalFrame U v y.val =
      B.core.coordChange k F.originalFrame y.val (v y) := by
    simp only [coordinateSection, dite_eq_left y.property, VectorBundleCore.localTriv_apply, k]
  rw [ev, ev] at eq
  exact (back (s.val y)).symm.trans (eq.trans (back (t.val y)))

private theorem coordinateMap_surjective : Function.Surjective (coordinateMap F U a) := by
  apply LinearMap.range_eq_top.mp
  apply top_unique
  rw [← (Pi.basisFun (HolomorphicScalars (n := n) U) (Fin r)).span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  let b : FiberCoordinates r := Pi.single i 1
  let v : M → FiberCoordinates r := fun y ↦ F.gauge y *ᵥ b
  have hs : ∀ y ∈ U, Sm v y := fun y hy ↦ smooth_bilin mv (gauge_smooth F (a hy)) contMDiffAt_const
  refine ⟨⟨liftFrame F U v, lift_mem F a v hs ?_⟩, ?_⟩
  · intro y hy u
    have hprod := gauge_product F (v := fun _ ↦ b) (a hy) contMDiffAt_const u
    have dz (t : Coordinates n) : D (fun _ : M ↦ b) y t = 0 := by
      unfold D; rw [mfderiv_const]; rfl
    simpa only [barD, dz, smul_zero, add_zero, Matrix.mulVec_zero] using hprod
  · funext j; apply Subtype.ext; funext y
    change ((F.gauge y.val)⁻¹ *ᵥ coordinateSection B F.originalFrame U
      (liftFrame F U v) y.val) j = _
    rw [lift_coord F a v _ y.property (F.inFrame (a y.property)), transition_apply,
      B.core.coordChange_self _ _ (F.inFrame (a y.property))]
    change ((F.gauge y.val)⁻¹ *ᵥ (F.gauge y.val *ᵥ b)) j = _
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ ((F.gauge y.val).isUnit_iff_isUnit_det.mp
      (F.invertible ⟨y.val, a y.property⟩)), Matrix.one_mulVec]
    rw [Pi.basisFun_apply]
    by_cases e : j = i <;> simp [b, e]

end Equivalence

end HolomorphicCoordinates

/-- These same genuine frames identify the actual holomorphic kernel with finite free O-modules. -/
@[nolint defsWithUnderscore]
def harmonic_holomorphic_frame_kernel
    [IsManifold 𝓘(ℝ, Coordinates n) ∞ M] [IsManifold 𝓘(ℂ, Coordinates n) ∞ M]
    (B : SmoothComplexBundle n M r)
    (h : HermitianMetric B) (A : SmoothConnection B)
    [SectionCalculus B (unitaryPart B h A)] [BarMultiplicationCalculus B h A]
    (x : M) (F : LocalHolomorphicFrame B h A x) : KernelFrameModel B h A F where
  coordinates U a := LinearEquiv.ofBijective (coordinateMap F U a)
    ⟨coordinateMap_injective F U a, coordinateMap_surjective F U a⟩
  formula _ _ _ _ _ := rfl
  restriction U V _ _ c s y j := by
    change coeff F V (restrictSection B c s.val) y.val j = coeff F U s.val y.val j
    simp only [coeff, coordinateSection, dite_eq_left y.property,
      dite_eq_left (c y.property), restrictSection]
