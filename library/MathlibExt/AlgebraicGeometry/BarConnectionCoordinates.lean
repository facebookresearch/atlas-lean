/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.HarmonicHolomorphicFrameModels
public import MathlibExt.Analysis.LocalPolarCauchyOperator
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# The unitary connection in fixed coordinates

The native curvature uses a chart centered at the evaluation point. In a fixed chart, the
second derivative terms from changing coordinates cancel in the exterior derivative.
-/

noncomputable section

namespace LocalBar

open MathlibExt.AlgebraicGeometry KahlerClassGeometry SmoothHarmonicBundleGeometry
open ManifoldDifferentialForms Filter Topology Set Complex
open scoped Matrix.Norms.Operator ContDiff Manifold ComplexOrder

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false

variable {n r : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
  [IsManifold 𝓘(ℝ, Coordinates n) ∞ M] [IsManifold 𝓘(ℂ, Coordinates n) ∞ M]
  (B : SmoothComplexBundle n M r) (h : HermitianMetric B) (A : SmoothConnection B)
  (i : Fin B.count)

local notation "E" => Coordinates n
local notation "R" => Matrices r
local notation "φ" => extChartAt 𝓘(ℝ, E)
local notation "Dₘ" => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E)

/-- By `ContinuousLinearEquiv.comp_contDiffAt_iff` for the identity, smoothness at a point
for a matrix-valued map on complex Euclidean space is equivalent for the elementwise and
the row-sum operator norms. -/
public theorem matrix_smooth_iff {g : E → R} {x : E} :
    @ContDiffAt ℝ _ E _ _ R Matrix.normedAddCommGroup Matrix.normedSpace ∞ g x ↔
      ContDiffAt ℝ ∞ g x := by
  exact @ContinuousLinearEquiv.comp_contDiffAt_iff ℝ E R R _ _ _
    Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
    Matrix.normedAddCommGroup Matrix.normedSpace g x ∞ (.refl ℝ R)

omit [IsManifold 𝓘(ℂ, E) ∞ M] in
/-- Openness of the frame domain in a chart by `ContinuousOn.isOpen_inter_preimage`. -/
private theorem domain_open (a : M) : IsOpen (chartDomain ℝ E M (frameOpen B i) a) :=
  (contMDiffOn_extChartAt_symm (n := ∞) (I := 𝓘(ℝ, E)) a).continuousOn.isOpen_inter_preimage
    (isOpen_extChartAt_target a) (B.core.isOpen_baseSet i)

omit [IsManifold 𝓘(ℂ, E) ∞ M] in
/-- Specialize `contMDiffOn_extChartAt_symm` to a point of the open chart target. -/
private theorem inv_smooth (a : M) {z : E} (hz : z ∈ (φ a).target) :
    ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (φ a).symm z :=
  (contMDiffOn_extChartAt_symm a).contMDiffAt ((isOpen_extChartAt_target a).mem_nhds hz)

omit [IsManifold 𝓘(ℂ, E) ∞ M] in
/-- The boundaryless case of `mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt'`
evaluated on a tangent vector. -/
private theorem chart_cancel (a : M) {y : M} (hy : y ∈ (φ a).source) (v : E) :
    Dₘ (φ a).symm (φ a y) (Dₘ (φ a) y v) = v := by
  have h := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' hy
  rw [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at h
  exact DFunLike.congr_fun h v

private theorem complex_linear {X Y : Type} [TopologicalSpace X] [ChartedSpace E X]
    [TopologicalSpace Y] [ChartedSpace E Y] {f : X → Y} {x : X}
    (hr : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) f x)
    (hc : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, E) f x) (u : E) :
    Dₘ f x (I • u) = I • (show E from Dₘ f x u) := by
  have hd := hc.differentiableWithinAt_writtenInExtChartAt
  rw [ModelWithCorners.range_eq_univ, differentiableWithinAt_univ] at hd
  rw [hr.mfderiv_abuse, ModelWithCorners.range_eq_univ, fderivWithin_univ]
  have he := (hd.hasFDerivAt.restrictScalars ℝ).fderiv
  change fderiv ℝ (writtenInExtChartAt 𝓘(ℂ, E) 𝓘(ℂ, E) x f) (extChartAt 𝓘(ℂ, E) x x)
    (I • u) = I • fderiv ℝ (writtenInExtChartAt 𝓘(ℂ, E) 𝓘(ℂ, E) x f)
      (extChartAt 𝓘(ℂ, E) x x) u
  rw [he]
  exact map_smul (fderiv ℂ _ _) I u

omit [IsManifold 𝓘(ℂ, E) ∞ M] in
open scoped Matrix.Norms.Elementwise in
private theorem native_smooth (a : M) (z : E) (hz : z ∈ chartDomain ℝ E M (frameOpen B i) a) :
    ContDiffAt ℝ ∞ (h.matrix i ∘ (φ a).symm) z ∧
    (∀ v, ContDiffAt ℝ ∞ (fun w => chartConnectionMatrix B A.matrix i a w v) z) ∧
    ∀ v, fderiv ℝ (h.matrix i ∘ (φ a).symm) z v =
      matrixDifferential B i (h.matrix i) ((φ a).symm z) (Dₘ (φ a).symm z v) := by
  have hz' : (φ a).symm z ∈ B.core.baseSet i := hz.2
  have hH := (h.smooth i).contMDiffAt ((B.core.isOpen_baseSet i).mem_nhds hz')
  refine ⟨(hH.comp z (inv_smooth a hz.1)).contDiffAt, fun v => ?_, fun v => ?_⟩
  · exact ((A.smooth i a).contDiffAt ((domain_open B i a).mem_nhds hz)).clm_apply
      contDiffAt_const
  · have hd := mfderiv_comp z (hH.mdifferentiableAt (by simp))
      ((inv_smooth a hz.1).mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv] at hd
    rw [matrixDifferential, mfderivWithin_of_isOpen (B.core.isOpen_baseSet i) hz']
    exact DFunLike.congr_fun hd v

omit [IsManifold 𝓘(ℂ, E) ∞ M] in
private theorem smooth_unitary (a : M) : ∃ U : E → E →L[ℝ] R,
    ∀ z ∈ chartDomain ℝ E M (frameOpen B i) a, ContDiffAt ℝ ∞ U z ∧
      ∀ v, U z v = chartOneFormValue B (unitaryPart B h A) i a z v := by
  let H := h.matrix i ∘ (φ a).symm
  let P := chartConnectionMatrix B A.matrix i a
  let T : R →L[ℝ] R := LinearMap.toContinuousLinearMap
    { toFun := Matrix.conjTranspose
      map_add' := Matrix.conjTranspose_add
      map_smul' := fun c m => by simp [Matrix.conjTranspose_smul] }
  let F := fun (z : E) (v : E) => (1 / 2 : ℂ) • (P z v +
    (Ring.inverse (H z) * fderiv ℝ H z v - Ring.inverse (H z) * T (P z v) * H z))
  let U : E → E →L[ℝ] R := fun z => LinearMap.toContinuousLinearMap
    { toFun := F z
      map_add' := by
        intro u v
        simp only [F, map_add, mul_add, add_mul, smul_sub, smul_add]
        abel
      map_smul' := by
        intro c u
        simp only [F, map_smul, RingHom.id_apply, mul_smul_comm, smul_mul_assoc, ← smul_sub,
          ← smul_add, smul_comm (1 / 2 : ℂ) c] }
  refine ⟨U, ?_⟩
  intro z hz
  have hz' : (φ a).symm z ∈ B.core.baseSet i := hz.2
  obtain ⟨hH, hP, he⟩ := native_smooth B h A i a z hz
  have hg : ContDiffAt ℝ ∞ H z := matrix_smooth_iff.mp hH
  constructor
  · rw [← contDiffWithinAt_univ, contDiffWithinAt_clm_apply]
    intro v
    have hp : ContDiffAt ℝ ∞ (fun w => P w v) z := matrix_smooth_iff.mp (hP v)
    have hunit : IsUnit (H z) := (h.positive i _ hz').isUnit
    have hinv : ContDiffAt ℝ ∞ (fun w => Ring.inverse (H w)) z :=
      (show ContDiffAt ℝ ∞ Ring.inverse (H z) from contDiffAt_ringInverse ℝ hunit.unit).comp z hg
    have hd := (hg.fderiv_right (m := ∞) (by simp)).clm_apply (contDiffAt_const (c := v))
    have hm := hp.add ((hinv.mul hd).sub ((hinv.mul (T.contDiff.contDiffAt.comp z hp)).mul hg))
    exact (hm.const_smul (1 / 2 : ℂ)).contDiffWithinAt
  · intro v
    change F z v = _
    unfold F P chartOneFormValue chartConnectionMatrix
    rw [dite_eq_left hz, dite_eq_left hz, show fderiv ℝ H z v = _ from he v,
      unitaryPart, adjointConnection,
      Matrix.nonsing_inv_eq_ringInverse]
    rfl

private theorem complex_inverse (a : M) (z : E) (hz : z ∈ (φ a).target) (u : E) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ a).symm z (I • u) =
    I • (show E from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ a).symm z u) := by
  have hc := (contMDiffOn_extChartAt_symm (I := 𝓘(ℂ, E)) (n := ∞) a).contMDiffAt
    ((isOpen_extChartAt_target (I := 𝓘(ℂ, E)) a).mem_nhds hz)
  exact complex_linear ((inv_smooth a hz).mdifferentiableAt (by simp))
    (hc.mdifferentiableAt (by simp)) u

private theorem alternating_pullback {U V : E → E →L[ℝ] R} {ψ : E → E} {z : E}
    (hu : ContDiffAt ℝ ∞ U z) (hv : ContDiffAt ℝ ∞ V (ψ z)) (hp : ContDiffAt ℝ ∞ ψ z)
    (he : ∀ᶠ w in 𝓝 z, ∀ t, U w t = V (ψ w) (fderiv ℝ ψ w t)) (u v : E) :
    let L := fderiv ℝ ψ z
    fderiv ℝ V (ψ z) (L u) (L v) - fderiv ℝ V (ψ z) (L v) (L u) =
      fderiv ℝ U z u v - fderiv ℝ U z v u := by
  have hd (a b : E) : fderiv ℝ U z a b =
      V (ψ z) (fderiv ℝ (fderiv ℝ ψ) z a b) +
      fderiv ℝ V (ψ z) (fderiv ℝ ψ z a) (fderiv ℝ ψ z b) := by
    have h1 := (hu.differentiableAt (by simp)).hasFDerivAt.clm_apply
      (hasFDerivAt_const (𝕜 := ℝ) b z)
    have h2 := ((hv.differentiableAt (by simp)).hasFDerivAt.comp z
      (hp.differentiableAt (by simp)).hasFDerivAt).clm_apply
        (((hp.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt.clm_apply
          (hasFDerivAt_const (𝕜 := ℝ) b z))
    have h3 := h1.unique (h2.congr_of_eventuallyEq (he.mono fun w hw => hw b))
    simpa using DFunLike.congr_fun h3 a
  dsimp only
  rw [hd u v, hd v u, (hp.isSymmSndFDerivAt (by simp)).eq u v, add_sub_add_left_eq_sub]

omit [IsManifold 𝓘(ℂ, E) ∞ M] in
private theorem exterior_change (a : M) (U : E → E →L[ℝ] R)
    (hu : ∀ z ∈ chartDomain ℝ E M (frameOpen B i) a, ContDiffAt ℝ ∞ U z ∧
      ∀ v, U z v = chartOneFormValue B (unitaryPart B h A) i a z v)
    (z : E) (hz : z ∈ chartDomain ℝ E M (frameOpen B i) a) (u v : E) :
    let L := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ a).symm z
    exteriorOneForm B (unitaryPart B h A) i ((φ a).symm z) (L u) (L v) =
      fderiv ℝ U z u v - fderiv ℝ U z v u := by
  let y := (φ a).symm z
  let ψ : E → E := (φ y) ∘ (φ a).symm
  let L : E →L[ℝ] E := Dₘ (φ a).symm z
  have hy : y ∈ B.core.baseSet i := hz.2
  have hys : y ∈ (φ y).source := mem_extChartAt_source _
  have hdom : ψ z ∈ chartDomain ℝ E M (frameOpen B i) y := by
    refine ⟨mem_extChartAt_target y, ?_⟩
    change (φ y).symm (φ y y) ∈ B.core.baseSet i
    rwa [extChartAt_to_inv]
  have hop := domain_open B i y
  obtain ⟨V, hV⟩ := smooth_unitary B h A i y
  have hp : ContDiffAt ℝ ∞ ψ z :=
    ((contMDiffAt_extChartAt (I := 𝓘(ℝ, E)) (n := ∞) (x := y)).comp z
      (inv_smooth a hz.1)).contDiffAt
  have hd (w : E) (hw : w ∈ (φ a).target) (hw' : (φ a).symm w ∈ (φ y).source) :
      fderiv ℝ ψ w = (Dₘ (φ y) ((φ a).symm w)).comp (Dₘ (φ a).symm w) := by
    have h := mfderiv_comp w
      ((contMDiffAt_extChartAt' (I := 𝓘(ℝ, E)) (n := ∞) (x := y) (x' := (φ a).symm w)
        (by simpa using hw')).mdifferentiableAt (by simp))
      ((inv_smooth a hw).mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv] at h
    exact h
  have hl : fderiv ℝ ψ z = L := by
    rw [hd z hz.1 hys, show Dₘ (φ y) ((φ a).symm z) = _ from
      mfderiv_extChartAt_self (I := 𝓘(ℝ, E)) (x := y)]
    rfl
  have he : ∀ᶠ w in 𝓝 z, ∀ t, U w t = V (ψ w) (fderiv ℝ ψ w t) := by
    filter_upwards [(domain_open B i a).mem_nhds hz,
      (inv_smooth a hz.1).continuousAt.eventually ((isOpen_extChartAt_source y).eventually_mem hys),
      hp.continuousAt.eventually (hop.eventually_mem hdom)] with w hw hw' hψ t
    rw [(hu w hw).2 t, (hV _ hψ).2, hd w hw.1 hw', chartOneFormValue,
      chartOneFormValue, dite_eq_left hw, dite_eq_left hψ]
    change _ = unitaryPart B h A i ((φ y).symm (φ y ((φ a).symm w)))
      (Dₘ (φ y).symm (φ y ((φ a).symm w)) (Dₘ (φ y) ((φ a).symm w) (Dₘ (φ a).symm w t)))
    rw [chart_cancel y hw', (φ y).left_inv hw']
  have hdiff (s t : E) : fderivWithin ℝ
      (fun w => chartOneFormValue B (unitaryPart B h A) i y w s)
      (chartDomain ℝ E M (frameOpen B i) y) (ψ z) t = fderiv ℝ V (ψ z) t s := by
    have heq : (fun w => chartOneFormValue B (unitaryPart B h A) i y w s) =ᶠ[𝓝 (ψ z)]
        (fun w => V w s) := (hop.eventually_mem hdom).mono fun w hw => ((hV _ hw).2 s).symm
    have hd' := ((hV _ hdom).1.differentiableAt (by simp)).hasFDerivAt.clm_apply
      (hasFDerivAt_const (𝕜 := ℝ) s (ψ z))
    rw [fderivWithin_of_isOpen hop hdom, heq.fderiv_eq, hd'.fderiv]
    simp
  have h := alternating_pullback (hu _ hz).1 (hV _ hdom).1 hp he u v
  dsimp only at h ⊢
  rw [hl] at h
  unfold exteriorOneForm
  dsimp only
  rw [mfderiv_extChartAt_self]
  exact (congrArg₂ (· - ·) (hdiff (L v) (L u)) (hdiff (L u) (L v))).trans h

private def projected (U : E → E →L[ℝ] R) (v z : E) : R :=
  (1 / 2 : ℂ) • (U z v + I • U z (I • v))

private theorem projected_deriv {U : E → E →L[ℝ] R} {z : E} (hu : ContDiffAt ℝ ∞ U z)
    (u v : E) : bar (projected U v) u z =
      (1 / 4 : ℂ) • (fderiv ℝ U z u v + I • fderiv ℝ U z (I • u) v +
        I • fderiv ℝ U z u (I • v) - fderiv ℝ U z (I • u) (I • v)) := by
  have hd (w : E) := (hu.differentiableAt (by simp)).hasFDerivAt.clm_apply
    (hasFDerivAt_const (𝕜 := ℝ) w z)
  have h := ((hd v).add ((hd (I • v)).const_smul I)).const_smul (1 / 2 : ℂ)
  have he (t : E) : fderiv ℝ (projected U v) z t = (1 / 2 : ℂ) •
      (fderiv ℝ U z t v + I • fderiv ℝ U z t (I • v)) := by
    unfold projected
    erw [h.fderiv]
    simp
  rw [bar, he, he, smul_comm I (1 / 2 : ℂ), smul_add I, smul_smul I I, I_mul_I,
    neg_one_smul]
  module

private theorem projected_mul (U : E → E →L[ℝ] R) (z u v : E) :
    projected U u z * projected U v z = (1 / 4 : ℂ) •
      (U z u * U z v + I • (U z (I • u) * U z v) + I • (U z u * U z (I • v)) -
        U z (I • u) * U z (I • v)) := by
  unfold projected
  rw [smul_mul_assoc, mul_smul_comm, add_mul, mul_add, mul_add, mul_smul_comm,
    smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul I I, I_mul_I, neg_one_smul]
  module

private theorem projected_flat (hh : IsPluriharmonic B h A) (a : M) (U : E → E →L[ℝ] R)
    (hu : ∀ z ∈ chartDomain ℝ E M (frameOpen B i) a, ContDiffAt ℝ ∞ U z ∧
      ∀ v, U z v = chartOneFormValue B (unitaryPart B h A) i a z v)
    (z : E) (hz : z ∈ chartDomain ℝ E M (frameOpen B i) a) (u v : E) :
    bar (projected U v) u z - bar (projected U u) v z + projected U u z * projected U v z -
      projected U v z * projected U u z = 0 := by
  let L : E →L[ℝ] E := Dₘ (φ a).symm z
  have he (s t : E) : curvatureValue B (unitaryPart B h A) i ((φ a).symm z) (L s) (L t) =
      fderiv ℝ U z s t - fderiv ℝ U z t s + U z s * U z t - U z t * U z s := by
    have hd : ∀ w, U z w = unitaryPart B h A i ((φ a).symm z) (L w) := by
      intro w
      rw [(hu _ hz).2, chartOneFormValue, dite_eq_left hz]
      rfl
    rw [curvatureValue, hd s, hd t]
    erw [exterior_change B h A i a U hu z hz s t]
  have hf := (hh i ((φ a).symm z) hz.2 (L u) (L v)).1
  have hI (w : E) : I • L w = L (I • w) := (complex_inverse a z hz.1 w).symm
  rw [typeZeroTwo, hI, hI, he, he, he, he] at hf
  rw [projected_deriv (hu _ hz).1, projected_deriv (hu _ hz).1, projected_mul, projected_mul,
    ← hf]
  module

/-- In a smooth bundle frame containing `a`, for a Hermitian metric and pluriharmonic
connection on a manifold smooth over both ℝ and ℂ, the extracted bar connection is given
near `a` by the bar part of a real-linear form in the chart at `a`. The chart derivative
commutes with `I`, and the bar coefficients are real smooth and satisfy the flatness equation
near the chart image of `a`. -/
public theorem chart_system (hh : IsPluriharmonic B h A) (a : M) (ha : a ∈ B.core.baseSet i) :
    ∃ (U : E → E →L[ℝ] R) (C : E → E → R),
      (∀ v z, C v z = (1 / 2 : ℂ) • (U z v + I • U z (I • v))) ∧
      (∀ᶠ z in 𝓝 (φ a a), (∀ v, ContDiffAt ℝ ∞ (C v) z) ∧ ∀ v w,
        bar (C w) v z - bar (C v) w z + C v z * C w z - C w z * C v z = 0) ∧
      ∀ᶠ y in 𝓝 a, ∀ u : E,
        let L := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ a) y
        C (L u) (φ a y) = extractedBarConnection B h A i y u ∧
          L (I • u) = I • (show E from L u) := by
  obtain ⟨U, hu⟩ := smooth_unitary B h A i a
  have ha' : φ a a ∈ chartDomain ℝ E M (frameOpen B i) a := by
    refine ⟨mem_extChartAt_target a, ?_⟩
    change (φ a).symm (φ a a) ∈ B.core.baseSet i
    rwa [extChartAt_to_inv]
  have hdom := (domain_open B i a).eventually_mem ha'
  refine ⟨U, projected U, fun _ _ => rfl, ?_, ?_⟩
  · filter_upwards [hdom] with z hz
    refine ⟨fun v => ?_, projected_flat B h A i hh a U hu z hz⟩
    have hd (w : E) := (hu z hz).1.clm_apply (contDiffAt_const (c := w))
    exact ((hd v).add ((hd _).const_smul I)).const_smul (1 / 2 : ℂ)
  · filter_upwards [(isOpen_extChartAt_source (I := 𝓘(ℝ, E)) a).mem_nhds (mem_extChartAt_source a),
      (contMDiffAt_extChartAt (I := 𝓘(ℝ, E)) (n := ∞)).continuousAt.eventually hdom] with y hy hz u
    have hy' : y ∈ (chartAt E a).source := by simpa using hy
    have hI := complex_linear
      ((contMDiffAt_extChartAt' (I := 𝓘(ℝ, E)) (n := ∞) hy').mdifferentiableAt (by simp))
      ((contMDiffAt_extChartAt' (I := 𝓘(ℂ, E)) (n := ∞) hy').mdifferentiableAt (by simp)) u
    refine ⟨?_, hI⟩
    have he (w : E) : U (φ a y) (Dₘ (φ a) y w) = unitaryPart B h A i y w := by
      rw [(hu _ hz).2, chartOneFormValue, dite_eq_left hz, chart_cancel a hy, (φ a).left_inv hy]
    unfold projected
    erw [← hI, he, he]
    rfl

end LocalBar
