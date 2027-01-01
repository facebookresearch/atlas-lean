/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.HodgeRealization
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.ContinuousAlternatingMap
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Topology.Sheaves.LocallySurjective
import MathlibExt.AlgebraicGeometry.ManifoldDifferentialForms
import MathlibExt.Analysis.Calculus.DifferentialForm.PoincareLemma
import MathlibExt.Analysis.Complex.SeveralVariables.Analytic

/-!
# The holomorphic Poincaré lemma

Let `X` be a complex scheme with `AnalyticManifold X d` and let `D : HolomorphicDeRhamData X d`.
The normalized unit `D.complexUnit` from the constant sheaf `ℂ` in degree zero to the holomorphic
de Rham complex is a quasi-isomorphism.

## References

* [P. Deligne, *Théorie de Hodge, II* (§2.2)][deligne1971theoriehodgeii] (not read; unverified).
* [C. Peters and J. Steenbrink, *Mixed Hodge Structures*
  (Chapter 2)][peterssteenbrink2008mixedhodge] (not read; unverified).
-/

noncomputable section

namespace WantedExt.AlgebraicGeometry.HodgeRealizationWanted

open MathlibExt.AlgebraicGeometry AnalyticRealization HolomorphicDeRham
open Set TopologicalSpace CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex
open scoped Topology Manifold Interval

variable {d p : ℕ}

/-! ### The radial primitive in coordinates -/

section Radial

open ContinuousAlternatingMap

private abbrev Vec (d : ℕ) := CoordinateSpace d
private abbrev Cov (d p : ℕ) := Vec d [⋀^Fin p]→L[ℂ] ℂ

private def integrand (a : Vec d) (ω : Vec d → Cov d (p + 1)) (q : Vec d × ℂ) : Cov d p :=
  q.2 ^ p • (ω (a + q.2 • (q.1 - a))).curryLeft (q.1 - a)

private lemma smoothIntegrand {a : Vec d} {ω : Vec d → Cov d (p + 1)} {q : Vec d × ℂ}
    (hω : ContDiffAt ℂ 1 ω (a + q.2 • (q.1 - a))) : ContDiffAt ℂ 1 (integrand a ω) q := by
  have hφ : ContDiffAt ℂ 1 (fun q : Vec d × ℂ ↦ a + q.2 • (q.1 - a)) q := by fun_prop
  have hc : IsBoundedLinearMap ℂ (fun W : Cov d (p + 1) ↦ W.curryLeft) :=
    ⟨⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩, 1, one_pos, fun W ↦ by simp⟩
  exact (contDiffAt_snd.pow p).smul ((hc.contDiff.contDiffAt.comp q (hω.comp q hφ)).clm_apply
    (contDiffAt_fst.sub contDiffAt_const))

private def radial (a : Vec d) (ω : Vec d → Cov d (p + 1)) (x : Vec d) : Cov d p :=
  ∫ t in (0 : ℝ)..1, integrand a ω (x, t)

private lemma differentiableRadial {a : Vec d} {U : Set (Vec d)}
    {ω : Vec d → Cov d (p + 1)} (ho : IsOpen U) (hs : StarConvex ℝ a U)
    (hω : ContDiffOn ℂ 1 ω U) : DifferentiableOn ℂ (radial a ω) U := by
  let lift (q : Vec d × ℝ) : Vec d × ℂ := (q.1, q.2)
  have hl : Continuous lift := continuous_fst.prodMk (Complex.continuous_ofReal.comp continuous_snd)
  let G := integrand a ω
  have hg (q : Vec d × ℝ) (hq : q ∈ U ×ˢ [[(0 : ℝ), 1]]) : ContDiffAt ℂ 1 G (lift q) := by
    have ht := uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hq.2
    apply smoothIntegrand
    apply hω.contDiffAt ∘ ho.mem_nhds
    change a + (q.2 : ℂ) • (q.1 - a) ∈ U
    rw [Complex.coe_smul]
    exact hs.add_smul_sub_mem hq.1 ht.1 ht.2
  intro x hx
  refine (intervalIntegral.hasFDerivAt_integral_of_continuousOn_fderiv (𝕜 := ℂ)
    (f := fun x t ↦ G (x, t)) (μ := MeasureTheory.volume) (ho.mem_nhds hx) ?_ ?_ ?_
    ).differentiableAt.differentiableWithinAt
  · exact fun q hq ↦ ((hg q hq).continuousAt.comp hl.continuousAt).continuousWithinAt
  · intro t ht y hy
    have hg' : DifferentiableAt ℂ G (y, (t : ℂ)) :=
      (hg (y, t) ⟨hy, ht⟩).differentiableAt one_ne_zero
    exact (hg'.hasFDerivAt.comp y (f := fun u ↦ (u, (t : ℂ)))
      (hasFDerivAt_prodMk_left (𝕜 := ℂ) y (t : ℂ))).differentiableAt.differentiableWithinAt
  · have he (q : Vec d × ℝ) (hq : q ∈ U ×ˢ [[(0 : ℝ), 1]]) :
        fderiv ℂ (fun y ↦ G (y, q.2)) q.1 =
          (fderiv ℂ G (lift q)).comp (ContinuousLinearMap.inl ℂ (Vec d) ℂ) := by
      have hg' : DifferentiableAt ℂ G (q.1, (q.2 : ℂ)) := (hg q hq).differentiableAt one_ne_zero
      exact (hg'.hasFDerivAt.comp q.1 (f := fun u ↦ (u, (q.2 : ℂ)))
        (hasFDerivAt_prodMk_left (𝕜 := ℂ) q.1 (q.2 : ℂ))).fderiv
    apply ContinuousOn.congr _ he
    exact fun q hq ↦ ((((hg q hq).continuousAt_fderiv one_ne_zero).comp hl.continuousAt).clm_comp
      continuousAt_const).continuousWithinAt

private abbrev forgetForm (η : Vec d → Cov d p) (x : Vec d) := (η x).restrictScalars ℝ

private lemma extDeriv_forgetForm {η : Vec d → Cov d p} {x : Vec d}
    (h : DifferentiableAt ℂ η x) :
    extDeriv (forgetForm η) x = (extDeriv η x).restrictScalars ℝ := by
  have hr : DifferentiableAt ℝ (forgetForm η) x :=
    (restrictScalarsLI (𝕜 := ℂ) (E := Vec d) (F := ℂ) (ι := Fin p) ℝ).toContinuousLinearMap
      |>.differentiableAt.comp x (h.restrictScalars ℝ)
  ext v
  rw [coe_restrictScalars, extDeriv_apply hr, extDeriv_apply h]
  apply Finset.sum_congr rfl
  intro i _
  have hd := ((ContinuousAlternatingMap.apply ℂ (Vec d) ℂ (i.removeNth v)).differentiableAt.comp
    x h).fderiv_restrictScalars ℝ
  exact congrArg (((-1 : ℤ) ^ (i : ℕ)) • ·) (DFunLike.congr_fun hd (v i))

private lemma radial_forgetForm {a : Vec d} {U : Set (Vec d)} {ω : Vec d → Cov d (p + 1)}
    (hs : StarConvex ℝ a U) (hω : ContinuousOn ω U) {x : Vec d} (hx : x ∈ U) :
    forgetForm (radial a ω) x = DifferentialForm.radialHomotopy a (forgetForm ω) x := by
  let L := (restrictScalarsLI (𝕜 := ℂ) (E := Vec d) (F := ℂ) (ι := Fin p) ℝ).toContinuousLinearMap
  have hseg : MapsTo (fun t : ℝ ↦ a + t • (x - a)) (Icc 0 1) U :=
    fun _ ht ↦ hs.add_smul_sub_mem hx ht.1 ht.2
  have hc : ContinuousOn (fun t : ℝ ↦ integrand a ω (x, t)) [[0, 1]] := by
    rw [uIcc_of_le zero_le_one]
    have hcurry := (curryLeftLI (𝕜 := ℂ) (E := Vec d) (F := ℂ) (n := p)).continuous
    have hseg' : Continuous (fun t : ℝ ↦ a + t • (x - a)) := by fun_prop
    unfold integrand
    simp only [Complex.coe_smul]
    exact (Complex.continuous_ofReal.pow p).continuousOn.smul
      ((hcurry.comp_continuousOn (hω.comp hseg'.continuousOn hseg)).clm_apply continuousOn_const)
  change L (∫ t in (0 : ℝ)..1, integrand a ω (x, t)) = _
  rw [← L.intervalIntegral_comp_comm hc.intervalIntegrable]
  apply intervalIntegral.integral_congr
  intro t _
  ext v
  simp [integrand, L, forgetForm, ← Complex.ofReal_pow, Complex.coe_smul]

private lemma radial_primitive {a : Vec d} {U : Set (Vec d)} {ω : Vec d → Cov d (p + 1)}
    (ho : IsOpen U) (hs : StarConvex ℝ a U) (hω : ContDiffOn ℂ 1 ω U)
    (hclosed : ∀ y ∈ U, extDeriv ω y = 0) {x : Vec d} (hx : x ∈ U) :
    extDeriv (radial a ω) x = ω x := by
  have hKr := differentiableRadial ho hs hω
  have hr : ContDiffOn ℝ 1 (forgetForm ω) U :=
    (restrictScalarsLI (𝕜 := ℂ) (E := Vec d) (F := ℂ) (ι := Fin (p + 1)) ℝ).toContinuousLinearMap
      |>.contDiff.comp_contDiffOn (hω.restrict_scalars ℝ)
  have h := hs.extDeriv_radialHomotopy_add_radialHomotopy_extDeriv ho hr hx
  have hz : DifferentialForm.radialHomotopy a (extDeriv (forgetForm ω)) x = 0 := by
    rw [DifferentialForm.radialHomotopy, ← intervalIntegral.integral_zero (a := (0 : ℝ)) (b := 1)
      (μ := MeasureTheory.volume) (E := Vec d [⋀^Fin p.succ]→L[ℝ] ℂ)]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have hy := hs.add_smul_sub_mem hx ht.1 ht.2
    dsimp only
    rw [extDeriv_forgetForm ((hω.differentiableOn one_ne_zero).differentiableAt (ho.mem_nhds hy)),
      hclosed _ hy]
    ext v
    simp [ContinuousAlternatingMap.curryLeft_apply_apply]
  have he : forgetForm (radial a ω) =ᶠ[𝓝 x] DifferentialForm.radialHomotopy a (forgetForm ω) := by
    filter_upwards [ho.mem_nhds hx] with y hy
    exact radial_forgetForm hs hω.continuousOn hy
  rw [hz, add_zero, ← he.extDeriv_eq,
    extDeriv_forgetForm (hKr.differentiableAt (ho.mem_nhds hx))] at h
  exact (restrictScalarsLI (𝕜 := ℂ) (ι := Fin (p + 1)) ℝ).injective h

end Radial

/-! ### Passing between chart forms and sheaf sections -/

variable {X : ComplexScheme} [AnalyticManifold X d]

private abbrev M (X : ComplexScheme) := ComplexAnalytification.space X
private abbrev coeffVec (σ : Fin p → Fin d) (i : Fin p) : Vec d := EuclideanSpace.single (σ i) 1

private lemma basis_ext {f g : Cov d p} (h : ∀ σ, f (coeffVec σ) = g (coeffVec σ)) : f = g :=
  ContinuousAlternatingMap.toAlternatingMap_injective <|
    (EuclideanSpace.basisFun (Fin d) ℂ).toBasis.ext_alternating fun σ _ ↦ by
      simpa only [ContinuousAlternatingMap.coe_toAlternatingMap, OrthonormalBasis.coe_toBasis,
        EuclideanSpace.basisFun_apply] using h σ

private def evalBasis (d p : ℕ) : Cov d p →ₗ[ℂ] ((Fin p → Fin d) → ℂ) where
  toFun f σ := f (coeffVec σ)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Evaluation on basis tuples embeds covectors into a finite product. A linear left inverse
is continuous and recovers differentiability of the covector from that of its coefficients. -/
private lemma diff_of_coeff {S : Set (Vec d)} {f : Vec d → Cov d p}
    (h : ∀ σ, DifferentiableOn ℂ (fun z ↦ f z (coeffVec σ)) S) : DifferentiableOn ℂ f S := by
  let L := evalBasis d p
  have hinj : Function.Injective L := fun _ _ he ↦ basis_ext (congrFun he)
  let A := L.leftInverse.toContinuousLinearMap
  have hA (u : Cov d p) : A (L u) = u := LinearMap.leftInverse_apply_of_inj
    (LinearMap.ker_eq_bot.mpr hinj) u
  have hd : DifferentiableOn ℂ (fun z ↦ L (f z)) S := differentiableOn_pi.mpr h
  exact (A.differentiable.comp_differentiableOn hd).congr fun z _ ↦ (hA (f z)).symm

private abbrev chart (a : M X) := extChartAt 𝓘(ℂ, Vec d) a
private abbrev chartedForm {U : Opens (M X)} (f : RoughForm X d U p) (a : M X) :
    Vec d → Cov d p :=
  ManifoldDifferentialForms.chartForm ℂ (Vec d) (M X) f a

private lemma openDomain (U : Opens (M X)) (a : M X) : IsOpen (chartDomain X d U a) :=
  (continuousOn_extChartAt_symm (I := 𝓘(ℂ, Vec d)) a).isOpen_inter_preimage
    (isOpen_extChartAt_target a) U.isOpen

private lemma chartedForm_basis {U : Opens (M X)} (f : RoughForm X d U p) (a : M X)
    (σ : Fin p → Fin d) (z : Vec d) :
    chartedForm f a z (coeffVec σ) = chartCoefficient X d f a σ z := by
  by_cases hz : z ∈ chartDomain X d U a
  · have hz' : z ∈ ManifoldDifferentialForms.chartDomain ℂ (Vec d) (M X) U a := hz
    simp only [chartCoefficient, hz, dite_eq_left, chartedForm,
      ManifoldDifferentialForms.chartForm, hz']
    rfl
  · have hz' : z ∉ ManifoldDifferentialForms.chartDomain ℂ (Vec d) (M X) U a := hz
    simp only [chartCoefficient, hz, chartedForm, ManifoldDifferentialForms.chartForm, hz']
    rfl

private lemma diff_chartedForm {U : Opens (M X)} (f : holomorphicForms X d U p) (a : M X) :
    DifferentiableOn ℂ (chartedForm f.val a) (chartDomain X d U a) :=
  diff_of_coeff fun σ ↦ (f.2 a σ).congr fun z _ ↦ chartedForm_basis _ _ _ z

private lemma chartedForm_d {U : Opens (M X)} (D : HolomorphicDeRhamData X d)
    (s : (D.complex.X (p : ℤ)).obj.obj (op U)) (a : M X) {z : Vec d}
    (hz : z ∈ chartDomain X d U a) :
    chartedForm (D.sections U (p + 1) ((D.complex.d (p : ℤ) (p + 1)).hom.app (op U) s)).1 a z =
      extDeriv (chartedForm (D.sections U p s).1 a) z := by
  have hn := (openDomain U a).mem_nhds hz
  apply basis_ext
  intro σ
  rw [chartedForm_basis, D.exteriorDerivative U p s a σ z hz,
    extDeriv_apply ((diff_chartedForm (D.sections U p s) a).differentiableAt hn)]
  apply Finset.sum_congr rfl
  intro i _
  rw [fderivWithin_of_mem_nhds hn]
  change _ = (-1 : ℤ) ^ (i : ℕ) • fderiv ℂ
    (fun y ↦ chartedForm (D.sections U p s).1 a y (coeffVec (σ ∘ i.succAbove))) z _
  simp only [chartedForm_basis, zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]

private def fromChart {V : Opens (M X)} (a : M X) (η : Vec d → Cov d p) : RoughForm X d V p :=
  fun y ↦ (η (chart (d := d) a y.val)).compContinuousLinearMap
    (mfderiv 𝓘(ℂ, Vec d) 𝓘(ℂ, Vec d) (chart (d := d) a) y.val)

private lemma transitionDeriv (a b : M X) {z : Vec d} (hz : z ∈ (chart (d := d) b).target)
    (hy : (chart (d := d) b).symm z ∈ (chart (d := d) a).source) :
    fderiv ℂ (chart (d := d) a ∘ (chart (d := d) b).symm) z =
      (mfderiv 𝓘(ℂ, Vec d) 𝓘(ℂ, Vec d) (chart (d := d) a) ((chart (d := d) b).symm z)).comp
        (mfderiv 𝓘(ℂ, Vec d) 𝓘(ℂ, Vec d) (chart (d := d) b).symm z) := by
  have hi : MDifferentiableAt 𝓘(ℂ, Vec d) 𝓘(ℂ, Vec d) (chart (d := d) b).symm z := by
    simpa only [modelWithCornersSelf_coe, range_id, mdifferentiableWithinAt_univ] using
      (mdifferentiableWithinAt_extChartAt_symm hz)
  have hm := mfderiv_comp z (mdifferentiableAt_extChartAt (I := 𝓘(ℂ, Vec d)) (x := a)
    (by simpa only [chart, extChartAt_source] using hy)) hi
  rw [mfderiv_eq_fderiv] at hm
  exact hm

private lemma fromChart_holomorphic (a : M X) {V : Opens (M X)}
    (hV : (V : Set (M X)) ⊆ (chart (d := d) a).source) {S : Set (Vec d)} (hS : IsOpen S)
    (hVS : MapsTo (chart (d := d) a) V S) {η : Vec d → Cov d p} (hη : DifferentiableOn ℂ η S) :
    IsHolomorphicForm X d (fromChart (V := V) a η) := by
  intro b σ
  let T := chart (d := d) a ∘ (chart (d := d) b).symm
  have ht {z : Vec d} (hz : z ∈ chartDomain X d V b) : ContDiffAt ℂ 2 T z := by
    have hmem : z ∈ ((chart (d := d) b).symm ≫ chart (d := d) a).source := ⟨hz.1, hV hz.2⟩
    simpa only [modelWithCornersSelf_coe, range_id, contDiffWithinAt_univ] using
      (contDiffWithinAt_ext_coord_change (n := 2) a b hmem)
  apply DifferentiableOn.congr (f := fun z ↦ η (T z) (fun i ↦ fderiv ℂ T z (coeffVec σ i)))
  · intro z hz
    have htz := ht hz
    refine ((hη.differentiableAt (hS.mem_nhds (hVS hz.2))).comp z
      (htz.differentiableAt (by decide))).continuousAlternatingMap_apply ?_
      |>.differentiableWithinAt
    intro i
    exact (htz.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
      |>.clm_apply (differentiableAt_const _)
  · intro z hz
    rw [chartCoefficient, dite_eq_left hz]
    rw [show fderiv ℂ T z = _ from transitionDeriv a b hz.1 (hV hz.2)]
    rfl

private lemma chartedForm_apply {V : Opens (M X)} (f : RoughForm X d V p) (a : M X) {z : Vec d}
    (hz : z ∈ chartDomain X d V a) (v : Fin p → Vec d) : chartedForm f a z v =
      f ⟨(chart (d := d) a).symm z, hz.2⟩ (fun i ↦ mfderiv 𝓘(ℂ, Vec d) 𝓘(ℂ, Vec d)
        (chart (d := d) a).symm z (v i)) := by
  have hz' : z ∈ ManifoldDifferentialForms.chartDomain ℂ (Vec d) (M X) V a := hz
  simp only [chartedForm, ManifoldDifferentialForms.chartForm, hz', dite_eq_left]
  rfl

private lemma chartedForm_fromChart {V : Opens (M X)} (a : M X) (η : Vec d → Cov d p) {z : Vec d}
    (hz : z ∈ chartDomain X d V a) : chartedForm (fromChart (V := V) a η) a z = η z := by
  have hcomp := mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm (I := 𝓘(ℂ, Vec d)) hz.1
  simp only [modelWithCornersSelf_coe, range_id, mfderivWithin_univ] at hcomp
  ext v
  rw [chartedForm_apply _ _ hz]
  let e := chart (d := d) a
  exact (congrArg (η (e (e.symm z))) (funext fun i ↦ DFunLike.congr_fun hcomp (v i))).trans
    (congrArg (fun w ↦ η w v) (e.right_inv hz.1))

private lemma chartedForm_injective {V : Opens (M X)} {a : M X} {f g : RoughForm X d V p}
    (hV : (V : Set (M X)) ⊆ (chart (d := d) a).source)
    (h : EqOn (chartedForm f a) (chartedForm g a) (chartDomain X d V a)) : f = g := by
  funext x
  let e := chart (d := d) a
  have hx := hV x.2
  have he : e.symm (e x.1) = x.1 := e.left_inv hx
  have hz : e x.1 ∈ chartDomain X d V a := by
    refine ⟨e.map_source hx, ?_⟩
    change e.symm (e x.1) ∈ V
    rw [he]
    exact x.2
  have hcomp := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' (I := 𝓘(ℂ, Vec d)) hx
  simp only [modelWithCornersSelf_coe, range_id, mfderivWithin_univ] at hcomp
  ext v
  let u : Fin p → Vec d := fun i ↦ mfderiv 𝓘(ℂ, Vec d) 𝓘(ℂ, Vec d) e x.1 (v i)
  have hv := (chartedForm_apply f a hz u).symm.trans ((DFunLike.congr_fun (h hz) u).trans
    (chartedForm_apply g a hz u))
  let y : V := ⟨e.symm (e x.1), hz.2⟩
  let w : Fin p → Vec d := fun i ↦ mfderiv 𝓘(ℂ, Vec d) 𝓘(ℂ, Vec d) e.symm (e x.1) (u i)
  have hw : w = v := funext fun i ↦ DFunLike.congr_fun hcomp (v i)
  have hy : y = x := Subtype.ext he
  change (show V → Cov d p from f) y w = (show V → Cov d p from g) y w at hv
  rwa [hw, hy] at hv

private lemma exists_chartBall (U : Opens (M X)) (a : M X) (ha : a ∈ U) :
    ∃ r : ℝ, 0 < r ∧ Metric.ball (chart (d := d) a a) r ⊆ chartDomain X d U a ∧
      ∃ V : Opens (M X), V ≤ U ∧ a ∈ V ∧ (V : Set (M X)) ⊆ (chart (d := d) a).source ∧
        MapsTo (chart (d := d) a) V (Metric.ball (chart (d := d) a a) r) := by
  let e := chart (d := d) a
  have ha' : e a ∈ chartDomain X d U a := by
    refine ⟨e.map_source (mem_extChartAt_source a), ?_⟩
    change e.symm (e a) ∈ U
    simpa only [e, chart, extChartAt_to_inv] using ha
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.mp ((openDomain U a).mem_nhds ha')
  let B : Opens (M X) := ⟨e.source ∩ e ⁻¹' Metric.ball (e a) r,
    (continuousOn_extChartAt a).isOpen_inter_preimage
      (isOpen_extChartAt_source a) Metric.isOpen_ball⟩
  exact ⟨r, hr, hrU, U ⊓ B, inf_le_left, ⟨ha, mem_extChartAt_source a,
      show e a ∈ Metric.ball (e a) r from Metric.mem_ball_self hr⟩,
    fun _ h ↦ h.2.1, fun _ h ↦ h.2.2⟩

private lemma chartedForm_restrict (D : HolomorphicDeRhamData X d) {U V : Opens (M X)} (h : V ≤ U)
    (s : (D.complex.X (p : ℤ)).obj.obj (op U)) (a : M X) {z : Vec d}
    (hz : z ∈ chartDomain X d V a) :
    chartedForm (D.sections V p ((D.complex.X (p : ℤ)).obj.map (homOfLE h).op s)).1 a z =
      chartedForm (D.sections U p s).1 a z := by
  have hz' : z ∈ chartDomain X d U a := ⟨hz.1, h hz.2⟩
  ext v
  exact (chartedForm_apply _ a hz v).trans ((DFunLike.congr_fun (D.restriction U V h p s
    ⟨(chart (d := d) a).symm z, hz.2⟩) _).trans (chartedForm_apply _ a hz' v).symm)

/-! ### Local exactness on chart balls -/

private lemma closedChart (D : HolomorphicDeRhamData X d) (U : Opens (M X))
    (s : (D.complex.X (p : ℤ)).obj.obj (op U))
    (hs : (D.complex.d (p : ℤ) (p + 1)).hom.app (op U) s = 0) (a : M X) {z : Vec d}
    (hz : z ∈ chartDomain X d U a) : extDeriv (chartedForm (D.sections U p s).1 a) z = 0 := by
  rw [← chartedForm_d D s a hz, hs, map_zero]
  ext v
  exact (chartedForm_apply _ a hz v).trans rfl

private lemma localPrimitive (D : HolomorphicDeRhamData X d) (U : Opens (M X))
    (s : (D.complex.X ((p : ℤ) + 1)).obj.obj (op U))
    (hs : (D.complex.d ((p : ℤ) + 1) ((p : ℤ) + 1 + 1)).hom.app (op U) s = 0)
    (a : M X) (ha : a ∈ U) :
    ∃ (V : Opens (M X)) (h : V ≤ U), a ∈ V ∧ ∃ t : (D.complex.X (p : ℤ)).obj.obj (op V),
      (D.complex.d (p : ℤ) (p + 1)).hom.app (op V) t =
        (D.complex.X ((p : ℤ) + 1)).obj.map (homOfLE h).op s := by
  obtain ⟨r, hr, hB, V, hVU, haV, hVs, hVB⟩ := exists_chartBall (d := d) U a ha
  let e := chart (d := d) a
  let B := Metric.ball (e a) r
  let F := chartedForm (D.sections U (p + 1) s).1 a
  have hF : ContDiffOn ℂ 1 F B :=
    MathlibExt.SeveralComplexVariables.contDiffOn_of_differentiableOn_of_isOpen
      Metric.isOpen_ball ((diff_chartedForm _ _).mono hB)
  have hstar : StarConvex ℝ (e a) B := (convex_ball _ _).starConvex (Metric.mem_ball_self hr)
  let η := radial (e a) F
  let β : holomorphicForms X d V p := ⟨fromChart a η,
    fromChart_holomorphic a hVs Metric.isOpen_ball hVB
    (differentiableRadial Metric.isOpen_ball hstar hF)⟩
  let t := (D.sections V p).symm β
  refine ⟨V, hVU, haV, t, (D.sections V (p + 1)).injective (Subtype.ext ?_)⟩
  apply chartedForm_injective hVs
  intro z hz
  have hez : e (e.symm z) = z := e.right_inv hz.1
  have hzB : z ∈ B := hez ▸ hVB hz.2
  have heq : chartedForm (D.sections V p t).1 a =ᶠ[𝓝 z] η := by
    filter_upwards [(openDomain V a).mem_nhds hz] with w hw
    rw [show D.sections V p t = β from (D.sections V p).apply_symm_apply β]
    exact chartedForm_fromChart a η hw
  exact (chartedForm_d D t a hz).trans <| heq.extDeriv_eq.trans <|
    (radial_primitive Metric.isOpen_ball hstar hF
      (fun _ hy ↦ closedChart (p := p + 1) D U s hs a (hB hy)) hzB).trans
      (chartedForm_restrict (p := p + 1) D hVU s a hz).symm

private lemma value0 {U : Opens (M X)} (α : RoughForm X d U 0) {a : M X} {z : Vec d}
    (hz : z ∈ chartDomain X d U a) : chartedForm α a z 0 = α ⟨(chart (d := d) a).symm z, hz.2⟩ 0 :=
  (chartedForm_apply α a hz 0).trans (congrArg _ (Subsingleton.elim _ _))

private lemma localConstant (D : HolomorphicDeRhamData X d) (U : Opens (M X))
    (s : (D.complex.X 0).obj.obj (op U)) (hs : (D.complex.d 0 1).hom.app (op U) s = 0)
    (a : M X) (ha : a ∈ U) : ∃ (V : Opens (M X)) (h : V ≤ U), a ∈ V ∧ ∃ c : ℂ,
      ∀ x : V, (D.sections U 0 s).1 ⟨x.val, h x.2⟩ 0 = c := by
  obtain ⟨r, hr, hB, V, hVU, haV, hVs, hVB⟩ := exists_chartBall (d := d) U a ha
  let e := chart (d := d) a
  let B := Metric.ball (e a) r
  let F := chartedForm (D.sections U 0 s).1 a
  let f := fun z : Vec d ↦ F z 0
  have hF : DifferentiableOn ℂ F B := (diff_chartedForm _ _).mono hB
  have hf : DifferentiableOn ℂ f B :=
    (ContinuousAlternatingMap.apply ℂ (Vec d) ℂ (0 : Fin 0 → Vec d)).differentiable
      |>.comp_differentiableOn hF
  have hc (z : Vec d) (hz : z ∈ B) : fderivWithin ℂ f B z = 0 := by
    rw [fderivWithin_of_mem_nhds (Metric.isOpen_ball.mem_nhds hz)]
    ext v
    have hdz : extDeriv F z = 0 := closedChart (p := 0) D U s hs a (hB hz)
    have hdF := hF.differentiableAt (Metric.isOpen_ball.mem_nhds hz)
    have hh := DFunLike.congr_fun hdz (fun _ ↦ v)
    rw [extDeriv_apply hdF, Fin.sum_univ_one] at hh
    have hempty : (0 : Fin 1).removeNth (fun _ ↦ v) = (0 : Fin 0 → Vec d) := Subsingleton.elim _ _
    simpa [f, hempty] using hh
  refine ⟨V, hVU, haV, f (e a), fun x ↦ ?_⟩
  have hz : e x.val ∈ chartDomain X d U a := hB (hVB x.2)
  let y : U := ⟨e.symm (e x.val), hz.2⟩
  have hy : y = ⟨x.val, hVU x.2⟩ := Subtype.ext (e.left_inv (hVs x.2))
  have hv : f (e x.val) = (D.sections U 0 s).1 y 0 := value0 _ hz
  rw [hy] at hv
  exact hv.symm.trans <| (convex_ball _ _).is_const_of_fderivWithin_eq_zero hf hc
    (hVB x.2) (Metric.mem_ball_self hr)

/-! ### Cohomology of the sheaf complex -/

private lemma injectiveSections {Z : TopCat.{0}} {A B : TopCat.Sheaf (ModuleCat.{0} ℂ) Z}
    (i : A ⟶ B) [Mono i] (U : Opens Z) : Function.Injective (i.hom.app (op U)) :=
  (ModuleCat.mono_iff_injective _).mp
    ((sheafToPresheaf _ _ ⋙ (evaluation _ _).obj (op U)).map_mono i)

private lemma closedCycle {Z : TopCat.{0}} (S : ShortComplex (TopCat.Sheaf (ModuleCat.{0} ℂ) Z))
    (U : Opens Z) (t : S.cycles.obj.obj (op U)) :
    S.g.hom.app (op U) (S.iCycles.hom.app (op U) t) = 0 :=
  congrArg (fun j : S.cycles ⟶ S.X₃ ↦ j.hom.app (op U) t) S.iCycles_g

private lemma exactPositive (D : HolomorphicDeRhamData X d) (p : ℕ) :
    D.complex.ExactAt ((p : ℤ) + 1) := by
  let S := D.complex.sc' (p : ℤ) (p + 1) (p + 1 + 1)
  apply (D.complex.exactAt_iff' (p : ℤ) (p + 1) (p + 1 + 1) (by simp) (by simp)).mpr
  apply S.exact_iff_epi_toCycles.mpr
  apply (TopCat.Sheaf.isLocallySurjective_iff_epi _).mp
  apply (TopCat.Presheaf.isLocallySurjective_iff _).mpr
  intro U t a ha
  let s := S.iCycles.hom.app (op U) t
  obtain ⟨V, hV, haV, b, hb⟩ := localPrimitive (p := p) D U s (closedCycle S U t) a ha
  refine ⟨V, hV, ⟨b, injectiveSections S.iCycles V ?_⟩, haV⟩
  have h₁ := congrArg (fun j : S.X₁ ⟶ S.X₂ ↦ j.hom.app (op V) b) S.toCycles_i
  exact h₁.trans (hb.trans (S.iCycles.hom.naturality_apply (homOfLE hV).op t).symm)

private abbrev constants (X : ComplexScheme) :=
  (Functor.const (Opens (M X))ᵒᵖ).obj (ModuleCat.of.{0} ℂ ℂ)
private abbrev J (X : ComplexScheme) := Opens.grothendieckTopology (M X)

private lemma constantValue (D : HolomorphicDeRhamData X d)
    (g : constants X ⟶ (D.complex.X 0).obj)
    (hg : ∀ x : (⊤ : Opens (M X)), (D.sections ⊤ 0 (g.app (op ⊤) (1 : ℂ))).1 x 0 = 1)
    (U : Opens (M X)) (c : ℂ) (x : U) : (D.sections U 0 (g.app (op U) c)).1 x 0 = c := by
  let i : U ⟶ (⊤ : Opens (M X)) := homOfLE le_top
  have hres : g.app (op U) (1 : ℂ) = (D.complex.X 0).obj.map i.op (g.app (op ⊤) (1 : ℂ)) :=
    g.naturality_apply i.op (1 : ℂ)
  have h1 : (D.sections U 0 (g.app (op U) (1 : ℂ))).1 x 0 = 1 := by
    rw [hres]
    exact (DFunLike.congr_fun (D.restriction ⊤ U le_top 0 (g.app (op ⊤) (1 : ℂ)) x) 0).trans (hg _)
  have hc : g.app (op U) c = c • g.app (op U) (1 : ℂ) := by
    simpa only [smul_eq_mul, mul_one] using (g.app (op U)).hom.map_smul c (1 : ℂ)
  rw [hc, map_smul]
  change c * ((D.sections U 0 (g.app (op U) (1 : ℂ))).1 x 0) = c
  rw [h1, mul_one]

private abbrev Szero (D : HolomorphicDeRhamData X d) := D.complex.sc' (-1) 0 1

/-- Check local bijectivity before sheafifying the constant presheaf. -/
private lemma isoConstants (D : HolomorphicDeRhamData X d)
    (q : ((constantSheaf (J X) (ModuleCat.{0} ℂ)).obj (ModuleCat.of ℂ ℂ)) ⟶ (Szero D).cycles)
    (hg : ∀ x : (⊤ : Opens (M X)), (D.sections ⊤ 0
      (((toSheafify (J X) (constants X) ≫ q.hom) ≫ (Szero D).iCycles.hom).app
        (op ⊤) (1 : ℂ))).1 x 0 = 1) :
    IsIso q := by
  let u := toSheafify (J X) (constants X)
  let k := u ≫ q.hom
  let S := Szero D
  let g := k ≫ S.iCycles.hom
  have val := constantValue D g hg
  apply (Sheaf.isLocallyBijective_iff_isIso q).mp
  constructor
  · apply (Presheaf.comp_isLocallyInjective_iff (J X) u q.hom).mp
    constructor
    intro U c b he a ha
    refine ⟨U.unop, 𝟙 _, ?_, ha⟩
    change c = b
    have hh := congrArg (fun y ↦ (D.sections U.unop 0 (S.iCycles.hom.app U y)).1 ⟨a, ha⟩ 0) he
    exact (val U.unop c ⟨a, ha⟩).symm.trans (hh.trans (val U.unop b ⟨a, ha⟩))
  · apply (Presheaf.comp_isLocallySurjective_iff (J X) u q.hom).mp
    apply (TopCat.Presheaf.isLocallySurjective_iff k).mpr
    intro U t a ha
    let s := S.iCycles.hom.app (op U) t
    obtain ⟨V, h, haV, c, hc⟩ := localConstant D U s (closedCycle S U t) a ha
    refine ⟨V, h, ⟨c, injectiveSections S.iCycles V ?_⟩, haV⟩
    refine Eq.trans ?_ (S.iCycles.hom.naturality_apply (homOfLE h).op t).symm
    apply (D.sections V 0).injective
    apply Subtype.ext
    funext x
    ext v
    have hv : v = 0 := Subsingleton.elim _ _
    subst v
    exact (val V c x).trans <| (hc x).symm.trans <|
      (DFunLike.congr_fun (D.restriction U V h 0 s x) 0).symm

private lemma quasiIso_zero (D : HolomorphicDeRhamData X d) : QuasiIsoAt D.complexUnit 0 := by
  let C := complexUnitComplex X
  let S := Szero D
  have hCm : IsZero (C.X (-1)) := isZero_single_obj_X _ _ _ _ (by decide)
  have hCp : IsZero (C.X 1) := isZero_single_obj_X _ _ _ _ (by decide)
  have hf : C.d (-1) 0 = 0 := hCm.eq_of_src _ _
  have hg : C.d 0 1 = 0 := hCp.eq_of_tgt _ _
  have hD : D.complex.d (-1) 0 = 0 := (D.negative _ (by decide)).eq_of_src _ _
  have hu : D.complexUnit.f 0 ≫ S.g = 0 := by
    exact (D.complexUnit.comm 0 1).trans (by rw [show (complexUnitComplex X).d 0 1 = 0 from hg,
      zero_comp])
  let lift := S.liftCycles (D.complexUnit.f 0) hu
  let e : C.X 0 ≅ (constantSheaf (J X) (ModuleCat.{0} ℂ)).obj (ModuleCat.of ℂ ℂ) :=
    singleObjXSelf (c := ComplexShape.up ℤ) 0 _
  rw [quasiIsoAt_iff' D.complexUnit (-1) 0 1 (by simp) (by simp)]
  apply (ShortComplex.quasiIso_iff_isIso_liftCycles _ hf hg hD).mpr
  apply (isIso_comp_left_iff e.inv lift).mp
  apply isoConstants D
  intro x
  have hw : (e.inv ≫ lift) ≫ S.iCycles = e.inv ≫ D.complexUnit.f 0 := by
    exact (Category.assoc e.inv lift S.iCycles).trans
      (congrArg (e.inv ≫ ·) (S.liftCycles_i (D.complexUnit.f 0) hu))
  let value (m : (constantSheaf (J X) (ModuleCat.{0} ℂ)).obj (ModuleCat.of ℂ ℂ) ⟶
      D.complex.X 0) :=
    (D.sections ⊤ 0 (m.hom.app (op ⊤)
      ((toSheafify (J X) (constants X)).app (op ⊤) (1 : ℂ)))).1 x 0
  exact (congrArg value hw).trans (D.complex_unit_normalization x)

/-- The actual holomorphic de Rham unit is a quasi-isomorphism. Its degree
zero map is fixed by the constant global function `1`; its higher arrows
are the coordinate exterior derivative. -/
public theorem holomorphic_poincare
    (X : AnalyticRealization.ComplexScheme) (d : ℕ) [AnalyticManifold X d]
    (D : HolomorphicDeRhamData X d) : QuasiIso D.complexUnit := by
  constructor
  intro j
  rcases lt_trichotomy j 0 with hj | rfl | hj
  · exact (quasiIsoAt_iff_exactAt _ _ (exactAt_single_obj _ _ _ _ hj.ne)).mpr
      (ExactAt.of_isZero (D.negative _ hj))
  · exact quasiIso_zero D
  · obtain ⟨p, rfl⟩ : ∃ p : ℕ, j = (p : ℤ) + 1 := ⟨(j - 1).toNat, by omega⟩
    exact (quasiIsoAt_iff_exactAt _ _ (exactAt_single_obj _ _ _ _ hj.ne')).mpr (exactPositive D p)

end WantedExt.AlgebraicGeometry.HodgeRealizationWanted
