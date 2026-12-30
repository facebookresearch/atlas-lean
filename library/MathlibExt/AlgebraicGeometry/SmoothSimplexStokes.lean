/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.ParameterSimplexBoundaryIntegral
import Mathlib.Analysis.Analytic.CPolynomial
import Mathlib.Analysis.Calculus.FDeriv.ContinuousAlternatingMap
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Stokes' formula for smooth singular simplices

On a smooth real manifold with `ExteriorTheory` and `SmoothSingularSource`,
integrating the exterior derivative of a global smooth real `p`-form over
a smooth singular `(p+1)`-simplex gives the alternating sum of the face integrals.

First compute the orientation of the slanted face by subtracting the first
coordinate vector from the others in an alternating form. Then sum the
coordinate integrals. In a chart centered at the image of each parameter,
ordinary pullback naturality identifies the integrand with the pullback of
the manifold exterior derivative.

For the classical Stokes formula on smooth singular simplices, see John M. Lee,
*Introduction to Smooth Manifolds*, 2nd ed., Springer, 2013, Chapter 18 (not read; unverified).
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.SmoothManifoldSingularModels

open CategoryTheory TopologicalSpace MeasureTheory Set Filter
open KahlerClassGeometry ManifoldDifferentialForms
open scoped Manifold ContDiff Simplicial Topology

variable {p : ℕ}

local notation "E" => SimplexCoordinates
local notation "D" => standardParameterDomain
local notation "e" => fun i => EuclideanSpace.single i (1 : ℝ)

private theorem upper_orientation (β : E (p + 1) [⋀^Fin p]→L[ℝ] ℝ) :
    (∑ i : Fin (p + 1), (-1 : ℤ) ^ i.val • β (i.removeNth e)) =
      β (fun j => faceLinear 0 (EuclideanSpace.single j 1)) := by
  let v : Fin (p + 1) → E (p + 1) := e
  let w (s : Finset (Fin (p + 1))) (i : Fin (p + 1)) :=
    if i ∈ s then v i - v 0 else v i
  let L : E (p + 1) →L[ℝ] ℝ := ∑ j, EuclideanSpace.proj j
  have hv (i) : L (v i) = 1 := by
    simp [L, v, sum_apply, EuclideanSpace.single, PiLp.single_apply]
  let A := ContinuousAlternatingMap.alternatizeUncurryFin (L.smulRight β)
  have invariant (s : Finset (Fin (p + 1))) (hs : 0 ∉ s) : A (w s) = A v := by
    induction s using Finset.induction_on with
    | empty => simp [w]
    | @insert i s hi ih =>
      simp only [Finset.mem_insert, not_or] at hs
      obtain ⟨h0, hs⟩ := hs
      have hw : w (insert i s) = Function.update (w s) i (w s i - w s 0) := by
        funext j
        by_cases h : j = i
        · subst j
          simp [w, hi, hs]
        · simp [w, h]
      have hz : A (Function.update (w s) i (w s 0)) = 0 :=
        A.toAlternatingMap.map_update_self (w s) (Ne.symm h0)
      rw [hw, A.map_update_sub, Function.update_eq_self, hz, sub_zero, ih hs]
  let s := (Finset.univ : Finset (Fin (p + 1))).erase 0
  have h0 : w s 0 = v 0 := by simp [s, w]
  have hsucc (j : Fin p) : w s j.succ = v j.succ - v 0 := by simp [w, s]
  calc
    _ = A v := by
      simp only [A, ContinuousAlternatingMap.alternatizeUncurryFin_apply,
        ContinuousLinearMap.smulRight_apply, hv, one_smul]
      rfl
    _ = A (w s) := (invariant s (Finset.notMem_erase _ _)).symm
    _ = _ := by
      rw [ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_succ]
      suffices β ((0 : Fin (p + 1)).removeNth (w s)) =
          β (fun j => faceLinear 0 (EuclideanSpace.single j 1)) by
        simpa [h0, hsucc, hv] using this
      congr 1
      funext j
      change w s j.succ = _
      rw [hsucc, faceLinear_zero_single]

/-- Stokes' formula in tail coordinates for a real `p`-form on the ambient space of a
`(p+1)`-simplex. The form must be differentiable and its evaluations on constant tuples
must be continuously differentiable at every point of the closed simplex. The orientation
is the coordinate order and the faces have the alternating simplicial signs. -/
theorem integral_extDeriv_parameter (β : E (p + 1) → E (p + 1) [⋀^Fin p]→L[ℝ] ℝ)
    (hβ : ∀ x ∈ D (p + 1), DifferentiableAt ℝ β x)
    (hc : ∀ v : Fin p → E (p + 1), ∀ x ∈ D (p + 1), ContDiffAt ℝ 1 (fun y => β y v) x) :
    (∫ x in D (p + 1), extDeriv β x e) =
      ∑ i : Fin (p + 2), (-1 : ℤ) ^ i.val •
        ∫ y in D p, β (parameterFace i y) (faceLinear i ∘ e) := by
  let v : Fin (p + 1) → E (p + 1) := e
  let g (i : Fin (p + 1)) := fun x => β x (i.removeNth v)
  let a (i : Fin (p + 1)) := fun x => fderiv ℝ (g i) x (v i)
  let b (i : Fin (p + 1)) := fun y => g i (parameterFace 0 y)
  let sign := fun i : Fin (p + 1) => (-1 : ℤ) ^ i.val
  have ha (i) : ContinuousOn (a i) (D (p + 1)) := by
    intro x hx
    exact (((hc _ x hx).continuousAt_fderiv one_ne_zero).clm_apply
      continuousAt_const).continuousWithinAt
  have hb (i) : ContinuousOn (b i) (D p) := by
    intro y hy
    exact ((hc (i.removeNth v) _ (parameterFace_mem 0 hy)).continuousAt.comp
      (hasFDerivAt_parameterFace 0 y).continuousAt).continuousWithinAt
  have pull {q : ℕ} (c : ℤ) (f : E q → ℝ) :
      (∫ x in D q, c • f x) = c • ∫ x in D q, f x := by
    simp only [zsmul_eq_mul, integral_const_mul]
  have hu : (∑ i, sign i • ∫ y in D p, b i y) =
      ∫ y in D p, β (parameterFace 0 y) (faceLinear 0 ∘ e) := by
    have hsum := integral_finsetSum (μ := volume.restrict (D p)) Finset.univ
      (f := fun i y => sign i • b i y) (fun i _ =>
        ((hb i).const_smul (sign i)).integrableOn_compact (isCompact_standardParameterDomain _))
    simp only [pull] at hsum
    rw [← hsum]
    exact integral_congr_ae (Filter.Eventually.of_forall fun y => upper_orientation (β _))
  have hd : (∫ x in D (p + 1), extDeriv β x e) =
      ∑ i, sign i • ∫ x in D (p + 1), a i x := by
    have hsum := integral_finsetSum (μ := volume.restrict (D (p + 1))) Finset.univ
      (f := fun i x => sign i • a i x) (fun i _ =>
        ((ha i).const_smul (sign i)).integrableOn_compact (isCompact_standardParameterDomain _))
    simp only [pull] at hsum
    rw [← hsum]
    exact setIntegral_congr_fun (isCompact_standardParameterDomain _).measurableSet
      (fun x hx => extDeriv_apply (hβ x hx) v)
  rw [hd, Fin.sum_univ_succ (n := p + 1)]
  simp only [Fin.val_zero, pow_zero, one_smul, ← hu]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hv : faceLinear i.succ ∘ (e : Fin p → E p) = i.removeNth v :=
    funext (faceLinear_succ_single i)
  change sign i • (∫ x in D (p + 1), fderiv ℝ (g i) x (EuclideanSpace.single i 1)) = _
  rw [integral_parameter_partial i (g i) (hc _), hv, smul_sub, Fin.val_succ, pow_succ]
  simp only [mul_neg_one, neg_smul, sub_eq_add_neg]
  rfl

section Pullback

variable {n q : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
  [IsManifold 𝓘(ℝ, Coordinates n) ∞ M] {σ : nativeSingularSet (M := M) _⦋q⦌}

local notation "V" => Coordinates n
local notation "𝕀" => 𝓘(ℝ, V)
local notation "χ" => chartAt V (M := M)

private theorem parameterForm_in_chart (s : SmoothSimplexModel (n := n) q σ)
    (α : GlobalForms ℝ V M p) {x : E q} (hx : x ∈ D q) :
    let f := (χ (s.map x)) ∘ s.map
    let form := chartForm ℝ V M α.val (s.map x)
    ContDiffAt ℝ ∞ f x ∧ ContDiffAt ℝ ∞ form (f x) ∧
      s.parameterForm α =ᶠ[𝓝 x] fun y => (form (f y)).compContinuousLinearMap (fderiv ℝ f y) := by
  let a := s.map x
  have ha : s.map x ∈ (χ a).source := mem_chart_source _ _
  have hs := s.smooth.contMDiffAt (s.open_neighborhood.mem_nhds (s.contains hx))
  have hχ := contMDiffOn_chart (I := 𝕀) (n := ∞) (x := a)
  have hdom : chartDomain ℝ V M ⊤ a = (χ a).target := by simp [chartDomain, mfld_simps]
  refine ⟨((hχ.contMDiffAt ((χ a).open_source.mem_nhds ha)).comp x hs).contDiffAt,
    (α.property a).contDiffAt ?_, ?_⟩
  · rw [hdom]
    exact (χ a).open_target.mem_nhds ((χ a).map_source ha)
  filter_upwards [s.open_neighborhood.mem_nhds (s.contains hx),
    hs.continuousAt.preimage_mem_nhds ((χ a).open_source.mem_nhds ha)] with y hy hy'
  have hya : s.map y ∈ (χ a).source := hy'
  have hyt : (χ a) (s.map y) ∈ chartDomain ℝ V M ⊤ a := hdom.symm ▸ (χ a).map_source hya
  have hd : fderiv ℝ ((χ a) ∘ s.map) y =
      mfderiv 𝕀 𝕀 (χ a) (s.map y) ∘L mfderiv 𝓘(ℝ, E q) 𝕀 s.map y := by
    have h₁ := (hχ.contMDiffAt ((χ a).open_source.mem_nhds hya)).mdifferentiableAt (by simp)
    have h₂ := (s.smooth.contMDiffAt (s.open_neighborhood.mem_nhds hy)).mdifferentiableAt (by simp)
    have h := mfderiv_comp y h₁ h₂
    rw [mfderiv_eq_fderiv] at h
    exact h
  have hinv := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt'
    (I := 𝕀) (x := a) (y := s.map y) (by simpa only [extChartAt_source] using hya)
  rw [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at hinv
  change s.parameterForm α y = (chartForm ℝ V M α.val a ((χ a) (s.map y))).compContinuousLinearMap
    (fderiv ℝ ((χ a) ∘ s.map) y)
  rw [hd, chartForm, dite_eq_left hyt]
  ext v
  simp only [SmoothSimplexModel.parameterForm, pullback]
  change α.val ⟨s.map y, trivial⟩ _ = α.val ⟨(χ a).symm (χ a (s.map y)), trivial⟩ _
  rw [(χ a).left_inv hya]
  congr 1
  funext j
  exact (DFunLike.congr_fun hinv (mfderiv 𝓘(ℝ, E q) 𝕀 s.map y (v j))).symm

private theorem parameterForm_differentiableAt (s : SmoothSimplexModel (n := n) q σ)
    (α : GlobalForms ℝ V M p) (x : E q) (hx : x ∈ D q) :
    DifferentiableAt ℝ (s.parameterForm α) x := by
  obtain ⟨hf, hω, he⟩ := parameterForm_in_chart s α hx
  exact (((hω.comp x hf).differentiableAt (by simp)).continuousAlternatingMapCompContinuousLinearMap
    ((hf.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp))).congr_of_eventuallyEq he

private theorem parameterForm_apply_contDiffAt (s : SmoothSimplexModel (n := n) q σ)
    (α : GlobalForms ℝ V M p) (v : Fin p → E q) (x : E q) (hx : x ∈ D q) :
    ContDiffAt ℝ 1 (fun y => s.parameterForm α y v) x := by
  obtain ⟨hf, hω, he⟩ := parameterForm_in_chart s α hx
  let f := (χ (s.map x)) ∘ s.map
  let form := chartForm ℝ V M α.val (s.map x)
  let L : (V [⋀^Fin p]→L[ℝ] ℝ) →L[ℝ] _ := ContinuousAlternatingMap.toContinuousMultilinearMapCLM
    (𝕜 := ℝ) (ι := Fin p) (F := ℝ) ℝ
  have h : ContDiffAt ℝ 1 (fun y => (form (f y), fderiv ℝ f y ∘ v)) x :=
    ((hω.comp x hf).of_le (by simp)).prodMk <| contDiffAt_pi.2 fun i =>
      (hf.fderiv_right (by simp)).clm_apply contDiffAt_const
  refine (L.analyticAt_uncurry_of_multilinear.contDiffAt.comp x h).congr_of_eventuallyEq ?_
  filter_upwards [he] with y hy
  rw [hy]
  rfl

private theorem extDeriv_parameterForm [ExteriorTheory ℝ V M]
    (s : SmoothSimplexModel (n := n) q σ) (α : GlobalForms ℝ V M p)
    {x : E q} (hx : x ∈ D q) :
    extDeriv (s.parameterForm α) x = s.parameterForm (d ℝ V M p α) x := by
  obtain ⟨hf, hω, he⟩ := parameterForm_in_chart s α hx
  rw [he.extDeriv_eq, extDeriv_pullback (hω.differentiableAt (by simp)) hf (by simp)]
  let a := s.map x
  have ha : s.map x ∈ (χ a).source := mem_chart_source _ _
  have hd : chartDomain ℝ V M ⊤ a ∈ 𝓝 (χ a a) := by
    have heq : chartDomain ℝ V M ⊤ a = (χ a).target := by simp [chartDomain, mfld_simps]
    rw [heq]
    exact (χ a).open_target.mem_nhds ((χ a).map_source ha)
  have hχ := (contMDiffOn_chart (I := 𝕀) (n := ∞) (x := a)).contMDiffAt
    ((χ a).open_source.mem_nhds ha)
  have hs := s.smooth.contMDiffAt (s.open_neighborhood.mem_nhds (s.contains hx))
  have h := mfderiv_comp x (hχ.mdifferentiableAt (by simp)) (hs.mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at h
  change fderiv ℝ ((χ a) ∘ s.map) x =
    mfderiv 𝕀 𝕀 (χ a) a ∘L mfderiv 𝓘(ℝ, E q) 𝕀 s.map x at h
  rw [h]
  change _ = ((extDerivWithin (chartForm ℝ V M α.val a) (chartDomain ℝ V M ⊤ a)
    (χ a a)).compContinuousLinearMap (mfderiv 𝕀 𝕀 (χ a) a)).compContinuousLinearMap
      (mfderiv 𝓘(ℝ, E q) 𝕀 s.map x)
  rw [extDerivWithin, fderivWithin_of_mem_nhds hd]
  rfl

end Pullback

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
  [IsManifold 𝓘(ℝ, Coordinates n) ∞ M] [SmoothSingularSource (n := n) (M := M)]

local notation "V" => Coordinates n
local notation "S" => smoothSingularSet (n := n) (M := M)

omit [IsManifold 𝓘(ℝ, Coordinates n) ∞ M] in
/-- For a global smooth real `p`-form and a native smooth `p`-simplex under
`SmoothSingularSource`, the defining integral evaluates the chosen extension’s
parameter form on the ordered coordinate frame. -/
theorem integrateSmoothSimplex_eq (α : GlobalForms ℝ V M p) (σ : S _⦋p⦌) :
    integrateSmoothSimplex (n := n) p α σ =
      ∫ x in D p, (Classical.choice σ.property).parameterForm α x e := by
  let s := Classical.choice σ.property
  refine setIntegral_congr_fun (isCompact_standardParameterDomain p).measurableSet ?_
  intro x hx
  exact congrArg (fun L : E p →L[ℝ] V =>
    α.val ⟨s.map x, trivial⟩ (fun i => L (EuclideanSpace.single i 1)))
    (mfderivWithin_of_isOpen (I := 𝓘(ℝ, E p)) (I' := 𝓘(ℝ, V))
      (f := s.map) s.open_neighborhood (s.contains hx))

omit [SmoothSingularSource (n := n) (M := M)] in
/-- On a smooth real manifold, each global smooth `p`-form pulled back by a smooth simplex
witness has integrable evaluation on any fixed tuple over the closed parameter simplex. -/
theorem SmoothSimplexModel.integrableOn_parameterForm {q : ℕ}
    {σ : nativeSingularSet (M := M) _⦋q⦌} (s : SmoothSimplexModel (n := n) q σ)
    (α : GlobalForms ℝ V M p) (v : Fin p → E q) :
    IntegrableOn (fun x => s.parameterForm α x v) (D q) := by
  apply ContinuousOn.integrableOn_compact (isCompact_standardParameterDomain q)
  exact fun x hx => (parameterForm_apply_contDiffAt s α v x hx).continuousAt.continuousWithinAt

/-- For a smooth real manifold with `ExteriorTheory` and `SmoothSingularSource`, the integral
of the exterior derivative of any global smooth `p`-form over a native smooth `(p+1)`-simplex
is the alternating sum of the integrals over its native faces, starting with sign +1. -/
theorem integrateSmoothSimplex_d [ExteriorTheory ℝ V M] (α : GlobalForms ℝ V M p)
    (σ : S _⦋p + 1⦌) :
    integrateSmoothSimplex (n := n) (p + 1) (d ℝ V M p α) σ =
      ∑ i : Fin (p + 2), (-1 : ℤ) ^ i.val •
        integrateSmoothSimplex (n := n) p α ((S).δ i σ) := by
  let s := Classical.choice σ.property
  rw [integrateSmoothSimplex_eq]
  trans ∫ x in D (p + 1), extDeriv (s.parameterForm α) x e
  · exact setIntegral_congr_fun (isCompact_standardParameterDomain _).measurableSet fun x hx =>
      congrArg (fun β : E (p + 1) [⋀^Fin (p + 1)]→L[ℝ] ℝ => β e)
        (extDeriv_parameterForm s α hx).symm
  rw [integral_extDeriv_parameter _ (parameterForm_differentiableAt s α)
    (parameterForm_apply_contDiffAt s α)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integrateSmoothSimplex_eq]
  congr 1
  refine setIntegral_congr_fun (isCompact_standardParameterDomain p).measurableSet ?_
  intro x hx
  exact congrArg (fun β : E p [⋀^Fin p]→L[ℝ] ℝ => β e)
    (SmoothSimplexModel.parameterForm_face (σ := σ) i s
      (Classical.choice ((S).δ i σ).property) α hx).symm

end MathlibExt.AlgebraicGeometry.SmoothManifoldSingularModels
