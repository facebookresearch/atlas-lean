/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.AnalyticSkyscraper
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth

import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import MathlibExt.AlgebraicGeometry.ComplexPointSeparation
import MathlibExt.Analysis.Complex.SeveralVariables.Analytic
import MathlibExt.Analysis.Complex.SeveralVariables.InjectiveHolomorphic
import MathlibExt.Analysis.Complex.SeveralVariables.LocalDivision

/-!
# Regular parameters generate the ideal of a complex point

Let `X` be a complex scheme that is smooth of relative dimension `d`, with a complex manifold
structure of dimension `d` on its complex points for which regular functions are holomorphic. Near
every complex point there are `d` regular functions vanishing at the point such that every
holomorphic function vanishing at the point is a combination of them with holomorphic coefficients.
-/

public section

namespace MathlibExt.AlgebraicGeometry.AnalyticLocalParameters

open _root_.AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open MathlibExt.AlgebraicGeometry.AnalyticRealization
open MathlibExt.AlgebraicGeometry.AnalyticSkyscraper
open MathlibExt.AlgebraicGeometry.ComplexAnalytification
open MathlibExt.Analysis.Complex.SeveralVariables
open scoped Manifold ContDiff Topology

variable (X : ComplexScheme) (d : ℕ) [AnalyticManifold X d]

/-- The extension by zero of a function on an open subset. -/
private noncomputable def extendZero {U : Opens (space X)} (f : U → ℂ) (p : space X) : ℂ :=
  open scoped Classical in if h : p ∈ U then f ⟨p, h⟩ else 0

private theorem extendZero_of_mem {U : Opens (space X)} (f : U → ℂ) {p : space X} (h : p ∈ U) :
    extendZero X f p = f ⟨p, h⟩ := by
  simp [extendZero, h]

/-- A holomorphic function on an open set is analytic in a chart. -/
private theorem analyticAt_chart {U : Opens (space X)}
    (f : C^∞⟮𝓘(ℂ, CoordinateSpace d), U; 𝓘(ℂ), ℂ⟯) (z : space X) {y : CoordinateSpace d}
    (hy : y ∈ (chartAt (CoordinateSpace d) z).target)
    (hU : (chartAt (CoordinateSpace d) z).symm y ∈ U) :
    AnalyticAt ℂ (fun y ↦ extendZero X f ((chartAt (CoordinateSpace d) z).symm y)) y := by
  -- The function is smooth over the complex numbers near every point of its domain.
  have hsmooth (y : CoordinateSpace d) (hy : y ∈ (chartAt (CoordinateSpace d) z).target)
      (hU : (chartAt (CoordinateSpace d) z).symm y ∈ U) :
      ContDiffAt ℂ ∞ (fun y ↦ extendZero X f ((chartAt (CoordinateSpace d) z).symm y)) y := by
    have h₁ : ContMDiffAt 𝓘(ℂ, CoordinateSpace d) 𝓘(ℂ) ∞ (extendZero X f)
        ((chartAt (CoordinateSpace d) z).symm y) := by
      have h₂ : ContMDiffAt 𝓘(ℂ, CoordinateSpace d) 𝓘(ℂ) ∞
          (fun p : U ↦ extendZero X f p) ⟨(chartAt (CoordinateSpace d) z).symm y, hU⟩ := by
        have h₃ : (fun p : U ↦ extendZero X f p) = f := funext fun p ↦ extendZero_of_mem X f p.2
        rw [h₃]
        exact f.contMDiff _
      exact contMDiffAt_subtype_iff.1 h₂
    have h₄ : ContMDiffAt 𝓘(ℂ, CoordinateSpace d) 𝓘(ℂ, CoordinateSpace d) ∞
        (chartAt (CoordinateSpace d) z).symm y :=
      contMDiffOn_chart_symm.contMDiffAt
        ((chartAt (CoordinateSpace d) z).open_target.mem_nhds hy)
    exact (h₁.comp y h₄).contDiffAt
  have hopen : IsOpen ((chartAt (CoordinateSpace d) z).target ∩
      (chartAt (CoordinateSpace d) z).symm ⁻¹' U) :=
    (chartAt (CoordinateSpace d) z).isOpen_inter_preimage_symm U.2
  refine MathlibExt.SeveralComplexVariables.analyticAt_of_differentiableOn hopen
    (fun y hy ↦ ?_) ⟨hy, hU⟩
  exact ((hsmooth y hy.1 hy.2).differentiableAt (by simp)).differentiableWithinAt

/-- A holomorphic function on an open subset of a chart, as a section of the structure sheaf. -/
private theorem exists_section_of_differentiableOn (z : space X) {B : Set (CoordinateSpace d)}
    (hB : IsOpen B) {k : CoordinateSpace d → ℂ} (hk : DifferentiableOn ℂ k B)
    (N : Opens (space X)) (hN : ∀ p ∈ N, p ∈ (chartAt (CoordinateSpace d) z).source ∧
      chartAt (CoordinateSpace d) z p ∈ B) :
    ∃ K : (holomorphicRingSheaf X d).obj.obj (op N), ∀ (p : space X) (hp : p ∈ N),
      valueAt X d p N hp K = k (chartAt (CoordinateSpace d) z p) := by
  have hsmooth : ContMDiff 𝓘(ℂ, CoordinateSpace d) 𝓘(ℂ) ∞
      (fun p : N ↦ k (chartAt (CoordinateSpace d) z p)) := by
    intro p
    refine (contMDiffAt_subtype_iff (I := 𝓘(ℂ, CoordinateSpace d)) (I' := 𝓘(ℂ)) (U := N)
      (f := fun p ↦ k (chartAt (CoordinateSpace d) z p)) (x := p)).2 ?_
    have h₁ : ContDiffAt ℂ ∞ k (chartAt (CoordinateSpace d) z p) :=
      (MathlibExt.SeveralComplexVariables.contDiffOn_of_differentiableOn_of_isOpen hB hk).contDiffAt
        (hB.mem_nhds (hN p p.2).2)
    have h₂ : ContMDiffOn 𝓘(ℂ, CoordinateSpace d) 𝓘(ℂ, CoordinateSpace d) ∞
        (chartAt (CoordinateSpace d) z) (chartAt (CoordinateSpace d) z).source :=
      contMDiffOn_chart
    exact h₁.contMDiffAt.comp p.1 (h₂.contMDiffAt
      ((chartAt (CoordinateSpace d) z).open_source.mem_nhds (hN p p.2).1))
  exact ⟨(⟨_, hsmooth⟩ : C^∞⟮𝓘(ℂ, CoordinateSpace d), N; 𝓘(ℂ), ℂ⟯),
    fun p hp ↦ valueAt_apply X d p N hp _⟩

variable [RegularFunctions X d]

/-- A regular function, as a holomorphic function on the analytic open set. -/
noncomputable def regular {V : X.left.Opens} (g : Γ(X.left, V)) :
    (holomorphicRingSheaf X d).obj.obj (op (analyticOpen X V)) :=
  RegularFunctions.regularMap.app (op V) g

theorem regular_def {V : X.left.Opens} (g : Γ(X.left, V)) :
    regular X d g = RegularFunctions.regularMap.app (op V) g := by
  exact rfl

theorem valueAt_regular {V : X.left.Opens} (g : Γ(X.left, V)) (z : space X)
    (hz : z ∈ analyticOpen X V) :
    valueAt X d z (analyticOpen X V) hz (regular X d g) =
      ComplexPoints.eval g z ((ComplexPoints.schemePoint_mem_iff z V).mp hz) := by
  rw [valueAt_apply]
  exact RegularFunctions.regularMap_eval (d := d) V g ⟨z, hz⟩

/-- **Regular parameters generate the ideal of a complex point.** Near every complex point `z` there
are `d` regular functions vanishing at `z` such that every holomorphic function defined near `z` and
vanishing at `z` is, on a smaller neighbourhood, a combination of them with holomorphic
coefficients. -/
theorem exists_local_parameters [SmoothOfRelativeDimension d X.hom] (z : space X) :
    ∃ (V : X.left.Opens) (hz : z ∈ analyticOpen X V) (u : Fin d → Γ(X.left, V)),
      (∀ i, ComplexPoints.eval (u i) z ((ComplexPoints.schemePoint_mem_iff z V).mp hz) = 0) ∧
      ∀ (U : Opens (space X)) (hU : z ∈ U) (f : (holomorphicRingSheaf X d).obj.obj (op U)),
        valueAt X d z U hU f = 0 →
        ∃ (N : Opens (space X)) (_ : z ∈ N) (hNU : N ≤ U) (hNV : N ≤ analyticOpen X V)
          (k : Fin d → (holomorphicRingSheaf X d).obj.obj (op N)),
          (holomorphicRingSheaf X d).obj.map (homOfLE hNU).op f =
            ∑ i, (holomorphicRingSheaf X d).obj.map (homOfLE hNV).op (regular X d (u i)) * k i := by
  obtain ⟨V, hV, hzV, u₀, N₀, hN₀, hzN₀, hN₀V, hinj⟩ :=
    ComplexPointSeparation.exists_injective_coordinates (y := X.hom) d z
  have hzV' : z ∈ analyticOpen X V := (ComplexPoints.schemePoint_mem_iff z V).2 hzV
  have hmem {p : space X} (hp : p ∈ N₀) : p ∈ analyticOpen X V :=
    (ComplexPoints.schemePoint_mem_iff p V).2 (hN₀V hp)
  let φ := chartAt (CoordinateSpace d) z
  -- The regular functions `u₀ i`, read in the chart.
  let u₁ (i : Fin d) : C^∞⟮𝓘(ℂ, CoordinateSpace d), analyticOpen X V; 𝓘(ℂ), ℂ⟯ :=
    regular X d (u₀ i)
  let F : CoordinateSpace d → Fin d → ℂ := fun y i ↦ extendZero X (u₁ i) (φ.symm y)
  have hFval {p : space X} (hp : p ∈ analyticOpen X V) (i : Fin d) : extendZero X (u₁ i) p =
      ComplexPoints.eval (u₀ i) p ((ComplexPoints.schemePoint_mem_iff p V).1 hp) := by
    rw [extendZero_of_mem X _ hp, ← valueAt_regular X d (u₀ i) p hp, valueAt_apply]
  have hΩ : IsOpen (φ.target ∩ φ.symm ⁻¹' N₀) := φ.isOpen_inter_preimage_symm hN₀
  have hFan : ∀ y ∈ φ.target ∩ φ.symm ⁻¹' N₀, AnalyticAt ℂ F y := fun y hy ↦
    AnalyticAt.pi fun i ↦ analyticAt_chart X d (u₁ i) z hy.1 (hmem hy.2)
  have hFinj : Set.InjOn F (φ.target ∩ φ.symm ⁻¹' N₀) := fun y hy y' hy' h ↦ by
    refine φ.symm.injOn hy.1 hy'.1 (hinj _ _ (hN₀V hy.2) (hN₀V hy'.2) hy.2 hy'.2 fun i ↦ ?_)
    have h₁ := congrFun h i
    simp only [F] at h₁
    rwa [hFval (hmem hy.2), hFval (hmem hy'.2)] at h₁
  have hz : z ∈ φ.source := mem_chart_source _ z
  have hφz : φ.symm (φ z) = z := φ.left_inv hz
  have hzΩ : φ z ∈ φ.target ∩ φ.symm ⁻¹' N₀ :=
    ⟨φ.map_source hz, show φ.symm (φ z) ∈ N₀ by rw [hφz]; exact hzN₀⟩
  -- The derivative of the coordinate map is bijective.
  have hbij : Function.Bijective (fderiv ℂ F (φ z)) := by
    have h₁ : Function.Injective (fderiv ℂ F (φ z)) :=
      injective_fderiv_of_injOn (by simp) hΩ
        (fun y hy ↦ (hFan y hy).differentiableAt.differentiableWithinAt) hFinj hzΩ
    exact ⟨h₁, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).1 h₁⟩
  -- Subtract the values at `z`.
  let c (i : Fin d) : ℂ := ComplexPoints.eval (u₀ i) z hzV
  let u (i : Fin d) : Γ(X.left, V) := u₀ i - ComplexPoints.constHom (y := X.hom) V (c i)
  have hu (i : Fin d) (p : ComplexPoints X.hom) (hp : p.Mem V) :
      ComplexPoints.eval (u i) p hp = ComplexPoints.eval (u₀ i) p hp - c i := by
    have h₁ := map_sub (ComplexPoints.evalHom p hp) (u₀ i)
      (ComplexPoints.constHom (y := X.hom) V (c i))
    simpa only [ComplexPoints.evalHom_apply, ComplexPoints.eval_constHom] using h₁
  refine ⟨V, hzV', u, fun i ↦ (hu i z hzV).trans (sub_self _), fun U hU f hf ↦ ?_⟩
  let f₁ : C^∞⟮𝓘(ℂ, CoordinateSpace d), U; 𝓘(ℂ), ℂ⟯ := f
  have hfval {p : space X} (hp : p ∈ U) : extendZero X f₁ p = valueAt X d p U hp f := by
    rw [extendZero_of_mem X _ hp, valueAt_apply]
  have hzU : φ.symm (φ z) ∈ U := by rw [hφz]; exact hU
  obtain ⟨k, hk, hev⟩ := exists_eq_sum_sub_mul (hFan _ hzΩ) hbij
    (analyticAt_chart X d f₁ z hzΩ.1 hzU) (by rw [hφz, hfval hU, hf])
  have hev' : ∀ᶠ y in 𝓝 (φ z), (∀ i, AnalyticAt ℂ (k i) y) ∧
      extendZero X f₁ (φ.symm y) = ∑ i, (F y i - F (φ z) i) * k i y ∧
      y ∈ φ.target ∩ φ.symm ⁻¹' N₀ ∧ y ∈ φ.target ∩ φ.symm ⁻¹' U := by
    filter_upwards [Filter.eventually_all.2 fun i ↦ (hk i).eventually_analyticAt, hev,
      hΩ.mem_nhds hzΩ, (φ.isOpen_inter_preimage_symm U.2).mem_nhds ⟨hzΩ.1, hzU⟩]
      with y h₁ h₂ h₃ h₄ using ⟨h₁, h₂, h₃, h₄⟩
  obtain ⟨B, hB, hBo, hzB⟩ := _root_.eventually_nhds_iff.1 hev'
  let N : Opens (space X) := ⟨φ.source ∩ φ ⁻¹' B, φ.isOpen_inter_preimage hBo⟩
  have hNN₀ : ∀ p ∈ N, p ∈ N₀ := fun p hp ↦ by
    have h₁ : φ.symm (φ p) ∈ N₀ := (hB _ hp.2).2.2.1.2
    rwa [φ.left_inv hp.1] at h₁
  have hNU : N ≤ U := fun p hp ↦ by
    have h₁ : φ.symm (φ p) ∈ U := (hB _ hp.2).2.2.2.2
    rwa [φ.left_inv hp.1] at h₁
  have hNV : N ≤ analyticOpen X V := fun p hp ↦ hmem (hNN₀ p hp)
  choose K hK using fun i ↦ exists_section_of_differentiableOn X d z hBo
    (fun y hy ↦ ((hB y hy).1 i).differentiableAt.differentiableWithinAt) N fun p hp ↦ hp
  refine ⟨N, ⟨hz, hzB⟩, hNU, hNV, K, ext_of_valueAt X d N _ _ fun p hp ↦ ?_⟩
  have h₁ := (hB _ hp.2).2.1
  rw [φ.left_inv hp.1, hfval (hNU hp)] at h₁
  rw [valueAt_map, map_sum, h₁]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h₂ : F (φ p) i = ComplexPoints.eval (u₀ i) p
      ((ComplexPoints.schemePoint_mem_iff p V).1 (hNV hp)) := by
    simp only [F]
    rw [φ.left_inv hp.1, hFval (hNV hp)]
  have h₃ : F (φ z) i = c i := by
    simp only [F]
    rw [hφz, hFval hzV']
  rw [map_mul, valueAt_map, valueAt_regular, hK, h₂, h₃]
  exact congrArg (· * _) (hu i p _).symm

end MathlibExt.AlgebraicGeometry.AnalyticLocalParameters
