/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import MathlibExt.AlgebraicGeometry.AnalyticRealization
import MathlibExt.AlgebraicGeometry.ComplexPointsSmoothCharts
import MathlibExt.Analysis.Complex.SeveralVariables.Analytic

/-!
# Holomorphic charts for smooth complex schemes

For a scheme over `ℂ` smooth of fixed relative dimension `d`, the complex points form a
`d`-dimensional complex manifold in their fixed topology. The map from regular to holomorphic
functions sends each section to its pointwise evaluation. The construction is local on affine
opens, so the proper case uses only smoothness.

## References

* [The mathlib Community, *Mathlib* (v4.36.0, `Algebra.SubmersivePresentation` and
  `HasStrictFDerivAt.toOpenPartialHomeomorph`, both used in
  `MathlibExt.AlgebraicGeometry.ComplexPointsSmoothCharts`)][mathlib4v436].
-/

open _root_.AlgebraicGeometry CategoryTheory Opposite
open MathlibExt.AlgebraicGeometry.ComplexAnalytification
open MathlibExt.AlgebraicGeometry.AnalyticRealization
open MathlibExt.SeveralComplexVariables
open scoped ContDiff Manifold
noncomputable section
namespace WantedExt.AlgebraicGeometry.AffineAnalyticCartanBWanted
variable {X : ComplexScheme} {U : X.left.Opens}

/-! ### Continuity into affine opens -/

/-- A map to `U(ℂ)`, `U` affine, is continuous if its composites with the functions on `U` are. -/
public theorem continuousOfEval {T : Type*} [TopologicalSpace T] (hU : IsAffineOpen U)
    (f : T → ComplexPoints X.hom) (hfU : ∀ t, (f t).Mem U)
    (hc : ∀ a : Γ(X.left, U), Continuous fun t => ComplexPoints.eval a (f t) (hfU t)) :
    Continuous f :=
  continuous_iff_continuousAt.mpr fun _ =>
    ComplexPoints.continuousAt_of_affine hU (fun a t => ComplexPoints.eval a (f t) (hfU t))
      (.of_forall fun t => ⟨hfU t, fun _ => rfl⟩) fun a => (hc a).continuousAt

/-! ### Characters of affine open coordinate rings -/

private theorem recoverPoint (hU : IsAffineOpen U) (p : ComplexPoints X.hom) (hp : p.Mem U) :
    Spec.map (CommRingCat.ofHom (p.evalHom hp)) ≫ hU.fromSpec = p.hom := by
  change Spec.map (p.hom.appLE U ⊤ hp.ge ≫ (Scheme.ΓSpecIso _).hom) ≫ _ = _
  rw [Spec.map_comp, Category.assoc,
    IsAffineOpen.SpecMap_appLE_fromSpec p.hom hU (isAffineOpen_top _) hp.ge,
    IsAffineOpen.fromSpec_top, ← Scheme.isoSpec_Spec_hom, Iso.hom_inv_id_assoc]

/-- The complex point of an affine open defined by a `ℂ`-linear character of its functions. -/
public def ofCharacter (hU : IsAffineOpen U) (c : Γ(X.left, U) →+* ℂ)
    (hc : ∀ r, c (ComplexPoints.constHom (y := X.hom) U r) = r) : ComplexPoints X.hom := by
  refine ⟨Spec.map (CommRingCat.ofHom c) ≫ hU.fromSpec, ?_⟩
  rw [Category.assoc, ← IsAffineOpen.SpecMap_appLE_fromSpec X.hom
    (isAffineOpen_top _) hU (show U ≤ X.hom ⁻¹ᵁ ⊤ by simp), IsAffineOpen.fromSpec_top,
    Scheme.isoSpec_Spec_inv, ← Spec.map_comp, ← Spec.map_comp]
  rw [← Spec.map_id]; congr 1
  exact ConcreteCategory.hom_ext _ _ hc

/-- The complex point defined by a character of the functions on an affine open lies in it. -/
public theorem ofCharacter_mem (hU : IsAffineOpen U) (c : Γ(X.left, U) →+* ℂ) (hc) :
    (ofCharacter hU c hc).Mem U := by
  change (Spec.map (CommRingCat.ofHom c) ≫ hU.fromSpec) ⁻¹ᵁ U = ⊤
  rw [Scheme.Hom.comp_preimage, hU.fromSpec_preimage_self, Scheme.Hom.preimage_top]

/-- The value of `g` at the complex point defined by a character `c` is `c g`. -/
public theorem ofCharacter_eval (hU : IsAffineOpen U) (c : Γ(X.left, U) →+* ℂ) (hc)
    (g : Γ(X.left, U)) :
    ComplexPoints.eval g (ofCharacter hU c hc) (ofCharacter_mem hU c hc) = c g := by
  have h := recoverPoint hU (ofCharacter hU c hc) (ofCharacter_mem hU c hc)
  change _ = Spec.map (CommRingCat.ofHom c) ≫ hU.fromSpec at h
  rw [cancel_mono, Spec.map_inj] at h
  exact congr($(h) g)

/-! ### The holomorphic atlas and evaluation of regular functions -/

section Assembly
variable (X : ComplexScheme) (d : ℕ) [SmoothOfRelativeDimension d X.hom]

/-- A holomorphic chart with values in `ℂ^d` around the complex point `x` of a scheme `X` smooth of
relative dimension `d` over `ℂ`. -/
private def piChart (x : ComplexPoints X.hom) :
    OpenPartialHomeomorph (ComplexPoints X.hom) (Fin d → ℂ) :=
  (exists_holomorphicChart x).choose

/-- For `X` smooth of relative dimension `d` over `ℂ`, the chart `piChart X d x` is holomorphic and
its source contains `x`. -/
private theorem piChart_spec (x : ComplexPoints X.hom) :
    x ∈ (piChart X d x).source ∧ IsHolomorphicChart (piChart X d x) :=
  (exists_holomorphicChart x).choose_spec

/-- The chart `piChart X d x` of a scheme `X` smooth of relative dimension `d` over `ℂ`, with values
in the Euclidean space `CoordinateSpace d`. -/
private def chart (x : ComplexPoints X.hom) :
    OpenPartialHomeomorph (ComplexPoints X.hom) (CoordinateSpace d) :=
  (piChart X d x).transHomeomorph (EuclideanSpace.equiv (Fin d) ℂ).symm.toHomeomorph

@[instance_reducible] private def charts : ChartedSpace (CoordinateSpace d) (space X) where
  chartAt := chart X d
  atlas := Set.range (chart X d)
  chart_mem_atlas := Set.mem_range_self
  mem_chart_source x := (piChart_spec X d x).1

@[instance_reducible] private def realization : AnalyticManifold X d where
  chartedSpace := charts X d
  isManifold := by
    let cs := charts X d
    apply isManifold_of_contDiffOn
    rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩
    let t := (chart X d p).symm.trans (chart X d q)
    simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Set.range_id,
      Set.inter_univ, Set.preimage_id_eq, Function.id_comp, Function.comp_id]
    change ContDiffOn ℂ ∞ t t.source
    refine contDiffOn_of_differentiableOn_of_isOpen t.open_source fun z hz => ?_
    let e := EuclideanSpace.equiv (Fin d) ℂ
    let φ := piChart X d p
    have hz' : e z ∈ φ.target ∧ φ.symm (e z) ∈ (piChart X d q).source := hz
    obtain ⟨A, hA⟩ := (piChart_spec X d p).2.exists_transition_deriv (piChart_spec X d q).2
      (φ.map_target hz'.1) hz'.2
    rw [φ.right_inv hz'.1] at hA
    exact (e.symm.differentiableAt.comp z
      (hA.hasFDerivAt.differentiableAt.comp z e.differentiableAt)).differentiableWithinAt

private local instance manifoldInstance : AnalyticManifold X d := realization X d

private def onSpace (U : X.left.Opens) (s : Γ(X.left, U)) (p : space X) : ℂ :=
  ComplexPoints.evalExtend U s p

private theorem smooth_onSpace (U : X.left.Opens) (s : Γ(X.left, U)) (p : space X) (hp : p.Mem U) :
    ContMDiffAt 𝓘(ℂ, CoordinateSpace d) 𝓘(ℂ) ∞ (onSpace X U s) p := by
  let c := chart X d p
  let φ := piChart X d p
  let e := EuclideanSpace.equiv (Fin d) ℂ
  have hs : p ∈ c.source := (piChart_spec X d p).1
  have ho : IsOpen (c.target ∩ c.symm ⁻¹' {q | q.Mem U}) :=
    c.isOpen_inter_preimage_symm (ComplexPoints.isOpen_setOf_mem U)
  have hp' : (c.symm (c p)).Mem U := by rwa [c.left_inv hs]
  rw [contMDiffAt_iff_source]
  refine ((contDiffOn_of_differentiableOn_of_isOpen ho fun z hz => ?_).contDiffAt (ho.mem_nhds
    ⟨c.map_source hs, hp'⟩)).contMDiffAt.contMDiffWithinAt
  have hz' : e z ∈ φ.target := hz.1
  obtain ⟨g, hg⟩ := (piChart_spec X d p).2.regular (φ.symm (e z)) (φ.map_target hz') U s hz.2
  rw [φ.right_inv hz'] at hg
  exact (hg.hasFDerivAt.differentiableAt.comp z e.differentiableAt).differentiableWithinAt

private def pullSection (U : X.left.Opens) (s : Γ(X.left, U)) :
    C^∞⟮𝓘(ℂ, CoordinateSpace d), analyticOpen X U; 𝓘(ℂ), ℂ⟯ :=
  ⟨fun p => onSpace X U s p.1, fun p =>
    (smooth_onSpace X d U s p.1 (mem_analyticOpen.mp p.2)).comp p contMDiff_subtype_val.contMDiffAt⟩

private theorem pullSection_eval (U : X.left.Opens) (s : Γ(X.left, U)) (p : analyticOpen X U) :
    pullSection X d U s p = ComplexPoints.eval s p.1 (mem_analyticOpen.mp p.2) :=
  ComplexPoints.evalExtend_of_mem s _

private def pullSectionHom (U : X.left.Opens) : Γ(X.left, U) →+*
    C^∞⟮𝓘(ℂ, CoordinateSpace d), analyticOpen X U; 𝓘(ℂ), ℂ⟯ where
  toFun := pullSection X d U
  map_add' s t := ContMDiffMap.ext fun p => by
    change pullSection X d U (s + t) p = pullSection X d U s p + pullSection X d U t p
    simp only [pullSection_eval]
    exact ComplexPoints.eval_add p.1 (mem_analyticOpen.mp p.2) s t
  map_mul' s t := ContMDiffMap.ext fun p => by
    change pullSection X d U (s * t) p = pullSection X d U s p * pullSection X d U t p
    simp only [pullSection_eval]
    exact ComplexPoints.eval_mul p.1 (mem_analyticOpen.mp p.2) s t
  map_zero' := ContMDiffMap.ext fun p => (pullSection_eval ..).trans (ComplexPoints.eval_zero p.1 _)
  map_one' := ContMDiffMap.ext fun p => (pullSection_eval ..).trans (ComplexPoints.eval_one p.1 _)

@[instance_reducible] private def evaluationMap : RegularFunctions X d where
  regularMap := {
    app U := CommRingCat.ofHom (pullSectionHom X d U.unop)
    naturality := by
      intro U V f
      apply ConcreteCategory.hom_ext
      intro s
      apply ContMDiffMap.ext
      intro p
      change pullSection X d V.unop (X.left.presheaf.map f s) p =
        pullSection X d U.unop s ⟨p.1, _⟩
      rw [pullSection_eval X d V.unop _ p, pullSection_eval]
      exact ComplexPoints.eval_map (leOfHom f.unop) s p.1 _ }
  regularMap_eval := pullSection_eval X d

end Assembly

/-- Construct the normalized holomorphic realization on the actual smooth
affine complex-point space. Its two classes specify charts and evaluation. -/
public def smoothAffineAnalyticRealization
    (X : ComplexScheme) (d : ℕ)
    [IsAffine X.left] [SmoothOfRelativeDimension d X.hom] :
    Σ a : AnalyticManifold X d, @RegularFunctions X d a :=
  ⟨realization X d, evaluationMap X d⟩

end WantedExt.AlgebraicGeometry.AffineAnalyticCartanBWanted

namespace WantedExt.AlgebraicGeometry.CoherentHypercohomologyGAGAWanted

open AffineAnalyticCartanBWanted

/-- Construct the pointwise normalized analytic realization for a smooth proper
scheme; the carrier and holomorphic sheaf are fixed in MathlibExt. -/
public def smoothProperAnalyticRealization
    (X : ComplexScheme) (d : ℕ)
    [SmoothOfRelativeDimension d X.hom] [IsProper X.hom] :
    Σ a : AnalyticManifold X d, @RegularFunctions X d a :=
  ⟨realization X d, evaluationMap X d⟩

end WantedExt.AlgebraicGeometry.CoherentHypercohomologyGAGAWanted
