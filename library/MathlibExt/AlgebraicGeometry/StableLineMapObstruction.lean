/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.StableLineMaps

import MathlibExt.AlgebraicGeometry.DegreeOneSection
import MathlibExt.AlgebraicGeometry.GenusZeroFamilyCohomology
import MathlibExt.AlgebraicGeometry.Modules.GeneralSection
import MathlibExt.AlgebraicGeometry.NativeTensorComparisons
import MathlibExt.AlgebraicGeometry.NodalCurveReduced
import MathlibExt.AlgebraicGeometry.SphericalTwists.TensorSheaf
import Mathlib.Tactic

/-!
# The obstruction sheaf of families of degree-one stable maps to projective space vanishes

Let `(π : C ⟶ T, f)` be a family of one-pointed genus-zero stable maps of degree one to `ℙ^r` over a
Noetherian complex scheme `T` (`StableLineMaps.StableLineFamily`), with `r > 0`, and `J` a
quasi-coherent sheaf of modules on `T`. This file proves that `R¹π_* (f^* T_{ℙ^r} ⊗ π^* J) = 0`,
where the tangent sheaf of `ℙ^r` is the cokernel of the Euler map `𝒪 ⟶ 𝒪(1)^(r + 1)`.

## Main results

* `WantedExt.AlgebraicGeometry.StableLineMapComparisonWanted.relative_map_obstruction_vanishes`
-/

public noncomputable section

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace
open MathlibExt.AlgebraicGeometry.AlgebraicBundleGeometry
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
open MathlibExt.AlgebraicGeometry.MarkedCurveStabilization
open MathlibExt.AlgebraicGeometry.PerverseSheaves
open MathlibExt.AlgebraicGeometry.SchemeModuleLinear (modulesLinear)

namespace MathlibExt.AlgebraicGeometry.StableLineMaps

open Scheme.Modules

section Form

variable {r : ℕ} (X : ProjectiveBundle Point 0 r (targetGenerators r))

/-- The linear form on projective space with coefficients `c`, as a section of `𝒪(1)`. -/
private def form (c : Fin (r + 1) → ℂ) : structureModule X.total.left ⟶ X.tautological :=
  letI := modulesLinear ℂ X.total
  ∑ i, c i • targetCoordinate i

/-- The linear combination of the projections of `𝒪(1)^(r + 1)` with coefficients `c`. -/
private def formMap (c : Fin (r + 1) → ℂ) : targetEulerBundle (r := r) (X := X) ⟶ X.tautological :=
  letI := modulesLinear ℂ X.total
  ∑ i, c i • Pi.π (fun _ : Fin (r + 1) ↦ X.tautological) i

private theorem targetEulerMap_comp_formMap (c : Fin (r + 1) → ℂ) :
    targetEulerMap ≫ formMap X c = form X c := by
  let _ := modulesLinear ℂ X.total
  change targetEulerMap ≫ ∑ i, c i • Pi.π (fun _ : Fin (r + 1) ↦ X.tautological) i =
    ∑ i, c i • targetCoordinate i
  rw [Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Linear.comp_smul]
  congr 1
  exact limit.lift_π _ _

/-- The homogeneous coordinates generate `𝒪(1)`. -/
private theorem eq_zero_of_targetCoordinate_comp {K : X.total.left.Modules} (v : X.tautological ⟶ K)
    (h : ∀ i, targetCoordinate (r := r) (X := X) i ≫ v = 0) : v = 0 := by
  have := X.epiQuotient
  rw [← cancel_epi X.quotient, comp_zero]
  let adj := pullbackPushforwardAdjunction X.projection.left
  apply (adj.homEquiv _ _).injective
  refine Cofan.IsColimit.hom_ext (SheafOfModules.isColimitFreeCofan (Fin (r + 1))) _ _ fun i ↦ ?_
  change SheafOfModules.ιFree i ≫ _ = SheafOfModules.ιFree i ≫ _
  have h1 : (Scheme.Modules.pullback X.projection.left).map (SheafOfModules.ιFree i) ≫
      X.quotient ≫ v = 0 := by
    let u := pullbackUnit X.total.left Point.left X.projection.left
    have h2 := h i
    rw [targetCoordinate, Category.assoc, Category.assoc] at h2
    exact (u.hom_inv_id_assoc _).symm.trans ((congrArg (u.hom ≫ ·) h2).trans comp_zero)
  exact (adj.homEquiv_naturality_left _ _).symm.trans
    ((congrArg (adj.homEquiv _ _) (h1.trans comp_zero.symm)).trans
      (adj.homEquiv_naturality_left _ _))

/-- For finitely many points of projective space, some linear form does not vanish at any of
them. -/
private theorem exists_form_forall {J : Type*} [Finite J] (y : J → X.total.left) :
    ∃ c, ∀ j, y j ∈ isoLocus (form X c) :=
  exists_forall_mem_isoLocus X.total X.isLine targetCoordinate
    (eq_zero_of_targetCoordinate_comp X) y

end Form

section Fibre

variable {r : ℕ} {X : ProjectiveBundle Point 0 r (targetGenerators r)} {T : ComplexScheme}
  (F : StableLineFamily r X T)

/-- On every fibre of a family of stable lines, some linear form vanishes at most at one point. -/
private theorem exists_form_subsingleton (t : T.left) :
    ∃ c, {z : F.curve.X | F.curve.π z = t ∧ F.map z ∉ isoLocus (form X c)}.Subsingleton := by
  let κ := T.left.residueField t
  let Ω := AlgebraicClosure κ
  let p : Spec (.of Ω) ⟶ T.left :=
    Spec.map (CommRingCat.ofHom (algebraMap κ Ω)) ≫ T.left.fromSpecResidueField t
  obtain ⟨-, hnodal, hcurve, hconst, -⟩ := F.curve.fibers Ω p
  obtain ⟨hcurve', hL, hdeg⟩ := F.degree Ω p
  let D : Scheme.{0} := (fiberCurve F.curve.π p).left
  let g : D ⟶ F.curve.X := pullback.fst F.curve.π p
  let h : D ⟶ X.total.left := g ≫ F.map
  have hred : IsReduced D := hnodal.isReduced
  have hnoeth : IsNoetherian D :=
    { toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian (fiberCurve F.curve.π p).hom
      toCompactSpace := QuasiCompact.compactSpace_of_compactSpace (fiberCurve F.curve.π p).hom }
  -- a linear form that does not vanish at the generic points of the fibre
  have hfin : Finite (irreducibleComponents D) :=
    NoetherianSpace.finite_irreducibleComponents.to_subtype
  choose η hη using fun j : irreducibleComponents D ↦
    QuasiSober.sober j.2.1 (isClosed_of_mem_irreducibleComponents j.1 j.2)
  obtain ⟨c, hc⟩ := exists_form_forall X fun j ↦ h (η j)
  let s : structureModule D ⟶ (Scheme.Modules.pullback h).obj X.tautological :=
    (pullbackUnit D X.total.left h).inv ≫ (Scheme.Modules.pullback h).map (form X c)
  have hs : isoLocus s = isoLocus ((Scheme.Modules.pullback h).map (form X c)) :=
    isoLocus_comp_of_isIso_left _ _
  have hsub := subsingleton_compl_isoLocus s (fiberCurve F.curve.π p).hom
    (F.curve.isZero_cohomology_one_structureModule p) hL hdeg fun Z hZ ↦ by
      refine ⟨η ⟨Z, hZ⟩, ?_, ?_⟩
      · exact (hη ⟨Z, hZ⟩).mem
      · rw [hs]
        exact le_isoLocus_iff.mpr ((isIsoOn_isoLocus (form X c)).pullback h) (hc ⟨Z, hZ⟩)
  refine ⟨c, fun z₁ hz₁ z₂ hz₂ ↦ ?_⟩
  have hlift : ∀ z : F.curve.X, F.curve.π z = t → F.map z ∉ isoLocus (form X c) →
      ∃ w : D, g w = z ∧ w ∉ isoLocus s := by
    intro z hz hz'
    obtain ⟨y⟩ : Nonempty (Spec (.of Ω)) := inferInstanceAs (Nonempty (PrimeSpectrum Ω))
    obtain ⟨w, hw, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := F.curve.π) (g := p) z y (by
      rw [hz]
      exact (T.left.fromSpecResidueField_apply t _).symm)
    refine ⟨w, hw, fun hws ↦ hz' ?_⟩
    rw [hs] at hws
    have h1 : h w ∈ isoLocus (form X c) := isoLocus_pullback_map_le h X.isLine (form X c) hws
    rw [← hw]
    exact h1
  obtain ⟨w₁, rfl, hw₁⟩ := hlift z₁ hz₁.1 hz₁.2
  obtain ⟨w₂, rfl, hw₂⟩ := hlift z₂ hz₂.1 hz₂.2
  rw [hsub hw₁ hw₂]

end Fibre

section Functor

open MathlibExt.AlgebraicGeometry.LineBundleTaskContracts (tensorMap tensorMap_id tensorMap_comp)
open MathlibExt.AlgebraicGeometry.NativeTensorComparisons (tensorLeftUnit tensorIso)

/-- The tensor product with a fixed sheaf of modules, as a functor. -/
private def twist {C : Scheme.{0}} (N : C.Modules) : C.Modules ⥤ C.Modules where
  obj M := AlgebraicLineBundleFamilies.moduleTensor C M N
  map φ := tensorMap φ (𝟙 N)
  map_id M := tensorMap_id C M N
  map_comp φ ψ := by rw [← tensorMap_comp, Category.comp_id]

/-- The tensor product with a fixed sheaf of modules is a value of the bifunctor
`TensorSheaf.tB`. -/
private def twistIso {C : Scheme.{0}} (N : C.Modules) : twist N ≅ (TensorSheaf.tB C).flip.obj N :=
  NatIso.ofComponents (fun M ↦ Iso.refl _) fun {M M'} φ ↦ by
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    change tensorMap φ (𝟙 N) = (TensorSheaf.A C).map
      (MonoidalCategory.whiskerRight ((TensorSheaf.U C).map φ) ((TensorSheaf.U C).obj N))
    rw [LineBundleTaskContracts.tensorMap_eq]
    let u := LineBundleTaskContracts.forgetModules C
    exact congrArg (LineBundleTaskContracts.sheafifyModules C).map
      ((congrArg (fun g ↦ MonoidalCategory.tensorHom (u.map φ) g) (u.map_id N)).trans
        (MonoidalCategory.tensorHom_id (u.map φ) (u.obj N)))

private instance instIsLeftAdjointTwist {C : Scheme.{0}} (N : C.Modules) :
    (twist N).IsLeftAdjoint := Functor.isLeftAdjoint_of_iso (twistIso N).symm

variable {r : ℕ} {X : ProjectiveBundle Point 0 r (targetGenerators r)} {T : ComplexScheme}
  (F : StableLineFamily r X T) (J : T.left.Modules)

/-- The functor that sends a sheaf of modules `N` on projective space to `f^* N ⊗ π^* J`. -/
private def deformationFunctor : X.total.left.Modules ⥤ F.curve.X.Modules :=
  Scheme.Modules.pullback F.map ⋙ twist ((Scheme.Modules.pullback F.curve.π).obj J)

private instance instAdditiveDeformationFunctor : (deformationFunctor F J).Additive := by
  have := TensorSheaf.additive_of_isLeftAdjoint (twist ((Scheme.Modules.pullback F.curve.π).obj J))
  exact inferInstanceAs (Scheme.Modules.pullback F.map ⋙ _).Additive

private instance instPreservesFiniteColimitsDeformationFunctor :
    PreservesFiniteColimits (deformationFunctor F J) :=
  comp_preservesFiniteColimits _ _

/-- The functor `N ↦ f^* N ⊗ π^* J` sends the structure sheaf to `π^* J`. -/
private def deformationFunctorUnitIso :
    (deformationFunctor F J).obj (structureModule X.total.left) ≅
      (Scheme.Modules.pullback F.curve.π).obj J :=
  tensorIso (pullbackUnit F.curve.X X.total.left F.map) (Iso.refl _) ≪≫ tensorLeftUnit F.curve.X _

/-- Where a linear form does not vanish, the sheaf `f^* T ⊗ π^* J` is a retract of a finite power of
`π^* J` by morphisms from `π^* J` defined on the whole curve (`IsRetractOn`). -/
private theorem isRetractOn_deformationFunctor (c : Fin (r + 1) → ℂ) :
    IsRetractOn ((Scheme.Modules.pullback F.curve.π).obj J)
      ((deformationFunctor F J).obj (targetTangent (r := r) (X := X)))
      (F.map ⁻¹ᵁ isoLocus (form X c)) := by
  classical
  have hι : ∀ l j, (Pi.lift fun j ↦ if l = j then 𝟙 X.tautological else 0) ≫
      Pi.π (fun _ : Fin (r + 1) ↦ X.tautological) j = if l = j then 𝟙 X.tautological else 0 :=
    fun l j ↦ limit.lift_π _ _
  refine IsRetractOn.of_iso ?_ (deformationFunctorUnitIso F J)
  refine isRetractOn_of_isColimit_cokernelCofork (deformationFunctor F J)
    (targetEulerMap (r := r) (X := X)) (cokernel.π _) (cokernel.condition _) (cokernelIsCokernel _)
    (fun l ↦ Pi.π (fun _ : Fin (r + 1) ↦ X.tautological) l)
    (fun l ↦ Pi.lift fun j ↦ if l = j then 𝟙 X.tautological else 0) ?_ (formMap X c) ?_
  · refine Pi.hom_ext _ _ fun j ↦ ?_
    rw [Preadditive.sum_comp, Finset.sum_eq_single j]
    · rw [Category.assoc, hι, ite_eq_left rfl, Category.comp_id, Category.id_comp]
    · intro l _ hl
      rw [Category.assoc, hι, ite_eq_right hl, comp_zero]
    · exact fun h ↦ absurd (Finset.mem_univ j) h
  · rw [targetEulerMap_comp_formMap]
    exact ((isIsoOn_isoLocus (form X c)).pullback F.map).tensorMap _

end Functor

end MathlibExt.AlgebraicGeometry.StableLineMaps

namespace WantedExt.AlgebraicGeometry.StableLineMapComparisonWanted

open MathlibExt.AlgebraicGeometry.StableLineMaps

variable (r : ℕ)
    (X : ProjectiveBundle Point 0 r (targetGenerators r))
    (T : ComplexScheme)

/-- Vanishing of the obstruction sheaf: for $r > 0$, the projective space
$\mathbb{P}^r_{\mathbb{C}}$ given as the projective bundle `X` of the free module of rank $r + 1$
over a point, a family $(\pi : C \to T, f)$ of one-pointed genus-zero stable maps of degree one to
$\mathbb{P}^r$ over a Noetherian complex scheme $T$ and a quasi-coherent $\mathcal{O}_T$-module $J$,
$R^1 \pi_* (f^* T_{\mathbb{P}^r} \otimes \pi^* J) = 0$, where $T_{\mathbb{P}^r}$ is the cokernel of
the Euler map $\mathcal{O} \to \mathcal{O}(1)^{r+1}$. -/
theorem relative_map_obstruction_vanishes (_positive : 0 < r)
    [IsNoetherian T.left] (F : StableLineFamily r X T)
    (J : T.left.Modules) [J.IsQuasicoherent] : IsZero (deformationModule F 1 J) :=
  F.curve.isZero_rightDerived_one_of_isRetractOn J inferInstance _
    (fun b : Fin (r + 1) → ℂ ↦ F.map ⁻¹ᵁ Scheme.Modules.isoLocus (form X b))
    (fun x ↦ (exists_form_forall X fun _ : Unit ↦ F.map x).imp fun _ hb ↦ hb ())
    (isRetractOn_deformationFunctor F J) (exists_form_subsingleton F)

end WantedExt.AlgebraicGeometry.StableLineMapComparisonWanted
