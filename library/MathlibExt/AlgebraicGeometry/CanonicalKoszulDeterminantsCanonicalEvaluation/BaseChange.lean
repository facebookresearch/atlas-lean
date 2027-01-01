/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import MathlibExt.AlgebraicGeometry.CanonicalKoszulDeterminantsCanonicalEvaluation.ScalarSplittings

/-!
# Transport of bases through scalar presentations

For a bounded acyclic finite-projective complex with adapted bases, a scalar cochain
presentation with the prescribed term sources admits transported kernel bases and lifts. For
composable ring maps, the cochain identifications of the iterated and direct presentations
induce a transition compatible with the original term maps and differentials.
-/

set_option autoImplicit false
@[expose] public noncomputable section

section

namespace MathlibExt.AlgebraicGeometry.CanonicalKoszulDeterminants.Construction
open CategoryTheory MathlibExt.AlgebraicGeometry BoundedProjectiveDeterminants
    CanonicalKoszulDeterminants
open BoundedScalarDeterminants ProjectiveDeterminantModules
open scoped TensorProduct

variable {R S : CommRingCat.{0}} (h : R ⟶ S) {C : BoundedProjectiveDeterminants.Complex R}
  (D : ScalarPresentation h C) (T : TermSources h C D)

/-- The scalar extension of a term basis, transported to the chosen scalar presentation. -/
def baseTermBasis (i : ℤ) {r : ℕ} (b : Module.Basis (Fin r) R (C.cochain.X i)) :
    Module.Basis (Fin r) S (D.target.cochain.X i) := by
  letI alg := h.hom.toAlgebra
  exact (b.baseChange S).map (((HomologicalComplex.eval _ _ i).mapIso D.cochain).symm.toLinearEquiv)

/-- Each vector of the extended term basis is the semilinear image of the original vector. -/
theorem baseTermBasis_apply (i : ℤ) {r : ℕ} (b : Module.Basis (Fin r) R (C.cochain.X i))
    (j : Fin r) :
    baseTermBasis h D i b j = component h C D i (b j) := by
  let alg := h.hom.toAlgebra
  exact congrArg (((HomologicalComplex.eval _ _ i).mapIso D.cochain).symm.toLinearEquiv)
    (Module.Basis.baseChange_apply S b j)

/-- Extend all term bases along a ring map using the given scalar cochain identification. -/
def extendFree (B : FreeBases R C) : FreeBases S D.target where
  rank := B.rank
  basis i := baseTermBasis h D i (B.basis i)
  wedge_mem i := by
    simp only [determinantSubmodule, Submodule.mem_iInf, LinearMap.mem_ker]
    exact wedge_omega _

variable (A : AdaptedBases R C)

/-- Extend a kernel-and-lift basis while retaining its ordering in every cochain term. -/
def extendAdapted : AdaptedBases S D.target := by
  letI alg := h.hom.toAlgebra
  have proj := cycles_projective C A.acyclic
  choose e he₁ he₂ using fun i ↦ splitStep C i (quotientMap_surj C A.acyclic i)
  let p (i : ℤ) := scalarCyclesIso h D e he₁ he₂ T i
  let kb (i : ℤ) : Module.Basis (Fin (A.kernelRank i)) S (cycles D.target i) :=
    ((A.kernelBasis i).baseChange S).map (p i).symm
  have hk (i : ℤ) (j : Fin (A.kernelRank i)) : (kb i j).val = component h C D i
      ((A.kernelBasis i j).val) := by
    let v := A.kernelBasis i j
    have hz : component h C D i v.val ∈ cycles D.target i := by
      change (D.target.cochain.d i (i + 1)) _ = 0
      rw [diff_component, show (C.cochain.d i (i + 1)) v.val = 0 from v.property, map_zero]
    let w : cycles D.target i := ⟨_, hz⟩
    suffices heq : kb i j = w from congrArg Subtype.val heq
    apply (p i).injective
    have he := (e i).symm_apply_eq.mp (DFunLike.congr_fun (he₁ i) v).symm
    let bA : Module.Basis (Fin (A.kernelRank i)) S (extCycles h (C := C) i) := (A.kernelBasis
        i).baseChange S
    calc
      _ = bA j := (p i).apply_symm_apply _
      _ = DeterminantScalarTensorModels.vector h (ModuleCat.of R
        (cycles C i)) v := Module.Basis.baseChange_apply S _ j
      _ = DeterminantScalarTensorModels.vector h (ModuleCat.of R (cycles C i)) ((e i v.val).1) :=
        congrArg (fun z : cycles C i × cycles C (i + 1) ↦ DeterminantScalarTensorModels.vector h
          (ModuleCat.of R (cycles C i)) z.1) he
      _ = _ := (congrArg Prod.fst (split_component h D e i v.val)).symm
  let B := extendFree h D A.asFree
  refine ⟨scalar_acyclic h D e he₁ he₂ T, A.kernelRank, kb, fun i j ↦ component h C D i
    (A.lift i j), ?_,
    B.basis, ?_, B.wedge_mem⟩
  · intro i j
    rw [hk, diff_component, A.lift_source]
  · intro i
    funext j
    change baseTermBasis h D i (A.termBasis i) j = _
    rw [baseTermBasis_apply, A.termBasis_source]
    exact Fin.addCases (fun k ↦ by simp [hk]) (fun k ↦ by simp) j

end MathlibExt.AlgebraicGeometry.CanonicalKoszulDeterminants.Construction

end

section

namespace MathlibExt.AlgebraicGeometry.CanonicalKoszulDeterminants.Construction
open CategoryTheory CategoryTheory.Limits MathlibExt.AlgebraicGeometry BoundedProjectiveDeterminants
open AffineDerivedCoefficientModules CanonicalKoszulDeterminants BoundedScalarDeterminants
open ProjectiveDeterminantModules DeterminantScalarTensorModels
open scoped TensorProduct ChangeOfRings

variable {R A S : CommRingCat.{0}} (h : R ⟶ A) (g : A ⟶ S)

/-- The semilinear map sending an original vector to its tensor with the unit scalar. -/
def unitSemi {R A : CommRingCat.{0}} (h : R ⟶ A) (M : ModuleCat.{0} R) :
    M →ₛₗ[h.hom] (ModuleCat.extendScalars h.hom).obj M where
  toFun := vector h M
  map_add' := map_add ((ModuleCat.extendRestrictScalarsAdj h.hom).unit.app M).hom
  map_smul' := ((ModuleCat.extendRestrictScalarsAdj h.hom).unit.app M).hom.map_smul

/-- The semilinear map from the first scalar extension to the extension along the composite. -/
def towerMap (M : ModuleCat.{0} R) : (ModuleCat.extendScalars h.hom).obj M →ₛₗ[g.hom]
    (ModuleCat.extendScalars (h ≫ g).hom).obj M :=
  ((ModuleCat.extendScalarsComp h.hom g.hom).inv.app M).hom.comp (unitSemi g _)

/-- The scalar tower map sends an original unit tensor to the corresponding direct unit tensor. -/
theorem towerMap_unit (M : ModuleCat.{0} R) (x : M) : towerMap h g M (vector h M x) = vector
    (h ≫ g) M x := by
  let e := (ModuleCat.extendScalarsComp h.hom g.hom).app M
  exact e.toLinearEquiv.symm_apply_eq.mpr (ModuleCat.extendScalarsComp_hom_app_one_tmul h.hom
    g.hom M x).symm

variable {C : BoundedProjectiveDeterminants.Complex R} (D : ScalarPresentation h C)
  (F : ScalarPresentation (h ≫ g) C) (E : ScalarPresentation g D.target)

/-- The cochain isomorphism from extension along a composite to the iterated native extension. -/
def iterIso : scalarComplex (h ≫ g) C.cochain ≅ scalarComplex g (scalarComplex h
    C.cochain) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun i ↦ (ModuleCat.extendScalarsComp h.hom g.hom).app (C.cochain.X i))
    (fun i j _ ↦ ((ModuleCat.extendScalarsComp h.hom g.hom).hom.naturality (C.cochain.d i j)).symm)

/-- Identify an iterated presentation with the direct scalar presentation as cochain complexes. -/
def chartIso : E.target.cochain ≅ F.target.cochain := E.cochain ≪≫
  ((ModuleCat.extendScalars g.hom).mapHomologicalComplex (ComplexShape.up ℤ)).mapIso D.cochain ≪≫
  (iterIso h g).symm ≪≫ F.cochain.symm

/-- The semilinear transition from an intermediate term through an iterated presentation to the
direct target. -/
def bridge (i : ℤ) : D.target.cochain.X i →ₛₗ[g.hom] F.target.cochain.X i :=
  ((chartIso h g D F E).hom.f i).hom.comp (component g D.target E i)

/-- On original term vectors the chart transition agrees with the direct scalar map. -/
theorem bridge_unit (i : ℤ) (x : C.cochain.X i) :
    bridge h g D F E i (component h C D i x) = component (h ≫ g) C F i x := by
  let e := (HomologicalComplex.eval _ _ i).mapIso E.cochain
  let d := (HomologicalComplex.eval _ _ i).mapIso D.cochain
  let f := (HomologicalComplex.eval _ _ i).mapIso F.cochain
  let u := vector h (C.cochain.X i) x
  let v := vector g (D.target.cochain.X i) (d.inv u)
  let t := (ModuleCat.extendScalarsComp h.hom g.hom).app (C.cochain.X i)
  change f.inv (t.inv ((ModuleCat.extendScalars g.hom).map d.hom (e.hom (e.inv v)))) = f.inv _
  apply congrArg f.inv
  calc
    _ = t.inv ((ModuleCat.extendScalars g.hom).map d.hom v) :=
      congrArg (fun z ↦ t.inv ((ModuleCat.extendScalars g.hom).map d.hom z))
        (e.toLinearEquiv.apply_symm_apply v)
    _ = t.inv (vector g _ u) := congrArg (fun z ↦ t.inv (vector g _ z))
      (d.toLinearEquiv.apply_symm_apply u)
    _ = _ := towerMap_unit h g (C.cochain.X i) x

/-- The chart transition commutes with the original cochain differentials. -/
theorem bridge_d (i j : ℤ) (x : D.target.cochain.X i) :
    (F.target.cochain.d i j) (bridge h g D F E i x) = bridge h g D F E j ((D.target.cochain.d
      i j) x) := by
  let e := chartIso h g D F E
  change (F.target.cochain.d i j) (e.hom.f i (component g D.target E i x)) = _
  have he := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (e.hom.comm i j))
      (component g D.target E i x)
  exact he.trans (congrArg (e.hom.f j) (diff_component g E i j x))

end MathlibExt.AlgebraicGeometry.CanonicalKoszulDeterminants.Construction

end

section

namespace MathlibExt.AlgebraicGeometry.CanonicalKoszulDeterminants.Construction
open CategoryTheory MathlibExt.AlgebraicGeometry BoundedProjectiveDeterminants
open CanonicalKoszulDeterminants ProjectiveDeterminantModules BoundedScalarDeterminants

variable {K : Type} [CommRing K] {C C' : BoundedProjectiveDeterminants.Complex K}
    (e : C.cochain ≅ C'.cochain)

/-- The linear equivalence of differential kernels induced by a cochain isomorphism. -/
def strictCycleEquiv (i : ℤ) : cycles C i ≃ₗ[K] cycles C' i where
  toFun x := ⟨e.hom.f i x.val, by
    have he := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (e.hom.comm i (i + 1))) x.val
    exact he.trans ((congrArg (e.hom.f (i + 1)) x.property).trans (map_zero _))⟩
  invFun x := ⟨e.inv.f i x.val, by
    have he := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (e.inv.comm i (i + 1))) x.val
    exact he.trans ((congrArg (e.inv.f (i + 1)) x.property).trans (map_zero _))⟩
  left_inv x := Subtype.ext (((HomologicalComplex.eval _ _ i).mapIso
    e).toLinearEquiv.symm_apply_apply x.val)
  right_inv x := Subtype.ext (((HomologicalComplex.eval _ _ i).mapIso
    e).toLinearEquiv.apply_symm_apply x.val)
  map_add' x y := Subtype.ext ((e.hom.f i).hom.map_add x.val y.val)
  map_smul' r x := Subtype.ext ((e.hom.f i).hom.map_smul r x.val)

/-- Transport each term basis along a strict cochain isomorphism. -/
def strictFree (B : FreeBases K C) : FreeBases K C' where
  rank := B.rank
  basis i := (B.basis i).map (((HomologicalComplex.eval _ _ i).mapIso e).toLinearEquiv)
  wedge_mem i := by
    simp only [determinantSubmodule, Submodule.mem_iInf, LinearMap.mem_ker]
    exact wedge_omega _

/-- Transport an adapted basis through a cochain isomorphism to an acyclic target. -/
def strictAdapted (A : AdaptedBases K C) (ac : ∀ i, Function.Surjective (boundaryMap K C' i)) :
    AdaptedBases K C' where
  acyclic := ac
  kernelRank := A.kernelRank
  kernelBasis i := (A.kernelBasis i).map (strictCycleEquiv e i)
  lift i j := e.hom.f i (A.lift i j)
  lift_source i j := by
    have he := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (e.hom.comm i (i + 1))) (A.lift i j)
    exact he.trans (congrArg (e.hom.f (i + 1)) (A.lift_source i j))
  termBasis := (strictFree e A.asFree).basis
  termBasis_source i := by
    funext j
    change e.hom.f i (A.termBasis i j) = _
    rw [A.termBasis_source]
    exact Fin.addCases (fun _ ↦ by simp; rfl) (fun _ ↦ by simp) j
  wedge_mem := (strictFree e A.asFree).wedge_mem

variable {R A S : CommRingCat.{0}} (h : R ⟶ A) (g : A ⟶ S)
    {C₀ : BoundedProjectiveDeterminants.Complex R}
  (D : ScalarPresentation h C₀) (F : ScalarPresentation (h ≫ g) C₀) (E : ScalarPresentation
    g D.target)

/-- Extend bases through the intermediate chart and identify them with bases of the direct chart.
-/
def pushFree (B : FreeBases A D.target) : FreeBases S F.target :=
  strictFree (chartIso h g D F E) (extendFree g E B)

/-- The pushed term basis consists of the images of the original basis under the chart transition.
-/
theorem pushFree_apply (B : FreeBases A D.target) (i : ℤ) (j : Fin (B.rank i)) :
    (pushFree h g D F E B).basis i j = bridge h g D F E i (B.basis i j) :=
  congrArg ((chartIso h g D F E).hom.f i) (baseTermBasis_apply g E i (B.basis i) j)

/-- Transport an intermediate adapted basis to the direct acyclic target of a composite ring map.
-/
def pushAdapted (T : TermSources g D.target E) (B : AdaptedBases A D.target)
    (ac : ∀ i, Function.Surjective (boundaryMap S F.target i)) : AdaptedBases S F.target :=
  strictAdapted (chartIso h g D F E) (extendAdapted g E T B) ac

end MathlibExt.AlgebraicGeometry.CanonicalKoszulDeterminants.Construction

end
