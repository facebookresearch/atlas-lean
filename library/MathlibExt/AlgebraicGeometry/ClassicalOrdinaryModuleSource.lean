/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.DerivedOrdinaryComplexModels
import MathlibExt.CategoryTheory.Preadditive.FunctorEnd

/-!
# Ordinary module complexes of DG modules over constant coefficients

Let `N` be a shuffle algebra functor over `k`, let `A` be a commutative `k`-algebra, and let `C`
identify `A` with the degree-zero part of the DG algebra that `N` assigns to the constant
simplicial algebra on `A`; this DG algebra vanishes in all other degrees. A right DG module over
its one-object DG category has an underlying complex of `k`-modules, its value at the object.

This file makes that complex a complex of `A`-modules, on which `a : A` acts as the degree-zero
coefficient `C.degreeZero.symm a`. The construction is a functor on right DG modules, and
restriction of scalars to `k` gives back the underlying complexes. Every homogeneous map of DG
modules, of any degree, becomes a cochain of `A`-linear maps with the same underlying components.

These DG modules include the modules `vertexModule` of the vertices of the underived moduli
functor. Reference for that functor: Toën--Vaquié math/0503269v5 §3.1 pp36--37 (not read;
unverified). Source: derived here.
-/

public noncomputable section

open CategoryTheory Opposite
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.DGAlgebraCategoryModels
open MathlibExt.AlgebraicTopology.SimplicialAlgebraShuffle
open MathlibExt.AlgebraicGeometry.DerivedQCohModuleFamilies
open MathlibExt.AlgebraicGeometry.DerivedDGModuli
open MathlibExt.AlgebraicGeometry.DerivedOrdinaryComplexModels
open CochainComplex.HomComplex

universe u

/-! ### Complexes with an algebra action by chain maps -/

section ChainAction

variable {k B : Type u} [CommRing k] [Ring B] [Algebra k B] {K L : Cochains k}
  (φ : B →ₐ[k] End K) (ψ : B →ₐ[k] End L)

/-- The `B`-module `K.X i`, for an algebra `B` acting on the complex `K` by chain maps. -/
private def actionTerm (i : ℤ) : ModuleCat.{u} B :=
  letI := Module.compHom (K.X i) ((ModuleCat.endRingEquiv (K.X i)).toRingHom.comp
    (((HomologicalComplex.eval (ModuleCat.{u} k) (.up ℤ) i).mapEndRingHom K).comp φ.toRingHom))
  ModuleCat.of B (K.X i)

/-- A `k`-linear map of terms commuting with the actions is `B`-linear. -/
private def actionTermMap {p q : ℤ} (f : K.X p ⟶ L.X q)
    (h : ∀ b, (φ b).asHom.f p ≫ f = f ≫ (ψ b).asHom.f q) : actionTerm φ p ⟶ actionTerm ψ q :=
  ModuleCat.ofHom (X := actionTerm φ p) (Y := actionTerm ψ q)
    { toFun := f.hom
      map_add' := f.hom.map_add
      map_smul' b x := congr(($(h b)).hom x) }

/-- The complex `K` as a complex of `B`-modules. -/
private def actionComplex : CochainComplex (ModuleCat.{u} B) ℤ where
  X := actionTerm φ
  d i j := actionTermMap φ φ (K.d i j) fun b => (φ b).asHom.comm i j
  shape i j h := by
    ext x
    exact congr(($(K.shape i j h)).hom x)
  d_comp_d' i j l _ _ := by
    ext x
    exact congr(($(K.d_comp_d i j l)).hom x)

/-- Restriction of scalars to `k` gives back the complex `K`. -/
private def actionComplexIso :
    ((ModuleCat.restrictScalars (algebraMap k B)).mapHomologicalComplex (.up ℤ)).obj
      (actionComplex φ) ≅ K :=
  HomologicalComplex.Hom.isoOfComponents (fun i =>
    (show (ModuleCat.restrictScalars (algebraMap k B)).obj (actionTerm φ i) ≃ₗ[k] K.X i from
      { AddEquiv.refl (K.X i) with
        map_smul' := fun r x => congr((($(φ.commutes r)).asHom.f i).hom x) }).toModuleIso)
    fun _ _ _ => rfl

/-- A chain map commuting with the actions is a chain map of `B`-modules. -/
private def actionComplexMap (f : K ⟶ L) (h : ∀ b, (φ b).asHom ≫ f = f ≫ (ψ b).asHom) :
    actionComplex φ ⟶ actionComplex ψ where
  f i := actionTermMap φ ψ (f.f i) fun b => congr(($(h b)).f i)
  comm' i j _ := by
    ext x
    exact congr(($(f.comm i j)).hom x)

/-- A cochain commuting with the actions is a cochain of `B`-modules. -/
private def actionCochain {n : ℤ} (z : Cochain K L n)
    (h : ∀ b, (Cochain.ofHom (φ b).asHom).comp z (zero_add n) =
      z.comp (Cochain.ofHom (ψ b).asHom) (add_zero n)) :
    Cochain (actionComplex φ) (actionComplex ψ) n :=
  Cochain.mk fun p q hpq => actionTermMap φ ψ (z.v p q hpq) fun b => by
    simpa using Cochain.congr_v (h b) p q hpq

end ChainAction

/-! ### The action of the degree-zero coefficients -/

section Coefficients

variable {k : Type u} [CommRing k] {N : ShuffleAlgebraFunctor k} {A : CommAlgCat.{u} k}

/-- The one-object DG category of the normalized constant algebra. -/
private abbrev constantCategory (N : ShuffleAlgebraFunctor k) (A : CommAlgCat.{u} k) : DGCat k :=
  coefficientCategory N (ordinaryAlgebras.obj A)

/-- The complex of `k`-modules underlying a right DG module. -/
private abbrev value (M : RightModule k (constantCategory N A)) : Cochains k :=
  M.toEnrichedFunctor.obj (op PUnit.unit)

/-- On a constant simplicial algebra the shuffle product in degree zero is multiplication. -/
private theorem rawShuffle_zero_zero
    (x y : (ordinaryAlgebras.obj A).obj (op (SimplexCategory.mk 0))) :
    rawShuffle (ordinaryAlgebras.obj A) 0 0 x y = x * y := by
  have : Subsingleton (Shuffle 0 0) := ⟨fun s t => Subtype.ext (Finset.ext fun i => i.elim0)⟩
  have h : inversions (p := 0) (q := 0) ⟨∅, rfl⟩ = 0 := rfl
  rw [rawShuffle, Fintype.sum_subsingleton _ ⟨∅, rfl⟩, h, pow_zero, one_smul]
  rfl

/-- Composition of degree-zero coefficients in the opposite DG category is multiplication in `A`,
in the reversed order. -/
private theorem degreeZero_dgComp (C : OrdinaryCoefficientSource N A)
    (x y : (N.functor.obj (ordinaryAlgebras.obj A)).X.X 0) :
    C.degreeZero (dgComp k (C := (constantCategory N A)ᵒᵖ) (X := op PUnit.unit)
      (Y := op PUnit.unit) (Z := op PUnit.unit) x y (add_zero 0)) =
        C.degreeZero y * C.degreeZero x := by
  have h := dgComp_op k (C := constantCategory N A) (X := PUnit.unit) (Y := PUnit.unit)
    (Z := PUnit.unit) x y (add_zero 0)
  rw [zero_mul, Int.negOnePow_zero, one_smul] at h
  refine (congrArg C.degreeZero (h.trans
    (endomorphism_multiply (C := constantCategory N A) PUnit.unit y x (add_zero 0)).symm)).trans ?_
  rw [C.degreeZero_eq y, C.degreeZero_eq x]
  exact (C.degreeZero_eq _).trans
    (((N.model (ordinaryAlgebras.obj A)).product 0 0 y x).trans (rawShuffle_zero_zero _ _))

/-- The identity is the coefficient `1`. -/
private theorem degreeZero_dgId (C : OrdinaryCoefficientSource N A) :
    C.degreeZero (dgId k (C := (constantCategory N A)ᵒᵖ) (op PUnit.unit)) = 1 := by
  have h := degreeZero_dgComp C (dgId k (C := (constantCategory N A)ᵒᵖ) (op PUnit.unit))
    (C.degreeZero.symm 1)
  rw [C.degreeZero.apply_symm_apply, one_mul] at h
  exact h.symm.trans ((congrArg C.degreeZero (dgId_dgComp k (C := (constantCategory N A)ᵒᵖ)
    (C.degreeZero.symm 1))).trans (C.degreeZero.apply_symm_apply 1))

/-- The endomorphism of the value of `M` given by a scalar, as a cochain of degree zero. -/
private def scalarCochain (C : OrdinaryCoefficientSource N A)
    (M : RightModule k (constantCategory N A)) : A →ₗ[k] Cochain (value M) (value M) 0 :=
  M.toEnrichedFunctor.dgMap 0 ∘ₗ C.degreeZero.symm.toLinearMap

private theorem δ_scalarCochain (C : OrdinaryCoefficientSource N A)
    (M : RightModule k (constantCategory N A)) (a : A) : δ 0 1 (scalarCochain C M a) = 0 := by
  have h : (N.functor.obj (ordinaryAlgebras.obj A)).X.d 0 1 = 0 :=
    (C.otherDegrees 1 one_ne_zero).eq_of_tgt _ _
  refine (dgDifferential_linearHomComplex k 0 (scalarCochain C M a)).symm.trans ?_
  refine (M.toEnrichedFunctor.dgMap_dgDifferential (C.degreeZero.symm a)).symm.trans ?_
  exact (congrArg (M.toEnrichedFunctor.dgMap (0 + 1)) congr(($h).hom (C.degreeZero.symm a))).trans
    (map_zero _)

private theorem scalarCochain_one (C : OrdinaryCoefficientSource N A)
    (M : RightModule k (constantCategory N A)) :
    scalarCochain C M 1 = Cochain.ofHom (𝟙 (value M)) :=
  (congrArg (M.toEnrichedFunctor.dgMap 0)
    (C.degreeZero.symm_apply_eq.mpr (degreeZero_dgId C).symm)).trans
      ((M.toEnrichedFunctor.dgMap_dgId _).trans (dgId_linearHomComplex k _))

private theorem scalarCochain_mul (C : OrdinaryCoefficientSource N A)
    (M : RightModule k (constantCategory N A)) (a b : A) :
    scalarCochain C M (a * b) = (scalarCochain C M b).comp (scalarCochain C M a) (add_zero 0) := by
  have h : C.degreeZero.symm (a * b) = dgComp k (C := (constantCategory N A)ᵒᵖ)
      (X := op PUnit.unit) (Y := op PUnit.unit) (Z := op PUnit.unit) (C.degreeZero.symm b)
      (C.degreeZero.symm a) (add_zero 0) :=
    C.degreeZero.symm_apply_eq.mpr (by simp [degreeZero_dgComp])
  refine (congrArg (M.toEnrichedFunctor.dgMap 0) h).trans ?_
  refine (M.toEnrichedFunctor.dgMap_dgComp _ _ _).trans ?_
  refine (dgComp_linearHomComplex k (scalarCochain C M b) (scalarCochain C M a) _).trans ?_
  rw [zero_mul, Int.negOnePow_zero, one_smul]

/-- The algebra `A` acts on the value of `M` by chain maps. -/
private def scalarEnd (C : OrdinaryCoefficientSource N A)
    (M : RightModule k (constantCategory N A)) : A →ₐ[k] End (value M) :=
  AlgHom.ofLinearMap
    { toFun a := .of <| Cocycle.homOf <|
        Cocycle.mk (scalarCochain C M a) 1 (zero_add 1) (δ_scalarCochain C M a)
      map_add' a b := by
        ext : 1
        apply Cochain.ofHom_injective
        simp
      map_smul' r a := by
        ext : 1
        apply Cochain.ofHom_injective
        simp }
    (by
      ext : 1
      apply Cochain.ofHom_injective
      simp [scalarCochain_one])
    (fun a b => by
      ext : 1
      apply Cochain.ofHom_injective
      simp [scalarCochain_mul])

private theorem ofHom_scalarEnd (C : OrdinaryCoefficientSource N A)
    (M : RightModule k (constantCategory N A)) (a : A) :
    Cochain.ofHom (scalarEnd C M a).asHom = scalarCochain C M a :=
  Cocycle.cochain_ofHom_homOf_eq_coe _

/-- The component of a homogeneous map of right DG modules, as a cochain. -/
private abbrev component {M M' : RightModule k (constantCategory N A)} {n : ℤ}
    (η : DGHom k n M M') : Cochain (value M) (value M') n :=
  DGFunctor.dgApp k (C := (constantCategory N A)ᵒᵖ) n (op PUnit.unit) η

/-- Homogeneous maps of right DG modules commute with the action of `A`. -/
private theorem scalarEnd_comp_component (C : OrdinaryCoefficientSource N A)
    {M M' : RightModule k (constantCategory N A)} {n : ℤ} (η : DGHom k n M M') (a : A) :
    (Cochain.ofHom (scalarEnd C M a).asHom).comp (component η) (zero_add n) =
      (component η).comp (Cochain.ofHom (scalarEnd C M' a).asHom) (add_zero n) := by
  rw [ofHom_scalarEnd, ofHom_scalarEnd]
  have h := DGFunctor.dgComp_dgMap_dgApp k (C := (constantCategory N A)ᵒᵖ) η
    (X := op PUnit.unit) (Y := op PUnit.unit) (C.degreeZero.symm a) (zero_add n) (add_zero n)
  have h₁ := dgComp_linearHomComplex k (scalarCochain C M a) (component η) (zero_add n)
  have h₂ := dgComp_linearHomComplex k (component η) (scalarCochain C M' a) (add_zero n)
  rw [zero_mul, Int.negOnePow_zero, one_smul] at h h₁
  rw [mul_zero, Int.negOnePow_zero, one_smul] at h₂
  exact h₁.symm.trans (h.trans h₂)

private theorem ofHom_moduleComponent {M M' : RightModule k (constantCategory N A)} (f : M ⟶ M') :
    Cochain.ofHom (moduleComponent f (op PUnit.unit)) =
      component (DGFunctor.homEquivDGCycles k M M' f).1 :=
  (Cocycle.cochain_ofHom_homOf_eq_coe _).trans ((f.dgApp_eq_dgClosedHom _).trans
    (DGFunctor.dgApp_homEquivDGCycles_apply k f _).symm)

/-- The complex of `A`-modules of a right DG module, as a functor. -/
private def ordinaryFunctor (C : OrdinaryCoefficientSource N A) :
    RightModule k (constantCategory N A) ⥤ CochainComplex (ModuleCat.{u} A) ℤ where
  obj M := actionComplex (scalarEnd C M)
  map f := actionComplexMap _ _ (moduleComponent f (op PUnit.unit)) fun a => by
    apply Cochain.ofHom_injective
    rw [Cochain.ofHom_comp, Cochain.ofHom_comp, ofHom_moduleComponent]
    exact scalarEnd_comp_component C _ a
  map_id M := by
    ext i x
    exact congr((($((moduleEvaluationFunctor (C := constantCategory N A)
      (op PUnit.unit)).map_id M)).f i).hom x)
  map_comp f g := by
    ext i x
    exact congr((($((moduleEvaluationFunctor (C := constantCategory N A)
      (op PUnit.unit)).map_comp f g)).f i).hom x)

end Coefficients

/-- Extract actual A-module cochains and every homogeneous component from the full DG module action. -/
def classical_ordinary_module_source (k : Type u) [CommRing k]
    (N : ShuffleAlgebraFunctor k) (A : CommAlgCat.{u} k) (C : OrdinaryCoefficientSource N A) :
  OrdinaryModuleSource C where
  functor := ordinaryFunctor C
  underlyingIso := NatIso.ofComponents (fun M => actionComplexIso (scalarEnd C M)) fun f => by
    ext i x
    rfl
  action _ _ _ _ := (cochainEval_apply k _ _ _ _ _).symm
  homogeneousMap M M' _ η := actionCochain (scalarEnd C M) (scalarEnd C M') (component η)
    (scalarEnd_comp_component C η)
  homogeneousMap_eq _ _ _ _ _ _ _ _ := (cochainEval_apply k _ _ _ _ _).symm
