/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.DerivedEtaleStackModels
public import MathlibExt.AlgebraicGeometry.DerivedResolvedExteriorDiagrams
public import MathlibExt.AlgebraicGeometry.DerivedUniversalAffineSplittingMaps
import Mathlib.Algebra.Category.ModuleCat.Ulift
import Mathlib.Algebra.Homology.ShortComplex.Linear
import Mathlib.RingTheory.Smooth.Kaehler
import MathlibExt.AlgebraicGeometry.NormalizedModuleTensor
import MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry.ReplacementWeakEquivalence
import MathlibExt.AlgebraicGeometry.SimplicialFormsFunctor

/-!
# The balanced comparison of polynomial and replacement exteriors

For a polynomial algebra diagram and an exterior span over it, the leg from the balanced exterior
module on the polynomial side to the weight-two forms of the functorial replacement is a
quasi-isomorphism at every index. The leg is a composite of three maps.

* The map from the balanced exterior module to the normalized two-forms of the polynomial algebra
  is a quasi-isomorphism (`quasiIso_formMap_of_flat`) whenever the one-forms are termwise flat. The
  balanced tensor square of the cotangent module computes the normalized tensor square of the
  simplicial module of one-forms. On homology the exterior module is the image of the skew projector
  of the tensor square, and so are the two-forms, by the skew section `x ∧ y ↦ (x ⊗ y - y ⊗ x) / 2`
  of the wedge product.
* The map from two-forms of the polynomial algebra to two-forms of the replacement is a
  quasi-isomorphism: the polynomial diagram and the replacement both have sections of their
  functorial replacements, so forms invert both augmentations, and the de Rham system is homotopy
  invariant.
* The last map is a composite of shifts and of the weight isomorphism.
-/

set_option backward.isDefEq.respectTransparency false

public noncomputable section

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite
open _root_.AlgebraicTopology _root_.CategoryTheory.MonoidalCategory
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.DGAlgebraCategoryModels
open MathlibExt.Algebra.Homology.DGCyclicBarModels
open MathlibExt.Algebra.Homology.CofibrantBalancedTensor
open MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry
open MathlibExt.AlgebraicGeometry.SimplicialDeRhamModels
open MathlibExt.AlgebraicGeometry.SimplicialFormsFunctor
open MathlibExt.AlgebraicGeometry.NormalizedModuleTensor
open MathlibExt.AlgebraicGeometry.DerivedPrestackMapping
open MathlibExt.AlgebraicGeometry.DerivedAffineFamilies
open MathlibExt.AlgebraicGeometry.DerivedEtaleStackModels
open MathlibExt.AlgebraicGeometry.DerivedSquareZeroFamilies
open MathlibExt.AlgebraicGeometry.DerivedQCohModuleFamilies
open MathlibExt.AlgebraicGeometry.DerivedQCohEnhancementModels
open MathlibExt.AlgebraicGeometry.DerivedSourcedCechModels
open MathlibExt.AlgebraicGeometry.DerivedCoefficientTensorModels
open MathlibExt.AlgebraicGeometry.DerivedCoefficientTensorCoherence
open MathlibExt.AlgebraicGeometry.DerivedGlobalMixedModels
open MathlibExt.AlgebraicGeometry.DerivedGlobalClosedForms
open MathlibExt.AlgebraicGeometry.DerivedClosedFormComplexes
open MathlibExt.AlgebraicGeometry.DerivedUniversalAffineSplittingMaps
open MathlibExt.AlgebraicGeometry.DerivedNativeFormComparisons
open MathlibExt.AlgebraicGeometry.DerivedResolvedExteriorDiagrams
open MathlibExt.AlgebraicTopology.SimplicialAlgebraShuffle
open MathlibExt.RingTheory.OrdinaryDeRhamAlgebraModels (wedge)
open CochainComplex.HomComplex
open scoped Simplicial TensorProduct KaehlerDifferential

universe u

namespace MathlibExt.AlgebraicGeometry.PolynomialExteriorComparison

section Lift

variable (k : Type u) [CommRing k]

private def liftModulesIso : liftModules k ≅ ModuleCat.uliftFunctor.{u + 1, u} k :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by intros; rfl)

private instance instAdditiveLiftModules : (liftModules k).Additive where
  map_add := rfl

private instance instPreservesHomologyLiftModules : (liftModules k).PreservesHomology := by
  have h₁ : PreservesFiniteLimits (liftModules k) :=
    preservesFiniteLimits_of_natIso (liftModulesIso k).symm
  have h₂ : PreservesFiniteColimits (liftModules k) :=
    preservesFiniteColimits_of_natIso (liftModulesIso k).symm
  infer_instance

private theorem quasiIso_map_of_isEquivalence {C D : Type*} [Category* C] [Category* D]
    [Abelian C] [Abelian D] (F : C ⥤ D) [F.Additive] [F.IsEquivalence] {K L : CochainComplex C ℤ}
    (f : K ⟶ L) (hf : QuasiIso f) : QuasiIso ((F.mapHomologicalComplex (.up ℤ)).map f) :=
  HomologicalComplex.quasiIso_map_of_preservesHomology f F

private theorem quasiIso_largeCochainLift {K L : Cochains k} (f : K ⟶ L) (hf : QuasiIso f) :
    QuasiIso ((largeCochainLift k).map f) :=
  quasiIso_map_of_isEquivalence _ ((liftComplex k).map f)
    (HomologicalComplex.quasiIso_map_of_preservesHomology f (liftModules k))

end Lift

private theorem quasiIso_eqToHom {R : Type u} [CommRing R] {K L : Cochains R} (h : K = L) :
    QuasiIso (eqToHom h) := by
  subst h
  exact inferInstanceAs (QuasiIso (𝟙 K))

section Forms

variable {k : Type u} [CommRing k] {Q : AlgebraReplacementFunctor k} {X : Prestack k}

/-- The whole polynomial diagram has a section of its functorial replacement. -/
private theorem exists_section (P : PolynomialAlgebraDiagram Q X) (j : Families X) :
    ∃ s : P.algebra.obj j ⟶ Q.functor.obj (P.algebra.obj j),
      s ≫ Q.augmentation.app (P.algebra.obj j) = 𝟙 _ := by
  obtain ⟨S, hS⟩ := P.cofibrant (P.algebra ⋙ Q.functor) P.algebra
    (Functor.whiskerLeft P.algebra Q.augmentation)
    (fun j => Q.trivialFibration (P.algebra.obj j)) (𝟙 _)
  exact ⟨S.app j, congrArg (fun a : P.algebra ⟶ P.algebra => a.app j) hS⟩

/-- The map from two-forms of the polynomial algebra to two-forms of the replacement. -/
private theorem quasiIso_toQA_formMap (D : AffineDRSystem Q) (P : PolynomialAlgebraDiagram Q X)
    (j : Families X) {M : SimplicialDRModel (P.algebra.obj j)}
    (g : SimplicialDRMap M (D.forms ((algebraProjection X).obj j)) (P.toQA.app j)) :
    QuasiIso (normalizedFormMap g 2) := by
  rw [quasiIso_normalizedFormMap_iff]
  obtain ⟨s, hs⟩ := exists_section P j
  let B := (algebraProjection X).obj j
  obtain ⟨t, ht⟩ := Q.cofibrant B (Q.functor.obj (Q.functor.obj B)) (Q.functor.obj B)
    (Q.augmentation.app (Q.functor.obj B)) (Q.trivialFibration _) (𝟙 _)
  refine quasiIso_normalizedForms D (P.toQA.app j) ?_ s hs t ht 2
  refine (alg_comp_weak_iff (Q.augmentation.app B) (Q.trivialFibration B).2).1 ?_
  have h : P.toQA.app j ≫ Q.augmentation.app B = P.augmentation.app j :=
    congrArg (fun a : P.algebra ⟶ algebraProjection X => a.app j) P.square
  rw [h]
  exact (P.trivialFibration j).2

private theorem isIso_affineCoefficientFormMap (D : AffineDRSystem Q) (A : SAlg k) :
    IsIso (affineCoefficientFormMap D A) := by
  have h : IsIso (affineFormWeightMap D A) := by
    unfold affineFormWeightMap
    infer_instance
  unfold affineCoefficientFormMap
  infer_instance

end Forms

section Homology

variable {k : Type u} [CommRing k]

private theorem homologyMap_smul' {K L : Cochains k} (c : k) (f : K ⟶ L) (n : ℤ) :
    HomologicalComplex.homologyMap (c • f) n = c • HomologicalComplex.homologyMap f n :=
  ShortComplex.homologyMap_smul ((HomologicalComplex.shortComplexFunctor _ _ n).map f) c

/-- A map which corresponds to the wedge product under an isomorphism of the tensor squares, and
whose source is the image of the skew projector, is an isomorphism. -/
private theorem isIso_of_projector {HE HV HN HW : ModuleCat.{u} k} (a : HE ⟶ HV) (b : HV ⟶ HE)
    (s : HV ⟶ HV) (κ : HV ⟶ HN) (hκ : IsIso κ) (w : HN ⟶ HN) (ω : HN ⟶ HW) (ι : HW ⟶ HN)
    (f : HE ⟶ HW) (c : k) (h₁ : a ≫ b = 𝟙 HE) (h₂ : b ≫ a = c • (𝟙 HV - s)) (h₃ : s ≫ κ = κ ≫ w)
    (h₄ : ι ≫ ω = 𝟙 HW) (h₅ : ω ≫ ι = c • (𝟙 HN - w)) (h₆ : b ≫ f = κ ≫ ω) : IsIso f := by
  refine ⟨ι ≫ inv κ ≫ b, ?_, ?_⟩
  · have h₇ : f = a ≫ κ ≫ ω := by rw [← h₆, reassoc_of% h₁]
    have h₈ : (𝟙 HN - w) ≫ inv κ = inv κ ≫ (𝟙 HV - s) := by
      rw [IsIso.eq_inv_comp, ← Category.assoc, IsIso.comp_inv_eq, Preadditive.comp_sub,
        Preadditive.sub_comp, h₃, Category.comp_id, Category.id_comp]
    calc f ≫ ι ≫ inv κ ≫ b = a ≫ κ ≫ (ω ≫ ι) ≫ inv κ ≫ b := by rw [h₇]; simp only [Category.assoc]
      _ = a ≫ (c • (𝟙 HV - s)) ≫ b := by
        rw [h₅, Linear.smul_comp, Linear.comp_smul, reassoc_of% h₈, IsIso.hom_inv_id_assoc,
          Linear.smul_comp]
      _ = 𝟙 HE := by rw [← h₂, Category.assoc, h₁, Category.comp_id, h₁]
  · rw [Category.assoc, Category.assoc, h₆, IsIso.inv_hom_id_assoc, h₄]

variable {D : DGCat k}

/-- The component of a closed degree-zero morphism of modules. -/
private def comp0 {V W : RightModule k D} (o : D) (α : DGHom k 0 V W) (hα : α ∈ dgCycles k V W) :
    value D o V ⟶ value D o W :=
  moduleComponent ((DGFunctor.homEquivDGCycles k V W).symm ⟨α, hα⟩) (op o)

private theorem ofHom_moduleComponent {V W : RightModule k D} (o : D) (α : V ⟶ W) :
    (Cochain.ofHom (moduleComponent α (op o)) : Cochain (value D o V) (value D o W) 0) =
      α.dgApp (op o) :=
  Cocycle.cochain_ofHom_homOf_eq_coe _

private theorem ofHom_comp0 {V W : RightModule k D} (o : D) (α : DGHom k 0 V W)
    (hα : α ∈ dgCycles k V W) :
    (Cochain.ofHom (comp0 o α hα) : Cochain (value D o V) (value D o W) 0) =
      DGFunctor.dgApp k 0 (op o) α := by
  rw [comp0, ofHom_moduleComponent, DGNatTrans.dgApp_eq_dgClosedHom,
    ← DGFunctor.dgApp_homEquivDGCycles_apply, Equiv.apply_symm_apply]

private theorem homologyMap_eq_of_dgDifferential {V W : RightModule k D} (o : D)
    (f g : value D o V ⟶ value D o W) (α β : DGHom k 0 V W)
    (hf : (Cochain.ofHom f : Cochain (value D o V) (value D o W) 0) = DGFunctor.dgApp k 0 (op o) α)
    (hg : (Cochain.ofHom g : Cochain (value D o V) (value D o W) 0) = DGFunctor.dgApp k 0 (op o) β)
    (h : DGHom k (-1) V W) (hh : dgDifferential k (-1) h = α - β) (n : ℤ) :
    HomologicalComplex.homologyMap f n = HomologicalComplex.homologyMap g n := by
  have h₁ : δ (-1) 0 (DGFunctor.dgApp k (-1) (op o) h :
      Cochain (value D o V) (value D o W) (-1)) = Cochain.ofHom f - Cochain.ofHom g := by
    rw [hf, hg]
    have h₂ := congrArg (DGFunctor.dgApp k 0 (op o)) hh
    rw [map_sub] at h₂
    refine Eq.trans ?_ h₂
    refine Eq.trans ?_ (DGFunctor.dgApp_dgDifferential k h (op o)).symm
    exact (dgDifferential_linearHomComplex k (-1) _).symm
  exact ((Cochain.equivHomotopy f g).symm ⟨_, by rw [h₁, sub_add_cancel]⟩).homologyMap_eq n

private theorem ofHom_comp0_comp {V W X : RightModule k D} (o : D) (α : DGHom k 0 V W)
    (β : DGHom k 0 W X) (hα : α ∈ dgCycles k V W) (hβ : β ∈ dgCycles k W X) :
    (Cochain.ofHom (comp0 o α hα ≫ comp0 o β hβ) : Cochain (value D o V) (value D o X) 0) =
      DGFunctor.dgApp k 0 (op o) (dgComp k α β (add_zero 0)) := by
  rw [Cochain.ofHom_comp, ofHom_comp0, ofHom_comp0]
  refine Eq.trans ?_ (DGFunctor.dgApp_dgComp k α β (add_zero 0) (op o)).symm
  refine Eq.trans ?_ (dgComp_linearHomComplex k _ _ (add_zero 0)).symm
  rw [mul_zero, Int.negOnePow_zero, one_smul]

private theorem ofHom_id_dgApp (o : D) (V : RightModule k D) :
    (Cochain.ofHom (𝟙 (value D o V)) : Cochain (value D o V) (value D o V) 0) =
      DGFunctor.dgApp k 0 (op o) (dgId k V) :=
  (dgId_linearHomComplex k (value D o V)).symm.trans (DGFunctor.dgApp_dgId k V (op o)).symm

private theorem ofHom_smul_sub {K L : Cochains k} (c : k) (f g : K ⟶ L) :
    Cochain.ofHom (c • (f - g)) = c • (Cochain.ofHom f - Cochain.ofHom g) := by
  ext p
  simp

private theorem ofHom_projector (o : D) (c : k) {V : RightModule k D} (α : V ⟶ V) :
    (Cochain.ofHom (c • (𝟙 (value D o V) - moduleComponent α (op o))) :
        Cochain (value D o V) (value D o V) 0) =
      DGFunctor.dgApp k 0 (op o)
        (c • (dgId k V - ((DGFunctor.homEquivDGCycles k V V) α).val)) := by
  have h : (Cochain.ofHom (moduleComponent α (op o)) : Cochain (value D o V) (value D o V) 0) =
      DGFunctor.dgApp k 0 (op o) ((DGFunctor.homEquivDGCycles k V V) α).val := by
    rw [ofHom_moduleComponent, DGNatTrans.dgApp_eq_dgClosedHom,
      ← DGFunctor.dgApp_homEquivDGCycles_apply]
  rw [map_smul, map_sub, ← h, ← ofHom_id_dgApp]
  exact ofHom_smul_sub c _ _

end Homology

section FormsPairing

variable {k : Type u} [CommRing k]

section Skew

variable {B E P : Type u} [CommRing B] [AddCommGroup E] [Module B E] [AddCommGroup P] [Module B P]
  (o : E →ₗ[B] P) (c : B)

/-- The skew tensor attached to two elements. -/
private def skewFun (u v : E) : P ⊗[B] P := c • (o u ⊗ₜ o v - o v ⊗ₜ o u)

private theorem skewFun_swap (u v : E) : skewFun o c v u = -skewFun o c u v := by
  rw [skewFun, skewFun, ← smul_neg, neg_sub]

private theorem skewFun_add (u u' v : E) :
    skewFun o c (u + u') v = skewFun o c u v + skewFun o c u' v := by
  rw [skewFun, skewFun, skewFun, map_add, TensorProduct.add_tmul, TensorProduct.tmul_add,
    ← smul_add]
  congr 1
  abel

private theorem skewFun_smul (b : B) (u v : E) : skewFun o c (b • u) v = b • skewFun o c u v := by
  rw [skewFun, skewFun, map_smul, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, ← smul_sub,
    smul_comm]

/-- The skew tensor as an alternating map. -/
private def skewTensor : AlternatingMap B E (P ⊗[B] P) (Fin 2) where
  toFun v := skewFun o c (v 0) (v 1)
  map_update_add' v i x y := by
    fin_cases i
    · simpa using skewFun_add o c x y (v 1)
    · have h : ∀ x, skewFun o c (v 0) x = -skewFun o c x (v 0) := fun x =>
        skewFun_swap o c x (v 0)
      have h' : skewFun o c (v 0) (x + y) = skewFun o c (v 0) x + skewFun o c (v 0) y := by
        rw [h, h, h, skewFun_add, neg_add]
      simpa using h'
  map_update_smul' v i b x := by
    fin_cases i
    · simpa using skewFun_smul o c b x (v 1)
    · have h : ∀ x, skewFun o c (v 0) x = -skewFun o c x (v 0) := fun x =>
        skewFun_swap o c x (v 0)
      have h' : skewFun o c (v 0) (b • x) = b • skewFun o c (v 0) x := by
        rw [h, h, skewFun_smul, smul_neg]
      simpa using h'
  map_eq_zero_of_eq' v i j h hij := by
    have h' : v 0 = v 1 := by
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact h
      · exact h.symm
      · exact absurd rfl hij
    change skewFun o c (v 0) (v 1) = 0
    rw [h', skewFun, sub_self, smul_zero]

/-- The skew section of the wedge product. -/
private def skewSec : ⋀[B]^2 E →ₗ[B] P ⊗[B] P :=
  exteriorPower.alternatingMapLinearEquiv (skewTensor o c)

private theorem skewSec_ιMulti (v : Fin 2 → E) :
    skewSec o c (exteriorPower.ιMulti B 2 v) = skewFun o c (v 0) (v 1) :=
  exteriorPower.alternatingMapLinearEquiv_apply_ιMulti (skewTensor o c) v

variable {o} (ho : Function.Surjective o) (m : P →ₗ[B] P →ₗ[B] ⋀[B]^2 E)
  (hm : ∀ u v, m (o u) (o v) = exteriorPower.ιMulti B 2 ![u, v])

include ho hm in
private theorem skewSec_lift (x : P ⊗[B] P) :
    skewSec o c (TensorProduct.lift m x) = c • (x - TensorProduct.comm B P P x) := by
  induction x using TensorProduct.inductionOn with
  | tmul x y =>
    obtain ⟨u, rfl⟩ := ho x
    obtain ⟨v, rfl⟩ := ho y
    rw [TensorProduct.lift.tmul, hm, skewSec_ιMulti]
    rfl
  | add x y hx hy =>
    rw [map_add, map_add, map_add, hx, hy, ← smul_add]
    congr 1
    abel

include hm in
private theorem lift_skewSec (hc : 2 * c = 1) (x : ⋀[B]^2 E) :
    TensorProduct.lift m (skewSec o c x) = x := by
  have h : (TensorProduct.lift m).comp (skewSec o c) = LinearMap.id := by
    refine exteriorPower.linearMap_ext (AlternatingMap.ext fun v => ?_)
    have hv : ![v 0, v 1] = v := by
      ext i
      fin_cases i <;> rfl
    change TensorProduct.lift m (skewSec o c (exteriorPower.ιMulti B 2 v)) =
      exteriorPower.ιMulti B 2 v
    rw [skewSec_ιMulti, skewFun, map_smul, map_sub, TensorProduct.lift.tmul,
      TensorProduct.lift.tmul, hm, hm, hv]
    have h₂ : exteriorPower.ιMulti B 2 ![v 1, v 0] = -exteriorPower.ιMulti B 2 v := by
      have h₃ := (exteriorPower.ιMulti B 2).map_swap v (i := 0) (j := 1) (by decide)
      refine Eq.trans ?_ h₃
      congr 1
      ext i
      fin_cases i <;> rfl
    rw [h₂, sub_neg_eq_add, ← two_smul B, smul_smul, mul_comm, hc, one_smul]
  exact LinearMap.congr_fun h x

end Skew

/-- The simplicial module of `p`-forms. -/
private def formS (A : SAlg k) (p : ℕ) : SMod A where
  X := A ⋙ formsFunctor k p
  module n := inferInstanceAs (Module (A.obj n) (⋀[A.obj n]^p (Ω[A.obj n⁄k])))
  tower n := inferInstanceAs (IsScalarTower k (A.obj n) (⋀[A.obj n]^p (Ω[A.obj n⁄k])))
  map_smul f a x := formsMap_smul p (A.map f).hom a x

section Algebra

variable (k) (B : Type u) [CommRing B] [Algebra k B]

/-- The wedge product of one-forms. -/
private def wedgeBil : ⋀[B]^1 (Ω[B⁄k]) →ₗ[B] ⋀[B]^1 (Ω[B⁄k]) →ₗ[B] ⋀[B]^2 (Ω[B⁄k]) :=
  { toFun := fun x =>
      { toFun := wedge k B 1 1 x
        map_add' := fun y z => Subtype.ext (mul_add x.1 y.1 z.1)
        map_smul' := fun b y => Subtype.ext (mul_smul_comm b x.1 y.1) }
    map_add' := fun x y => LinearMap.ext fun z => Subtype.ext (add_mul x.1 y.1 z.1)
    map_smul' := fun b x => LinearMap.ext fun z => Subtype.ext (smul_mul_assoc b x.1 z.1) }

private theorem formsMap_wedge {B C : Type u} [CommRing B] [CommRing C] [Algebra k B] [Algebra k C]
    (f : B →ₐ[k] C) (x y : ⋀[B]^1 (Ω[B⁄k])) :
    formsMap 2 f (wedge k B 1 1 x y) = wedge k C 1 1 (formsMap 1 f x) (formsMap 1 f y) :=
  Subtype.ext (map_mul (ExteriorAlgebra.mapₛₗ f.toRingHom _) x.1 y.1)

/-- A one-form as an element of the first exterior power. -/
private def oneF : Ω[B⁄k] →ₗ[B] ⋀[B]^1 (Ω[B⁄k]) :=
  (exteriorPower.oneEquiv B (Ω[B⁄k])).symm.toLinearMap

private theorem oneF_surjective : Function.Surjective (oneF k B) :=
  (exteriorPower.oneEquiv B (Ω[B⁄k])).symm.surjective

private theorem oneF_eq (u : Ω[B⁄k]) : oneF k B u = exteriorPower.ιMulti B 1 fun _ => u := by
  apply (exteriorPower.oneEquiv B (Ω[B⁄k])).injective
  rw [exteriorPower.oneEquiv_ιMulti]
  exact (exteriorPower.oneEquiv B (Ω[B⁄k])).apply_symm_apply u

private theorem wedge_oneF (u v : Ω[B⁄k]) :
    wedgeBil k B (oneF k B u) (oneF k B v) = exteriorPower.ιMulti B 2 ![u, v] := by
  rw [oneF_eq, oneF_eq]
  refine Subtype.ext ?_
  change (exteriorPower.ιMulti B 1 fun _ => u).1 * (exteriorPower.ιMulti B 1 fun _ => v).1 = _
  simp [exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_apply]

end Algebra

section Simplicial

variable (A : SAlg k)

/-- The wedge product of simplicial one-forms. -/
private def omegaS : LHom (tensorS (formS A 1) (formS A 1)) (formS A 2) :=
  LHom.mk' (fun n => TensorProduct.lift (wedgeBil k (A.obj n))) (fun {m n} g x => by
    change TensorProduct.lift (wedgeBil k (A.obj n)) (tmapAdd (formS A 1) (formS A 1) g x) =
      formsMap 2 (A.map g).hom (TensorProduct.lift (wedgeBil k (A.obj m)) x)
    induction x using TensorProduct.inductionOn with
    | tmul x y =>
      rw [tmapAdd_tmul, TensorProduct.lift.tmul, TensorProduct.lift.tmul]
      exact (formsMap_wedge k (A.map g).hom x y).symm
    | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy])

/-- The skew section of the wedge product of simplicial one-forms, in each degree. -/
private def iotaLin (c : k) (n : SimplexCategoryᵒᵖ) :
    (formS A 2).X.obj n →ₗ[A.obj n] (tensorS (formS A 1) (formS A 1)).X.obj n :=
  skewSec (oneF k (A.obj n)) (algebraMap k (A.obj n) c)

private theorem iotaLin_omegaS (c : k) (n : SimplexCategoryᵒᵖ)
    (x : (tensorS (formS A 1) (formS A 1)).X.obj n) :
    iotaLin A c n ((omegaS A).lin n x) =
      algebraMap k (A.obj n) c • (x - (swapT (formS A 1)).lin n x) :=
  skewSec_lift _ (oneF_surjective k (A.obj n)) (wedgeBil k (A.obj n)) (wedge_oneF k (A.obj n)) x

private theorem omegaS_iotaLin (c : k) (hc : 2 * c = 1) (n : SimplexCategoryᵒᵖ)
    (x : (formS A 2).X.obj n) : (omegaS A).lin n (iotaLin A c n x) = x :=
  lift_skewSec _ (wedgeBil k (A.obj n)) (wedge_oneF k (A.obj n))
    (by rw [← map_ofNat (algebraMap k (A.obj n)) 2, ← map_mul, hc, map_one]) x

/-- The skew section of the wedge product of simplicial one-forms. -/
private def iotaS (c : k) (hc : 2 * c = 1) : LHom (formS A 2) (tensorS (formS A 1) (formS A 1)) :=
  LHom.mk' (iotaLin A c) (fun {m n} g x => by
    let T := tensorS (formS A 1) (formS A 1)
    have key : ∀ y : T.X.obj m, iotaLin A c n ((formS A 2).X.map g ((omegaS A).lin m y)) =
        T.X.map g (iotaLin A c m ((omegaS A).lin m y)) := by
      intro y
      have h₁ : (formS A 2).X.map g ((omegaS A).lin m y) = (omegaS A).lin n (T.X.map g y) :=
        (ConcreteCategory.congr_hom ((omegaS A).map.naturality g) y).symm
      have h₂ : (swapT (formS A 1)).lin n (T.X.map g y) =
          T.X.map g ((swapT (formS A 1)).lin m y) :=
        ConcreteCategory.congr_hom ((swapT (formS A 1)).map.naturality g) y
      rw [h₁, iotaLin_omegaS, iotaLin_omegaS, T.map_smul, map_sub, h₂]
      exact congrArg (· • _) ((A.map g).hom.commutes c).symm
    have h := key (iotaLin A c m x)
    rw [omegaS_iotaLin A c hc] at h
    exact h)

end Simplicial

section Normalized

private theorem nz_tensor_ext {X Y Z : SimplicialObject (ModuleCat.{u} k)}
    {φ ψ : (nzF k).obj X ⊗ (nzF k).obj Y ⟶ (nzF k).obj Z}
    (h : ∀ (p q : ℕ) (x : ((nzF k).obj X).X (-(p : ℤ))) (y : ((nzF k).obj Y).X (-(q : ℤ))),
      cf Z (p + q) rfl (φ.f (-((p + q : ℕ) : ℤ)) (tmul (by omega) x y)) =
        cf Z (p + q) rfl (ψ.f (-((p + q : ℕ) : ℤ)) (tmul (by omega) x y))) : φ = ψ := by
  apply hom_ext_tmul
  intro a b n hab x y
  by_cases ha : 0 < a
  · have := ModuleCat.subsingleton_of_isZero (isZero_nzF X ha)
    rw [Subsingleton.elim x 0, tmul, TensorProduct.zero_tmul, map_zero, map_zero, map_zero]
  by_cases hb : 0 < b
  · have := ModuleCat.subsingleton_of_isZero (isZero_nzF Y hb)
    rw [Subsingleton.elim y 0, tmul, TensorProduct.tmul_zero, map_zero, map_zero, map_zero]
  obtain ⟨p, rfl⟩ : ∃ p : ℕ, -(p : ℤ) = a := ⟨a.natAbs, by omega⟩
  obtain ⟨q, rfl⟩ : ∃ q : ℕ, -(q : ℤ) = b := ⟨b.natAbs, by omega⟩
  obtain rfl : n = -((p + q : ℕ) : ℤ) := by omega
  exact cf_injective Z (p + q) rfl (h p q x y)

variable {A : SAlg k} (F : SimplicialDRModel A) (N : ShuffleAlgebraFunctor k)

/-- The identification of the normalized forms of a de Rham model. -/
private def phi (p : ℕ) : normalizedForms F p ≅ (nzF k).obj (formS A p).X :=
  (nzF k).mapIso (modelIso F p)

private theorem cf_phi (p n : ℕ) (z : (normalizedForms F p).X (-(n : ℤ))) :
    cf (formS A p).X n rfl ((phi F p).hom.f _ z) = formCoefficient F p n z :=
  cf_map (modelIso F p).hom n rfl z

private theorem formPull_eq {m n : SimplexCategoryᵒᵖ} (f : m ⟶ n) (z : formTerm A 1 m) :
    formPull F f z = (formS A 1).X.map f z := by
  have h := ConcreteCategory.congr_hom ((modelIso F 1).hom.naturality f) ((F.termIso 1 m).inv z)
  refine h.trans ?_
  change (formS A 1).X.map f (((F.termIso 1 m).inv ≫ (F.termIso 1 m).hom) z) = _
  rw [Iso.inv_hom_id]
  rfl

/-- The given wedge product is the wedge product of the pairing. -/
private theorem wedge_eq [Algebra ℚ k] (W : NormalizedFormWedge F) :
    ((phi F 1).hom ⊗ₘ (phi F 1).hom) ≫ npair (tensorP (formS A 1) (formS A 1)) N ≫
      (nzF k).map (omegaS A).map = W.map ≫ (phi F 2).hom := by
  refine nz_tensor_ext fun p q x y => ?_
  refine Eq.trans ?_ (Eq.trans (W.normalized p q x y).symm (cf_phi F 2 (p + q) _).symm)
  change cf (formS A 2).X (p + q) rfl (((nzF k).map (omegaS A).map).f _
    ((npair (tensorP (formS A 1) (formS A 1)) N).f _ (((phi F 1).hom ⊗ₘ (phi F 1).hom).f _ _))) = _
  rw [cf_map, tensorHom_tmul, cf_npair, cf_phi, cf_phi]
  have h : ∀ z, (omegaS A).map.app (op ⦋p + q⦌) z = (omegaS A).lin (op ⦋p + q⦌) z := fun _ => rfl
  rw [h, map_sum, formWedgeShuffle]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [formPull_eq, formPull_eq]
  exact map_smul ((omegaS A).map.app (op ⦋p + q⦌)).hom ((-1 : k) ^ inversions s) _

/-- Homogeneous linear maps from the cotangent action formula. -/
private theorem phi_smul {D : DGMod (dga N A)} (e : D.X ⟶ normalizedForms F 1)
    (he : ∀ (p q : ℕ) (a : (dga N A).X.X (-(p : ℤ))) (z : D.X.X (-(q : ℤ))),
      formCoefficient F 1 (p + q) (e.f (-((p + q : ℕ) : ℤ)) (D.smul (by omega) a z)) =
        formScalarShuffle F p q (acf N p rfl a) (formCoefficient F 1 q (e.f (-(q : ℤ)) z)))
    (hD : ∀ n : ℤ, 0 < n → IsZero (D.X.X n)) :
    ((dga N A).X ◁ (e ≫ (phi F 1).hom)) ≫ nact N (formS A 1) =
      D.act ≫ e ≫ (phi F 1).hom := by
  apply hom_ext_tmul
  intro a b n hab x y
  by_cases ha : 0 < a
  · have h₀ : IsZero ((dga N A).X.X a) := (isZero_nzF (A ⋙ toModules k) ha).of_iso
      ((HomologicalComplex.eval _ _ a).mapIso (dgaIso N A))
    have := ModuleCat.subsingleton_of_isZero h₀
    rw [Subsingleton.elim x 0, tmul, TensorProduct.zero_tmul, map_zero, map_zero, map_zero]
  by_cases hb : 0 < b
  · have := ModuleCat.subsingleton_of_isZero (hD b hb)
    rw [Subsingleton.elim y 0, tmul, TensorProduct.tmul_zero, map_zero, map_zero, map_zero]
  obtain ⟨p, rfl⟩ : ∃ p : ℕ, -(p : ℤ) = a := ⟨a.natAbs, by omega⟩
  obtain ⟨q, rfl⟩ : ∃ q : ℕ, -(q : ℤ) = b := ⟨b.natAbs, by omega⟩
  obtain rfl : n = -((p + q : ℕ) : ℤ) := by omega
  refine cf_injective _ (p + q) rfl ?_
  refine Eq.trans ?_ (Eq.trans (he p q x y).symm (cf_phi F 1 (p + q) _).symm)
  change cf (formS A 1).X (p + q) rfl ((nact N (formS A 1)).f _
    (((dga N A).X ◁ (e ≫ (phi F 1).hom)).f _ _)) = _
  rw [whiskerLeft_tmul, cf_nact, formScalarShuffle]
  refine Finset.sum_congr rfl fun s _ => ?_
  refine congrArg ((-1 : k) ^ inversions s • ·) ?_
  rw [formPull_eq]
  have h : cf (formS A 1).X q rfl ((e ≫ (phi F 1).hom).f _ y) =
      formCoefficient F 1 q (e.f _ y) := cf_phi F 1 q (e.f _ y)
  rw [h]

end Normalized

/-- One-forms of an algebra isomorphic to a polynomial algebra are flat. -/
private theorem flat_kaehler_of_mvPolynomial {B G : Type u} [CommRing B] [Algebra k B]
    (e : MvPolynomial G k ≃ₐ[k] B) : Module.Flat B (Ω[B⁄k]) := by
  have h₁ : Algebra.FormallySmooth k B := Algebra.FormallySmooth.of_equiv e
  have h₂ : Module.Projective B (Ω[B⁄k]) := inferInstance
  infer_instance

private theorem flat_formS_one (A : SAlg k) (hA : ∀ n, Module.Flat (A.obj n) (Ω[A.obj n⁄k]))
    (n : SimplexCategoryᵒᵖ) : Module.Flat (A.obj n) ((formS A 1).X.obj n) :=
  have := hA n
  Module.Flat.of_linearEquiv (exteriorPower.oneEquiv (A.obj n) (Ω[A.obj n⁄k]))

end FormsPairing

section Balanced

variable {k : Type u} [CommRing k] {N : ShuffleAlgebraFunctor k} {A : SAlg k}

private theorem actionModel_map {C : RightModule k (coefficientCategory N A)}
    (L : ActionModel (coefficientCategory N A) PUnit.unit C) :
    L.map = (ofRight (D := dga N A) C).act := by
  apply hom_ext_tmul
  intro p q n h a m
  refine (L.normalized p q n h a m).trans ?_
  exact (ofRight_smul (D := dga N A) C h a m).symm

private theorem relation_eq {C : RightModule k (coefficientCategory N A)}
    (L : ActionModel (coefficientCategory N A) PUnit.unit C) :
    relationLeft (coefficientCategory N A) PUnit.unit (N := C) L =
        relL (ofRight (D := dga N A) C) (ofRight (D := dga N A) C) ∧
      relationRight (coefficientCategory N A) PUnit.unit (M := C) L =
        relR (ofRight (D := dga N A) C) (ofRight (D := dga N A) C) := by
  unfold relationLeft relationRight rightAction
  rw [actionModel_map L]
  exact ⟨rfl, rfl⟩

private theorem exists_coequalizerIso {W V : Cochains k} (r₁ r₂ s₁ s₂ : W ⟶ V) (h₁ : r₁ = s₁)
    (h₂ : r₂ = s₂) : ∃ e : coequalizer r₁ r₂ ⟶ coequalizer s₁ s₂, IsIso e ∧
      coequalizer.π r₁ r₂ ≫ e = coequalizer.π s₁ s₂ := by
  subst h₁ h₂
  exact ⟨𝟙 _, inferInstance, Category.comp_id _⟩

/-- The two models of the balanced tensor square agree. -/
private theorem exists_tensIso {C : RightModule k (coefficientCategory N A)}
    (L : ActionModel (coefficientCategory N A) PUnit.unit C) :
    ∃ e : balancedTensor (coefficientCategory N A) PUnit.unit L L ⟶
        tens (ofRight (D := dga N A) C) (ofRight (D := dga N A) C),
      IsIso e ∧ quotientMap (coefficientCategory N A) PUnit.unit L L ≫ e =
        tensπ (ofRight (D := dga N A) C) (ofRight (D := dga N A) C) :=
  exists_coequalizerIso _ _ _ _ (relation_eq L).1 (relation_eq L).2

private theorem isIso_tensMap {D : DGAlgebra k} (Y : DGMod D) {X X' : DGMod D} (f : DGMod.Hom X X')
    (hf : IsIso f.map) : IsIso (tensMap Y f) := by
  let g : DGMod.Hom X' X :=
    { map := inv f.map
      comm := by
        rw [← cancel_mono f.map, Category.assoc, Category.assoc, IsIso.inv_hom_id, Category.comp_id,
          ← f.comm, ← MonoidalCategory.whiskerLeft_comp_assoc, IsIso.inv_hom_id,
          MonoidalCategory.whiskerLeft_id, Category.id_comp] }
  refine ⟨tensMap Y g, ?_, ?_⟩
  · apply tens_hom_ext
    rw [tensπ_map_assoc, tensπ_map, ← MonoidalCategory.whiskerLeft_comp_assoc, Category.comp_id]
    change (Y.X ◁ (f.map ≫ inv f.map)) ≫ _ = _
    rw [IsIso.hom_inv_id, MonoidalCategory.whiskerLeft_id, Category.id_comp]
  · apply tens_hom_ext
    rw [tensπ_map_assoc, tensπ_map, ← MonoidalCategory.whiskerLeft_comp_assoc, Category.comp_id]
    change (Y.X ◁ (inv f.map ≫ f.map)) ≫ _ = _
    rw [IsIso.inv_hom_id, MonoidalCategory.whiskerLeft_id, Category.id_comp]

variable [Algebra ℚ k] {F : SimplicialDRModel A}

/-- The balanced tensor square of the cotangent module computes the normalized tensor square of the
simplicial module of one-forms. -/
private theorem exists_tensorSquare (hA : ∀ n, Module.Flat (A.obj n) (Ω[A.obj n⁄k]))
    (M : PolynomialExteriorModule N A F) :
    ∃ K : balancedTensor (coefficientCategory N A) PUnit.unit (M.tensor.action M.cotangent.obj)
        (M.tensor.action M.cotangent.obj) ⟶ (nzF k).obj (tensorS (formS A 1) (formS A 1)).X,
      QuasiIso K ∧ quotientMap (coefficientCategory N A) PUnit.unit
        (M.tensor.action M.cotangent.obj) (M.tensor.action M.cotangent.obj) ≫ K =
          ((M.cotangentValue.hom ≫ (phi F 1).hom) ⊗ₘ (M.cotangentValue.hom ≫ (phi F 1).hom)) ≫
            npair (tensorP (formS A 1) (formS A 1)) N := by
  let C : RightModule k (algebraCategory (dga N A)) := M.cotangent.obj
  have hC : IsCofibrantModule C := M.cotangent.property
  let c : DGMod.Hom (ofRight C) (nmod N (formS A 1)) :=
    { map := M.cotangentValue.hom ≫ (phi F 1).hom
      comm := phi_smul F N (D := ofRight C) M.cotangentValue.hom
        (fun p q a z => by
          rw [ofRight_smul]
          exact M.cotangentAction p q a z)
        (fun n hn => (isZero_nzF (F.forms 1) hn).of_iso
          ((HomologicalComplex.eval _ _ n).mapIso M.cotangentValue)) }
  have hc : IsIso c.map := inferInstanceAs (IsIso (M.cotangentValue.hom ≫ (phi F 1).hom))
  obtain ⟨e, he, hqe⟩ := exists_tensIso (N := N) (A := A) (M.tensor.action M.cotangent.obj)
  have h₁ := isIso_tensMap (ofRight C) c hc
  have h₂ := kap_quasiIso N C hC c hc (flat_formS_one A hA) (formS A 1)
  refine ⟨e ≫ tensMap (ofRight C) c ≫ kap N c (formS A 1), quasiIso_comp _ _, ?_⟩
  rw [reassoc_of% hqe]
  refine (tensπ_map_assoc (ofRight C) c _).trans ?_
  rw [tensπ_kap, tensorHom_def', Category.assoc]
  rfl

end Balanced

section Projector

private theorem two_mul_half (k : Type u) [CommRing k] [Algebra ℚ k] :
    2 * algebraMap ℚ k (1 / 2) = 1 := by
  rw [← map_ofNat (algebraMap ℚ k) 2, ← map_mul]
  norm_num

-- The map from a balanced exterior module to normalized two-forms is a quasi-isomorphism when the
-- one-forms are termwise flat.
theorem quasiIso_formMap_of_flat {k : Type u} [CommRing k] [Algebra ℚ k]
    {N : ShuffleAlgebraFunctor k} {A : SAlg k} {F : SimplicialDRModel A}
    (M : PolynomialExteriorModule N A F) (hA : ∀ n, Module.Flat (A.obj n) (Ω[A.obj n⁄k])) :
    QuasiIso M.formMap := by
  let D := coefficientCategory N A
  let o : D := PUnit.unit
  let V := (M.tensor.functor.obj (M.cotangent, M.cotangent)).obj
  let E := M.exterior.module.obj
  let κ : k := algebraMap ℚ k (1 / 2)
  have hκ : 2 * κ = 1 := two_mul_half k
  obtain ⟨K, hK, hqK⟩ := exists_tensorSquare hA M
  let q := quotientMap D o (M.tensor.action M.cotangent.obj) (M.tensor.action M.cotangent.obj)
  let cmp := (M.tensor.value M.cotangent M.cotangent).comparison
  let pc : value D o V ⟶ value D o E := comp0 o M.exterior.projection M.exterior.projection_closed
  let ic : value D o E ⟶ value D o V := comp0 o M.exterior.inclusion M.exterior.inclusion_closed
  let sy : value D o V ⟶ value D o V :=
    moduleComponent (M.coherence.symmetry M.cotangent M.cotangent).hom (op o)
  let ω := (nzF k).map (omegaS A).map
  let ι := (nzF k).map (iotaS A κ hκ).map
  let w := (nzF k).map (swapT (formS A 1)).map
  have hq : Epi (q ≫ cmp.inv) := by
    have : Epi q := inferInstanceAs (Epi (coequalizer.π _ _))
    infer_instance
  -- the exchange map
  have h₃ : sy ≫ cmp.hom ≫ K = (cmp.hom ≫ K) ≫ w := by
    rw [← cancel_epi (q ≫ cmp.inv)]
    have h : q ≫ cmp.inv ≫ sy ≫ cmp.hom = (β_ _ _).hom ≫ q :=
      M.coherence.symmetry_normalized M.cotangent M.cotangent
    have h' : (q ≫ cmp.inv) ≫ sy ≫ cmp.hom ≫ K = (q ≫ cmp.inv ≫ sy ≫ cmp.hom) ≫ K := by
      simp only [Category.assoc]
    have h'' : (q ≫ cmp.inv) ≫ (cmp.hom ≫ K) ≫ w = (q ≫ K) ≫ w := by
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [h', h, h'', Category.assoc, hqK, ← BraidedCategory.braiding_naturality_assoc,
      ← npair_swapT, Category.assoc]
  -- the wedge product
  have h₆ : pc ≫ M.formMap ≫ (phi F 2).hom = (cmp.hom ≫ K) ≫ ω := by
    rw [← cancel_epi (q ≫ cmp.inv)]
    have h : q ≫ cmp.inv ≫ pc ≫ M.formMap =
        (M.cotangentValue.hom ⊗ₘ M.cotangentValue.hom) ≫ M.wedge.map := M.balanced
    have h' : (q ≫ cmp.inv) ≫ pc ≫ M.formMap ≫ (phi F 2).hom =
        (q ≫ cmp.inv ≫ pc ≫ M.formMap) ≫ (phi F 2).hom := by
      simp only [Category.assoc]
    have h'' : (q ≫ cmp.inv) ≫ (cmp.hom ≫ K) ≫ ω = (q ≫ K) ≫ ω := by
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [h', h, h'', Category.assoc, hqK, ← wedge_eq F N M.wedge, tensorHom_comp_tensorHom_assoc,
      Category.assoc]
  have h₄ : ι ≫ ω = 𝟙 _ := by
    have h : (iotaS A κ hκ).map ≫ (omegaS A).map = 𝟙 (formS A 2).X := by
      ext n x
      exact omegaS_iotaLin A κ hκ n x
    exact ((nzF k).map_comp _ _).symm.trans ((congrArg _ h).trans ((nzF k).map_id _))
  have h₅ : ω ≫ ι = κ • (𝟙 _ - w) := by
    apply HomologicalComplex.hom_ext
    intro n
    ext x
    refine nz_ext fun p hp => ?_
    let y := cf (tensorS (formS A 1) (formS A 1)).X p hp x
    have h₁ : cf (tensorS (formS A 1) (formS A 1)).X p hp (ι.f n (ω.f n x)) =
        algebraMap k (A.obj (op ⦋p⦌)) κ • (y - (swapT (formS A 1)).lin (op ⦋p⦌) y) := by
      rw [cf_map, cf_map]
      exact iotaLin_omegaS A κ (op ⦋p⦌) y
    have h₂ : cf (tensorS (formS A 1) (formS A 1)).X p hp (κ • (x - w.f n x)) =
        κ • (y - (swapT (formS A 1)).lin (op ⦋p⦌) y) := by
      rw [map_smul, map_sub, cf_map]
      rfl
    refine h₁.trans (Eq.trans ?_ h₂.symm)
    exact IsScalarTower.algebraMap_smul (A.obj (op ⦋p⦌)) κ _
  have key : ∀ n, IsIso (HomologicalComplex.homologyMap (M.formMap ≫ (phi F 2).hom) n) := by
    intro n
    have h₁ : HomologicalComplex.homologyMap (ic ≫ pc) n = HomologicalComplex.homologyMap (𝟙 _) n :=
      homologyMap_eq_of_dgDifferential o _ _ _ _ (ofHom_comp0_comp o _ _ _ _)
        (ofHom_id_dgApp o E) M.exterior.section_homotopy M.exterior.section_identity n
    have h₂ : HomologicalComplex.homologyMap (pc ≫ ic) n =
        HomologicalComplex.homologyMap (κ • (𝟙 _ - sy)) n :=
      homologyMap_eq_of_dgDifferential o _ _ _ _ (ofHom_comp0_comp o _ _ _ _)
        (ofHom_projector o κ (M.coherence.symmetry M.cotangent M.cotangent).hom)
        M.exterior.projector_homotopy M.exterior.projector_identity n
    have hKn : IsIso (HomologicalComplex.homologyMap (cmp.hom ≫ K) n) := inferInstance
    refine isIso_of_projector (HomologicalComplex.homologyMap ic n)
      (HomologicalComplex.homologyMap pc n) (HomologicalComplex.homologyMap sy n)
      (HomologicalComplex.homologyMap (cmp.hom ≫ K) n) hKn (HomologicalComplex.homologyMap w n)
      (HomologicalComplex.homologyMap ω n) (HomologicalComplex.homologyMap ι n) _ κ
      ?_ ?_ ?_ ?_ ?_ ?_
    · rw [← HomologicalComplex.homologyMap_comp, h₁, HomologicalComplex.homologyMap_id]
    · rw [← HomologicalComplex.homologyMap_comp, h₂, homologyMap_smul',
        HomologicalComplex.homologyMap_sub, HomologicalComplex.homologyMap_id]
    · rw [← HomologicalComplex.homologyMap_comp, h₃, HomologicalComplex.homologyMap_comp]
    · rw [← HomologicalComplex.homologyMap_comp, h₄, HomologicalComplex.homologyMap_id]
    · rw [← HomologicalComplex.homologyMap_comp, h₅, homologyMap_smul',
        HomologicalComplex.homologyMap_sub, HomologicalComplex.homologyMap_id]
    · rw [← HomologicalComplex.homologyMap_comp, h₆, HomologicalComplex.homologyMap_comp]
  have h : QuasiIso (M.formMap ≫ (phi F 2).hom) := by
    rw [quasiIso_iff]
    intro n
    rw [quasiIsoAt_iff_isIso_homologyMap]
    exact key n
  exact quasiIso_of_comp_right _ (phi F 2).hom

end Projector

end MathlibExt.AlgebraicGeometry.PolynomialExteriorComparison

namespace WantedExt.AlgebraicGeometry.DerivedNormalizedGlobalExteriorWanted

open MathlibExt.AlgebraicGeometry.PolynomialExteriorComparison

/-- The exact QQ to QA balanced generator comparison is a source affine theorem. -/
theorem native_polynomial_exterior_toQA_quasiIso (k : Type u) [CommRing k]
    [Algebra ℚ k] (Q : AlgebraReplacementFunctor k) (N : ShuffleAlgebraFunctor k)
    (D : AffineDRSystem Q) (X : DerivedStack Q)
    (P : PolynomialAlgebraDiagram Q (affineParameterPrestack Q X.functor))
    (S : PolynomialExteriorSpan (N := N) D P) : ∀ j, QuasiIso ((polynomialToQA S).app j) := by
  intro j
  have h₁ : QuasiIso (S.formComparison.app j) := by
    rw [S.formComparison_normalized j]
    have h₂ := quasiIso_largeCochainLift k _ (quasiIso_formMap_of_flat (S.modules j)
      (fun n => flat_kaehler_of_mvPolynomial (P.polynomial j n)))
    have h₃ := quasiIso_eqToHom (congrArg
      (fun V : AffineModulePoint N => (largeCochainLift k).obj V.value) (S.polynomialObject j))
    have h₄ := quasiIso_eqToHom (S.formObject j).symm
    exact quasiIso_comp _ _
  have h₂ : QuasiIso (S.toQA.app j) := by
    rw [S.toQA_normalized j]
    have h₂ := quasiIso_largeCochainLift k _ (quasiIso_toQA_formMap D P j (S.qaForms j))
    have h₃ := quasiIso_eqToHom (S.formObject j)
    have h₄ := isIso_affineCoefficientFormMap D
      ((algebraProjection (affineParameterPrestack Q X.functor)).obj j)
    exact quasiIso_comp _ _
  exact quasiIso_comp _ _

end WantedExt.AlgebraicGeometry.DerivedNormalizedGlobalExteriorWanted
