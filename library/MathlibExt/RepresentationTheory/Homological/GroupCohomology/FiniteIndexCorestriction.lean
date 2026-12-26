/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`Mathlib/RepresentationTheory/Homological/Resolution.lean` (Mathlib):
Copyright (c) 2022 Amelia Livingston. All rights reserved.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: Amelia Livingston
-/

module

public import Mathlib.RepresentationTheory.FiniteIndex
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Shapiro
import Mathlib.Algebra.Homology.LinearYonedaObj
import Mathlib.CategoryTheory.Abelian.Projective.Ext

/-!
# Corestriction for subgroups of finite index

Let `k` be a commutative ring, `G` a group, `H ≤ G` a subgroup and `A` a `k`-linear
`G`-representation. This file makes Shapiro's isomorphism
`groupCohomology.coindIso B n : Hⁿ(G, Coind_H^G B) ≅ Hⁿ(H, B)` explicit on inhomogeneous
cochains and uses it to define the corestriction for subgroups of finite index.

## Main results

* `CategoryTheory.ProjectiveResolution.isoExt_inv_comp_isoExt_hom`: for two projective
  resolutions `P`, `Q` of `X` and a chain map `φ : Q ⟶ P` over `𝟙 X`, the comparison
  `Hⁿ(Hom(P, Y)) ≅ Extⁿ(X, Y) ≅ Hⁿ(Hom(Q, Y))` is the map induced by `φ`.
* `groupCohomology.coindIso_hom_eq`: Shapiro's isomorphism is `groupCohomology.map H.subtype ε n`
  for the counit `ε : Res_H(Coind_H^G B) ⟶ B`, `x ↦ x(1)`, of `Res_H ⊣ Coind_H^G`; on cochains,
  `x ↦ (h ↦ x(h)(1))`.
* `Rep.resCoindUnit_comp_coindResCounit`: for `H` of finite index, the unit
  `A ⟶ Coind_H^G(Res_H A)` followed by the counit `Coind_H^G(Res_H A) ⟶ A` is `(G : H) • 𝟙 A`.
* `groupCohomology.map_subtype_eq_map_unit_comp_coindIso`: restriction is the map induced by the
  unit followed by Shapiro's isomorphism.
* `groupCohomology.cor`: the corestriction `Hⁿ(H, Res_H A) ⟶ Hⁿ(G, A)`, natural in `A`
  (`groupCohomology.cor_naturality`).
* `groupCohomology.map_subtype_comp_cor`: corestriction after restriction is multiplication by
  the index.
* `groupCohomology.card_smul_eq_zero`: for finite `G`, `|G|` kills `Hⁿ(G, A)` for `n ≥ 1`.
* `groupCohomology.isZero_of_bijective_card_smul`: for finite `G`, if multiplication by `|G|` is
  bijective on `A`, then `Hⁿ(G, A) = 0` for `n ≥ 1`.

## Scope

The corestriction is defined for an abstract group `G` and a subgroup `H` of finite index, with
the counit of `Rep.coindResAdjunction` (which takes a `DecidableRel (QuotientGroup.rightRel H)`
instance; `groupCohomology.map_subtype_comp_cor` holds for every such instance). Not proved here:
that `groupCohomology.cor` is the norm `A^H → A^G` in degree `0`; its independence of the
decidability instance; any statement on Tate cohomology or profinite groups; and the form of
NSW (1.6.2) whose hypothesis is that multiplication by each prime dividing `|G|` is bijective
(here the hypothesis is that multiplication by `|G|` is bijective, and only degrees `n ≥ 1` of
ordinary cohomology are covered).

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., electronic
  edition 2.3: Chapter I, §5, 4. Corestriction, p. 47; Corollary (1.5.7), p. 51;
  Proposition (1.6.2), p. 60; the maps `i`, `ν` and Proposition (1.6.5), pp. 63–64.
* J. S. Milne, *Class Field Theory*, version 4.03: Chapter II, Example 1.29, Proposition 1.30
  and Corollary 1.31, p. 70.
-/

@[expose] public section

universe u

open CategoryTheory Opposite Finsupp

namespace CategoryTheory.ProjectiveResolution

variable {R : Type*} [Ring R] {C : Type*} [Category C] [Abelian C] [Linear R C]
  [EnoughProjectives C]

/-- The cochain map `Hom(P, Y) ⟶ Hom(Q, Y)` given by precomposition with a chain map
`φ : Q ⟶ P`. -/
noncomputable abbrev linearYonedaObjMap {Q P : ChainComplex C ℕ} (φ : Q ⟶ P) (Y : C) :
    P.linearYonedaObj R Y ⟶ Q.linearYonedaObj R Y :=
  (HomologicalComplex.unopFunctor _ _).map
    ((((linearYoneda R C).obj Y).rightOp.mapHomologicalComplex _).map φ).op

/-- Let `C` be an `R`-linear abelian category with enough projectives, `P` and `Q` projective
resolutions of an object `X` of `C`, and `φ : Q ⟶ P` a chain map lifting `𝟙 X` in degree `0`.
Then for every object `Y` and every `n`, the composite
`Hⁿ(Hom(P, Y)) ≅ Extⁿ(X, Y) ≅ Hⁿ(Hom(Q, Y))` of the isomorphisms
`ProjectiveResolution.isoExt` is the map induced on cohomology by precomposition with `φ`. -/
@[reassoc]
theorem isoExt_inv_comp_isoExt_hom {X : C} (P Q : ProjectiveResolution X)
    (φ : Q.complex ⟶ P.complex) (hφ : φ.f 0 ≫ P.π.f 0 = Q.π.f 0) (n : ℕ) (Y : C) :
    (P.isoExt (R := R) n Y).inv ≫ (Q.isoExt n Y).hom =
      HomologicalComplex.homologyMap (linearYonedaObjMap (R := R) φ Y) n := by
  set F := ((linearYoneda R C).obj Y).rightOp
  have h := ProjectiveResolution.isoLeftDerivedObj_hom_naturality (𝟙 X) Q P φ
    (by erw [Category.comp_id]; exact hφ) F n
  rw [CategoryTheory.Functor.map_id, Category.id_comp] at h
  have h2 := HomologicalComplex.homologyOp_hom_naturality (linearYonedaObjMap (R := R) φ Y) n
  apply Quiver.Hom.op_inj
  change (HomologicalComplex.homologyOp (Q.complex.linearYonedaObj R Y) n).inv ≫
    (Q.isoLeftDerivedObj F n).inv ≫ (P.isoLeftDerivedObj F n).hom ≫
    (HomologicalComplex.homologyOp (P.complex.linearYonedaObj R Y) n).hom = _
  have h' : (Q.isoLeftDerivedObj F n).inv ≫ (P.isoLeftDerivedObj F n).hom =
      HomologicalComplex.homologyMap ((HomologicalComplex.opFunctor (ModuleCat R)
        (ComplexShape.up ℕ)).map (linearYonedaObjMap (R := R) φ Y).op) n := by
    rw [h, Iso.inv_hom_id_assoc]
    rfl
  erw [reassoc_of% h', h2, Iso.inv_hom_id_assoc]

end CategoryTheory.ProjectiveResolution

namespace CategoryTheory.ProjectiveResolution.NativeExtComparison

open CategoryTheory.Limits HomologicalComplex CochainComplex.HomComplex

universe v w

variable {C : Type u} [Category.{v} C] [Abelian C]
  (R : Type w) [Ring R] [Linear R C]
  {X : C} (P : ProjectiveResolution X) (Y : C) (n : ℕ)

private noncomputable abbrev K := P.complex.linearYonedaObj R Y

private noncomputable abbrev Z :=
  CochainComplex.linearHomComplex R P.cochainComplex
    ((CochainComplex.singleFunctor C 0).obj Y)

private noncomputable abbrev D :=
  CochainComplex.HomComplex.linearLeftHomologyData R P.cochainComplex
    ((CochainComplex.singleFunctor C 0).obj Y) (n : ℤ)

private noncomputable abbrev I : (K R P Y).extend ComplexShape.embeddingUpNat ≅ Z R P Y :=
  P.complex.extendLinearYonedaObjIso R Y

private noncomputable abbrev J : (K R P Y).cycles n ≅
    ((K R P Y).extend ComplexShape.embeddingUpNat).cycles (n : ℤ) :=
  ((K R P Y).extendCyclesIso ComplexShape.embeddingUpNat rfl).symm

private noncomputable def cycleComparison : (K R P Y).cycles n ⟶ (D R P Y n).K :=
  (J R P Y n).hom ≫ cyclesMap (I R P Y).hom (n : ℤ) ≫ (D R P Y n).cyclesIso.hom

private theorem cycleComparison_i :
    cycleComparison R P Y n ≫ (D R P Y n).i =
      (K R P Y).iCycles n ≫
        ((K R P Y).extendXIso ComplexShape.embeddingUpNat rfl).inv ≫
          (I R P Y).hom.f (n : ℤ) := by
  simp only [cycleComparison, Category.assoc, ShortComplex.LeftHomologyData.cyclesIso_hom_comp_i]
  change ((K R P Y).extendCyclesIso ComplexShape.embeddingUpNat rfl).inv ≫
      cyclesMap (I R P Y).hom (n : ℤ) ≫ (Z R P Y).iCycles (n : ℤ) = _
  rw [cyclesMap_i]
  exact extendCyclesIso_inv_iCycles_assoc (K R P Y) ComplexShape.embeddingUpNat
    (show ComplexShape.embeddingUpNat.f n = (n : ℤ) from rfl) ((I R P Y).hom.f (n : ℤ))

private theorem comparisonComponent :
    ((K R P Y).extendXIso ComplexShape.embeddingUpNat rfl).inv ≫ (I R P Y).hom.f (n : ℤ) =
      (P.complex.linearYonedaObjXIso R Y (n : ℤ) n rfl).hom := by
  let e := ComplexShape.embeddingUpNat
  let L := (Z R P Y).restriction e
  let g : K R P Y ⟶ L := (P.complex.linearYonedaObjIso R Y).hom
  have h : e.f n = (n : ℤ) := rfl
  let a := (K R P Y).extendXIso e h
  let b := L.extendXIso e h
  change a.inv ≫ (extendMap g e).f (n : ℤ) ≫ ((Z R P Y).ιStupidTrunc e).f (n : ℤ) = _
  erw [extendMap_f g e h, ιStupidTrunc_f, ιStupidTruncf_eq (Z R P Y) e n]
  change a.inv ≫ (a.hom ≫ g.f n ≫ b.inv) ≫ b.hom = _
  simp only [Category.assoc, Iso.inv_hom_id, Iso.inv_hom_id_assoc, Category.comp_id]
  rfl

private theorem cycleComparison_π :
    (K R P Y).homologyπ n ≫ (P.complex.linearYonedaObjHomologyIso R Y (n : ℤ) n rfl).hom =
      cycleComparison R P Y n ≫ (D R P Y n).π := by
  simp only [ChainComplex.linearYonedaObjHomologyIso, Iso.trans_hom, Iso.symm_hom,
    homologyMapIso_hom, homologyπ_extendHomologyIso_inv_assoc,
    homologyπ_naturality_assoc]
  rw [cycleComparison, Category.assoc, Category.assoc,
    ← (D R P Y n).homologyπ_comp_homologyIso_hom]
  rfl

private noncomputable abbrev cycleRepresentative (z : (K R P Y).cycles n) :
    P.complex.X n ⟶ Y := (K R P Y).iCycles n z

private def comparisonSign : ℤˣ := (((n : ℤ) * (n + 1)) / 2).negOnePow

private theorem comparisonInv_apply [HasExt.{v} C] (z : (K R P Y).cycles n) :
    ∃ hf : P.complex.d (n + 1) n ≫
        ((comparisonSign n : ℤ) • cycleRepresentative R P Y n z) = 0,
      (P.extIsoHomologyLinearYonedaObj (R := R) Y n).inv ((K R P Y).homologyπ n z) =
        P.extMk ((comparisonSign n : ℤ) • cycleRepresentative R P Y n z) (n + 1) rfl hf := by
  let f := cycleRepresentative R P Y n z
  have hf : P.complex.d (n + 1) n ≫ f = 0 := by
    have h := congrArg (fun g : (K R P Y).cycles n ⟶ (K R P Y).X (n + 1) => g z)
      ((K R P Y).iCycles_d n (n + 1))
    exact h
  refine ⟨?_, ?_⟩
  · change P.complex.d (n + 1) n ≫ ((comparisonSign n : ℤ) • f) = 0
    rw [Preadditive.comp_zsmul, hf, zsmul_zero]
  have hπ := congrArg (fun g : (K R P Y).cycles n ⟶ (D R P Y n).H => g z)
    (cycleComparison_π R P Y n)
  change (P.complex.linearYonedaObjHomologyIso R Y (n : ℤ) n rfl).hom
      ((K R P Y).homologyπ n z) = (D R P Y n).π (cycleComparison R P Y n z) at hπ
  change P.extEquivCohomologyClass.symm
      ((P.complex.linearYonedaObjHomologyIso R Y (n : ℤ) n rfl).hom
        ((K R P Y).homologyπ n z)) = _
  rw [hπ, ProjectiveResolution.extMk]
  refine congrArg (fun c => P.extEquivCohomologyClass.symm (CohomologyClass.mk c)) ?_
  apply Cocycle.ext
  have hi' : cycleComparison R P Y n ≫ (D R P Y n).i =
      (K R P Y).iCycles n ≫ (P.complex.linearYonedaObjXIso R Y (n : ℤ) n rfl).hom := by
    rw [cycleComparison_i, comparisonComponent]
    rfl
  have hi := congrArg (fun g : (K R P Y).cycles n ⟶ (Z R P Y).X (n : ℤ) => g z) hi'
  let c : Cocycle P.cochainComplex ((CochainComplex.singleFunctor C 0).obj Y) (n : ℤ) :=
    cycleComparison R P Y n z
  change (c : Cochain P.cochainComplex ((CochainComplex.singleFunctor C 0).obj Y) (n : ℤ)) =
    (P.complex.linearYonedaObjXIso R Y (n : ℤ) n rfl).hom f at hi
  change (c : Cochain P.cochainComplex ((CochainComplex.singleFunctor C 0).obj Y) (n : ℤ)) = _
  rw [hi, P.complex.linearYonedaObjXIso_hom_apply R Y (-(n : ℤ)) (n : ℤ) n f rfl
    (neg_add_cancel _), Cocycle.toSingleMk_coe]
  simp only [Preadditive.comp_zsmul, Cochain.toSingleMk_smul, Units.smul_def,
    comparisonSign, ProjectiveResolution.cochainComplexXIso]
  rfl

private theorem cycleRepresentative_naturality (Q : ProjectiveResolution X)
    (φ : Q.complex ⟶ P.complex) (z : (K R P Y).cycles n) :
    cycleRepresentative R Q Y n (cyclesMap (linearYonedaObjMap (R := R) φ Y) n z) =
      φ.f n ≫ cycleRepresentative R P Y n z := by
  have h := congrArg (fun f : (K R P Y).cycles n ⟶ (K R Q Y).X n => f z)
    (cyclesMap_i (linearYonedaObjMap (R := R) φ Y) n)
  exact h

private theorem comparisonInv_naturality [HasExt.{v} C] (Q : ProjectiveResolution X)
    (φ : ProjectiveResolution.Hom Q P (𝟙 X)) :
    (P.extIsoHomologyLinearYonedaObj (R := R) Y n).inv =
      homologyMap (linearYonedaObjMap (R := R) φ.hom Y) n ≫
        (Q.extIsoHomologyLinearYonedaObj (R := R) Y n).inv := by
  let g := linearYonedaObjMap (R := R) φ.hom Y
  rw [← cancel_epi ((K R P Y).homologyπ n)]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  have hπ := congrArg (fun f : (K R P Y).cycles n ⟶ (K R Q Y).homology n => f z)
    (homologyπ_naturality g n)
  change homologyMap g n ((K R P Y).homologyπ n z) =
    (K R Q Y).homologyπ n (cyclesMap g n z) at hπ
  change (P.extIsoHomologyLinearYonedaObj (R := R) Y n).inv ((K R P Y).homologyπ n z) =
    (Q.extIsoHomologyLinearYonedaObj (R := R) Y n).inv (homologyMap g n ((K R P Y).homologyπ n z))
  obtain ⟨hp, hp'⟩ := comparisonInv_apply R P Y n z
  obtain ⟨hq, hq'⟩ := comparisonInv_apply R Q Y n (cyclesMap g n z)
  rw [hp', hπ, hq']
  have hc := P.mk₀_comp_extMk _ (n + 1) rfl hp φ
  rw [Abelian.Ext.mk₀_id_comp] at hc
  have he : φ.hom.f n ≫ ((comparisonSign n : ℤ) • cycleRepresentative R P Y n z) =
    (comparisonSign n : ℤ) • cycleRepresentative R Q Y n (cyclesMap g n z) := by
    rw [Preadditive.comp_zsmul, cycleRepresentative_naturality R P Y n Q φ.hom z]
  refine hc.trans ?_
  generalize f_eq : ((comparisonSign n : ℤ) • cycleRepresentative R Q Y n (cyclesMap g n z)) = f at hq he ⊢
  subst f
  congr 1

-- Both resolutions use the same sign in degree `n`; the comparison uses the given lift.
private theorem inv_comp_hom [HasExt.{v} C] (Q : ProjectiveResolution X)
    (φ : Q.complex ⟶ P.complex) (hφ : φ.f 0 ≫ P.π.f 0 = Q.π.f 0) :
    (P.extIsoHomologyLinearYonedaObj (R := R) Y n).inv ≫
      (Q.extIsoHomologyLinearYonedaObj (R := R) Y n).hom =
        homologyMap (linearYonedaObjMap (R := R) φ Y) n := by
  let f : ProjectiveResolution.Hom Q P (𝟙 X) :=
    ⟨φ, by simpa only [Functor.map_id, HomologicalComplex.id_f, Category.comp_id] using hφ⟩
  have h := comparisonInv_naturality R P Y n Q f
  rw [h]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rfl

end CategoryTheory.ProjectiveResolution.NativeExtComparison

namespace Rep

variable {k : Type u} [CommRing k]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The inverse of `Rep.diagonalSuccIsoFree k G m` sends the basis element `g·(f₀, ..., fₘ₋₁)`
to `(g, g f₀, g f₀ f₁, ..., g f₀ ⋯ fₘ₋₁)`. -/
lemma diagonalSuccIsoFree_inv_hom_single {G : Type u} [Group G] (m : ℕ) (f : Fin m → G) (g : G)
    (r : k) : (diagonalSuccIsoFree k G m).inv.hom (single f (MonoidAlgebra.single g r)) =
      MonoidAlgebra.single (g • Fin.partialProd f) r := by
  simp only [diagonalSuccIsoFree, diagonalSuccIsoTensorTrivial, Iso.trans_inv, Rep.hom_comp,
    Representation.IntertwiningMap.comp_apply]
  have step1 : (Hom.hom (leftRegularTensorTrivialIsoFree k G (Fin m → G)).inv)
      (single f (.single g r)) = .single g 1 ⊗ₜ[k] .single f r :=
    Representation.leftRegularTensorTrivialIsoFree_symm_apply_single_single f g r
  rw [step1]
  simp only [mkIso_inv, Representation.linearizeOfMulActionIso, Representation.Equiv.mk_symm,
    LinearEquiv.refl_symm, ConcreteCategory.hom_ofHom, Action.tensorObj_V, Action.trivial_V,
    Functor.mapIso_inv, tensor_V, tensor_ρ, Iso.symm_inv, Functor.Monoidal.μIso_hom, μ_hom,
    MonoidalCategory.tensorIso_inv, Representation.linearizeTrivialIso, hom_tensorHom,
    Representation.IntertwiningMap.tensor_apply, Representation.Equiv.coe_toIntertwiningMap,
    Representation.Equiv.mk_apply, LinearEquiv.refl_apply]
  have key₁ := Representation.linearizeMap_single (k := k)
    (Action.diagonalSuccIsoTensorTrivial G m).inv (g, f) ((1 : k) * r)
  have key₂ := Representation.LinearizeMonoidal.μ_apply_single_single (k := k)
    (X := Action.leftRegular G) (Y := Action.trivial G (Fin m → G)) g f 1 r
  exact ((congrArg (fun z => (Representation.linearizeMap
    (Action.diagonalSuccIsoTensorTrivial G m).inv) z) key₂).trans key₁).trans (by simp)

/-- The augmentation of the bar resolution sends `r • g·()` in degree `0` to `r`. -/
lemma barResolution_π_f_zero_single {G : Type u} [Group G] (x : Fin 0 → G) (g : G) (r : k) :
    ((barResolution k G).π.f 0).hom (single x (MonoidAlgebra.single g r)) = r := by
  change ((diagonalSuccIsoFree k G 0).inv ≫ standardComplex.ε k G).hom
    (single x (MonoidAlgebra.single g r)) = r
  rw [Rep.hom_comp, Representation.IntertwiningMap.comp_apply, diagonalSuccIsoFree_inv_hom_single]
  simp [standardComplex.ε]

namespace barComplex

variable {G : Type u} [Group G] (H : Subgroup G)

/-- In degree `n`, the `H`-equivariant map from the bar complex of `H` to the restriction of the
bar complex of `G`, sending the basis element `(h₁, ..., hₙ)` to `(h₁, ..., hₙ)`. -/
noncomputable def subgroupMap (n : ℕ) :
    free k H (Fin n → H) ⟶ res H.subtype (free k G (Fin n → G)) :=
  freeLift k H _ fun h => single (H.subtype ∘ h) (MonoidAlgebra.single 1 1)

/-- `subgroupMap H n` sends `r • x·(h₁, ..., hₙ)` to `r • x·(h₁, ..., hₙ)`, read in `G`. -/
lemma subgroupMap_single (n : ℕ) (h : Fin n → H) (x : H) (r : k) :
    (subgroupMap (k := k) H n).hom (single h (MonoidAlgebra.single x r)) =
      single (H.subtype ∘ h) (MonoidAlgebra.single (x : G) r) := by
  simp [subgroupMap]

/-- The chain map from the bar complex of a subgroup `H ≤ G` to the restriction to `H` of the bar
complex of `G`, induced by the inclusion `H → G`. -/
noncomputable def subgroupComparison :
    barComplex k H ⟶ ((resFunctor H.subtype).mapHomologicalComplex _).obj (barComplex k G) where
  f n := subgroupMap H n
  comm' i j hij := by
    obtain rfl : j + 1 = i := hij
    refine free_ext _ _ _ _ _ fun h => ?_
    simp only [Functor.mapHomologicalComplex_obj_d, ChainComplex.of_d, Rep.hom_comp,
      Representation.IntertwiningMap.comp_apply]
    rw [d_single (k := k)]
    simp only [map_add, map_sum]
    erw [subgroupMap_single, d_single (k := k), subgroupMap_single]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    erw [subgroupMap_single]
    congr 1
    exact (Fin.comp_contractNth _ _ (fun _ _ => rfl) j h).symm

/-- The comparison map `subgroupComparison` lies over the identity of the trivial
representation `k`. -/
lemma subgroupComparison_f_zero :
    (subgroupComparison (k := k) H).f 0 ≫
      (((resFunctor H.subtype).mapProjectiveResolution (barResolution k G)).π.f 0) =
      (barResolution k H).π.f 0 := by
  refine free_ext _ _ _ _ _ fun h => ?_
  simp only [ChainComplex.single₀_obj_zero, Functor.mapHomologicalComplex_obj_X,
    subgroupComparison, Functor.mapProjectiveResolution_π, HomologicalComplex.comp_f,
    Functor.mapHomologicalComplex_map_f,
    HomologicalComplex.singleMapHomologicalComplex_hom_app_self,
    ChainComplex.single₀ObjXSelf, Iso.refl_hom, Iso.refl_inv, Category.comp_id]
  change ((barResolution k G).π.f 0).hom ((subgroupMap H 0).hom
    (single h (MonoidAlgebra.single 1 1))) = _
  rw [subgroupMap_single, barResolution_π_f_zero_single]
  exact (barResolution_π_f_zero_single h 1 1).symm

end barComplex

variable {G : Type u} [Group G] (H : Subgroup G) [H.FiniteIndex]
  [DecidableRel (QuotientGroup.rightRel H)]

/-- **The coinduction unit followed by the norm is multiplication by the index.** Let $k$ be a
commutative ring, $G$ a group, $H$ a subgroup of $G$ of finite index $(G : H)$ and $A$ a
$k$-linear representation of $G$. Let $\iota_A \colon A \to
\operatorname{Coind}_H^G(\operatorname{Res}_H A)$ be the unit at $A$ of the adjunction in which
coinduction is right adjoint to restriction to $H$, and let $\nu_A \colon
\operatorname{Coind}_H^G(\operatorname{Res}_H A) \to A$ be the counit at $A$ of the adjunction in
which coinduction is left adjoint to restriction to $H$ (an adjunction defined given a decision
procedure for whether two elements of $G$ lie in the same right coset of $H$). Then
$\nu_A \circ \iota_A = (G : H) \cdot \mathrm{id}_A$ as morphisms of representations $A \to A$.

Source: J. S. Milne, *Class Field Theory*, version 4.03 (2020), Chapter II, proof of
Proposition 1.30, p. 70, <https://www.jmilne.org/math/CourseNotes/CFT.pdf>, which shows, for a
$G$-module $M$, that the map $M \to \operatorname{Ind}_H^G(M)$ sending $m$ to $g \mapsto gm$,
followed by the map $\varphi \mapsto \sum_s s\,\varphi(s^{-1})$ back to $M$, the sum over
representatives $s$ of the left cosets of $H$, is multiplication by $(G : H)$; the
identification of these maps with the unit and the counit of the two adjunctions, and the form
for $k$-linear representations, are derived here. -/
theorem resCoindUnit_comp_coindResCounit (A : Rep.{u} k G) :
    (resCoindAdjunction k H.subtype).unit.app A ≫ (coindResAdjunction k H).counit.app A =
      H.index • 𝟙 A := by
  ext a
  simp only [Functor.id_obj, Functor.comp_obj, coindFunctor_obj, Adjunction.mkOfHomEquiv_unit_app,
    LinearEquiv.coe_toEquiv, coindResAdjunction_counit_app, indResAdjunction, indResHomEquiv,
    res_obj_ρ, Adjunction.mkOfHomEquiv_counit_app, indFunctor_obj, LinearEquiv.coe_symm_toEquiv,
    LinearEquiv.symm_mk, LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.coe_mk, hom_id,
    Representation.IntertwiningMap.toLinearMap_id, LinearMap.comp_id, hom_comp,
    ConcreteCategory.hom_ofHom, Representation.IntertwiningMap.comp_toLinearMap,
    indCoindIso_inv_hom_toLinearMap, Representation.Equiv.mk, LinearEquiv.toLinearMap_ofLinearMap,
    LinearEquiv.invFun_eq_symm, LinearEquiv.symm_ofLinearMap, LinearEquiv.coe_ofLinearMap,
    LinearMap.coe_comp, Representation.IntertwiningMap.coe_toLinearMap, Function.comp_apply]
  rw [coindToInd_apply, map_sum]
  rw [Finset.sum_congr rfl (g := fun _ => a)]
  · have hc : Nat.card (_root_.Quotient (QuotientGroup.rightRel H)) = H.index := by
      rw [Nat.card_congr (QuotientGroup.quotientRightRelEquivQuotientLeftRel H),
        ← Subgroup.index_eq_card]
    simp [Fintype.card_eq_nat_card, hc]
    rfl
  · intro q _
    induction q using Quotient.inductionOn with | h g => ?_
    simp only [Quotient.liftOn_mk]
    simp only [Functor.id_obj, LinearMap.coe_comp, Function.comp_apply, TensorProduct.mk_apply,
      Representation.Coinvariants.lift_mk, TensorProduct.lift.tmul, LinearEquiv.coe_coe,
      MonoidAlgebra.coeffLinearEquiv_apply, MonoidAlgebra.coeff_single, lift_apply, zero_smul,
      sum_single_index, one_smul]
    change (A.ρ g⁻¹) (A.ρ g a) = a
    simp

end Rep

namespace groupCohomology

open Rep Rep.barComplex

variable {k G : Type u} [CommRing k] [Group G] {H : Subgroup G}

/-- The cochain map `C^•(G, Coind_H^G B) ⟶ C^•(H, B)` through the bar resolutions: the
composite that defines Shapiro's isomorphism, followed by the comparison of the bar resolution of
`H` with the restricted bar resolution of `G`. It agrees with
`cochainsMap H.subtype ((resCoindAdjunction k H.subtype).counit.app B)`
(`barCoindCochainsMap_eq`). -/
private noncomputable def barCoindCochainsMap (B : Rep.{u} k H) :
    inhomogeneousCochains (coind H.subtype B) ⟶ inhomogeneousCochains B :=
  (inhomogeneousCochainsIso (coind H.subtype B)).hom ≫
    (linearYonedaObjResProjectiveResolutionIso (barResolution k G) B).inv ≫
    ProjectiveResolution.linearYonedaObjMap (subgroupComparison H) B ≫
    (inhomogeneousCochainsIso B).inv

/-- On an `n`-cochain `x`, `barCoindCochainsMap B` evaluates `x(h₁, ..., hₙ) ∈ Coind_H^G B` at
`1`. -/
private lemma barCoindCochainsMap_f_apply (B : Rep.{u} k H) (n : ℕ)
    (x : (Fin n → G) → coind H.subtype B) (h : Fin n → H) :
    ((barCoindCochainsMap B).f n).hom x h = (x (H.subtype ∘ h)).1 1 := by
  change ((resCoindHomEquiv.{u} H.subtype ((barResolution k G).complex.X n) B).symm
    (freeLift k G (coind H.subtype B) x)).hom
      ((subgroupMap H n).hom (single h (MonoidAlgebra.single 1 1))) = _
  rw [subgroupMap_single]
  change ((freeLift k G (coind H.subtype B) x).hom
    (single (H.subtype ∘ h) (MonoidAlgebra.single 1 1))).1 1 = _
  simp

/-- The bar-resolution composite `barCoindCochainsMap B` is Mathlib's cochain map induced by the
inclusion `H → G` and the counit `Res_H(Coind_H^G B) ⟶ B` of `Res_H ⊣ Coind_H^G`, which evaluates
a coinduced function at `1`. -/
private lemma barCoindCochainsMap_eq (B : Rep.{u} k H) :
    barCoindCochainsMap B =
      cochainsMap H.subtype ((resCoindAdjunction k H.subtype).counit.app B) := by
  ext n x h
  rw [barCoindCochainsMap_f_apply]
  rfl

/-- Shapiro's isomorphism `Hⁿ(G, Coind_H^G B) ≅ Hⁿ(H, B)` of Mathlib is the map
`groupCohomology.map H.subtype ε n` induced by the inclusion `H → G` and the counit
`ε : Res_H(Coind_H^G B) ⟶ B`, `x ↦ x(1)`, of the adjunction `Res_H ⊣ Coind_H^G`; on cochains it
sends `x` to `(h₁, ..., hₙ) ↦ x(h₁, ..., hₙ)(1)`. -/
theorem coindIso_hom_eq (B : Rep.{u} k H) (n : ℕ) :
    (coindIso B n).hom = map H.subtype ((resCoindAdjunction k H.subtype).counit.app B) n := by
  rw [map, ← barCoindCochainsMap_eq]
  simp only [coindIso, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, groupCohomologyIso,
    Iso.trans_inv]
  have hq : (isoOfQuasiIsoAt (HomotopyEquiv.ofIso (inhomogeneousCochainsIso B)).hom n).inv =
      HomologicalComplex.homologyMap (inhomogeneousCochainsIso B).inv n := by
    rw [← cancel_epi (isoOfQuasiIsoAt (HomotopyEquiv.ofIso (inhomogeneousCochainsIso B)).hom n).hom,
      Iso.hom_inv_id, isoOfQuasiIsoAt_hom, ← HomologicalComplex.homologyMap_comp]
    simp [HomotopyEquiv.ofIso]
  have hExt : (groupCohomologyIsoExt B n).inv =
      ((barResolution k H).extIsoHomologyLinearYonedaObj (R := k) B n).hom ≫
        HomologicalComplex.homologyMap (inhomogeneousCochainsIso B).inv n := by
    rw [← hq]
    rfl
  have hL := ProjectiveResolution.NativeExtComparison.inv_comp_hom k
    ((resFunctor H.subtype).mapProjectiveResolution (barResolution k G)) B n (barResolution k H)
    (subgroupComparison (k := k) H) (subgroupComparison_f_zero H)
  rw [hExt]
  erw [← Category.assoc ((ProjectiveResolution.extIsoHomologyLinearYonedaObj
    (R := k) ((resFunctor H.subtype).mapProjectiveResolution (barResolution k G)) B n).inv),
    reassoc_of% hL]
  simp only [HomologicalComplex.homologyFunctor_map]
  have e : (inhomogeneousCochainsIso (coind H.subtype B) ≪≫
      (linearYonedaObjResProjectiveResolutionIso (barResolution k G) B).symm).hom ≫
      ProjectiveResolution.linearYonedaObjMap (subgroupComparison H) B ≫
      (inhomogeneousCochainsIso B).inv = barCoindCochainsMap B := rfl
  rw [← e, HomologicalComplex.homologyMap_comp]
  congr 1
  exact (HomologicalComplex.homologyMap_comp _ _ _).symm

/-- `coindIso_hom_eq` through the bar-resolution composite, for computing on cochains. -/
private lemma coindIso_hom_eq_homologyMap (B : Rep.{u} k H) (n : ℕ) :
    (coindIso B n).hom = HomologicalComplex.homologyMap (barCoindCochainsMap B) n := by
  rw [coindIso_hom_eq, map, barCoindCochainsMap_eq]

/-- Restriction through Shapiro's lemma: for a subgroup `H ≤ G` and a `G`-representation `A`,
the restriction `Hⁿ(G, A) ⟶ Hⁿ(H, Res_H A)` (`groupCohomology.map H.subtype (𝟙 _) n`) is the map
induced by the unit `A ⟶ Coind_H^G(Res_H A)`, `a ↦ (g ↦ g a)`, of `Res_H ⊣ Coind_H^G`,
followed by Shapiro's isomorphism `groupCohomology.coindIso (Res_H A) n`. Holds for every
`n` and every subgroup `H`. -/
theorem map_subtype_eq_map_unit_comp_coindIso (A : Rep.{u} k G) (n : ℕ) :
    map H.subtype (𝟙 (res H.subtype A)) n =
      map (MonoidHom.id G) ((resCoindAdjunction k H.subtype).unit.app A) n ≫
        (coindIso (res H.subtype A) n).hom := by
  rw [coindIso_hom_eq_homologyMap, map, map, ← HomologicalComplex.homologyMap_comp]
  congr 1
  ext m x h
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply,
    cochainsMap_f_hom]
  erw [barCoindCochainsMap_f_apply]
  simp only [Rep.hom_id, res_obj_ρ, Representation.IntertwiningMap.toLinearMap_id,
    Subgroup.coe_subtype, LinearMap.compLeft_apply, LinearMap.id_coe, Function.comp_apply,
    LinearMap.funLeft_apply, id_eq, Functor.comp_obj, coindFunctor_obj,
    Adjunction.mkOfHomEquiv_unit_app, LinearEquiv.coe_toEquiv, MonoidHom.coe_id,
    CompTriple.comp_eq, Representation.IntertwiningMap.coe_toLinearMap]
  symm
  change (A.ρ 1) (x (Subtype.val ∘ h)) = _
  simp

/-- Shapiro's isomorphism is natural in the `H`-representation `B`. -/
theorem coindIso_hom_naturality {B B' : Rep.{u} k H} (f : B ⟶ B') (n : ℕ) :
    map (MonoidHom.id G) (coindMap H.subtype f) n ≫ (coindIso B' n).hom =
      (coindIso B n).hom ≫ map (MonoidHom.id H) f n := by
  rw [coindIso_hom_eq_homologyMap, coindIso_hom_eq_homologyMap, map, map,
    ← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp]
  congr 1
  ext m x h
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply,
    cochainsMap_f_hom]
  erw [barCoindCochainsMap_f_apply]
  change _ = f.hom (((barCoindCochainsMap B).f m).hom x h)
  erw [barCoindCochainsMap_f_apply]
  rfl

/-- The map induced on `Hⁿ(G, -)` by `m • 𝟙 A` is multiplication by `m`. -/
theorem map_id_nsmul (A : Rep.{u} k G) (m n : ℕ) :
    map (MonoidHom.id G) (m • 𝟙 A) n = m • 𝟙 (groupCohomology A n) := by
  change (HomologicalComplex.homologyFunctor _ _ n).map ((cochainsFunctor k G).map (m • 𝟙 A)) = _
  rw [Functor.map_nsmul, Functor.map_nsmul]
  erw [CategoryTheory.Functor.map_id]
  rfl

variable [H.FiniteIndex] [DecidableRel (QuotientGroup.rightRel H)]

variable (H) in
/-- The corestriction `Hⁿ(H, Res_H A) ⟶ Hⁿ(G, A)` for a subgroup `H ≤ G` of finite index: the
inverse of Shapiro's isomorphism `Hⁿ(G, Coind_H^G(Res_H A)) ≅ Hⁿ(H, Res_H A)` followed by the
map induced by the counit `Coind_H^G(Res_H A) ⟶ A`, `x ↦ ∑_{σ ∈ G/H} σ x(σ⁻¹)`, of
`Coind_H^G ⊣ Res_H` (`Rep.coindResAdjunction`). It is a morphism of `k`-modules, hence
`k`-linear. -/
noncomputable def cor (A : Rep.{u} k G) (n : ℕ) :
    groupCohomology (res H.subtype A) n ⟶ groupCohomology A n :=
  (coindIso (res H.subtype A) n).inv ≫
    map (MonoidHom.id G) ((coindResAdjunction k H).counit.app A) n

/-- For a subgroup `H ≤ G` of finite index, the corestriction `Hⁿ(H, Res_H A) ⟶ Hⁿ(G, A)` is
natural in the `G`-representation `A`: for `f : A ⟶ A'`, restricting `f` to `H` and then
corestricting equals corestricting and then applying `f`. -/
theorem cor_naturality {A A' : Rep.{u} k G} (f : A ⟶ A') (n : ℕ) :
    map (MonoidHom.id H) ((resFunctor H.subtype).map f) n ≫ cor H A' n =
      cor H A n ≫ map (MonoidHom.id G) f n := by
  have hn := coindIso_hom_naturality (G := G) ((resFunctor H.subtype).map f) n
  have hn' : map (MonoidHom.id H) ((resFunctor H.subtype).map f) n ≫
      (coindIso (res H.subtype A') n).inv = (coindIso (res H.subtype A) n).inv ≫
        map (MonoidHom.id G) (coindMap H.subtype ((resFunctor H.subtype).map f)) n := by
    rw [Iso.eq_inv_comp, ← reassoc_of% hn, Iso.hom_inv_id, Category.comp_id]
  simp only [cor]
  rw [reassoc_of% hn', Category.assoc, ← map_id_comp, ← map_id_comp]
  congr 2
  exact (coindResAdjunction k H).counit_naturality f

variable (H) in
/-- Corestriction after restriction is multiplication by the index: for a subgroup `H ≤ G` of
finite index and every `n`, `cor ∘ res = (G : H) • 𝟙` on `Hⁿ(G, A)`. -/
theorem map_subtype_comp_cor (A : Rep.{u} k G) (n : ℕ) :
    map H.subtype (𝟙 (res H.subtype A)) n ≫ cor H A n = H.index • 𝟙 (groupCohomology A n) := by
  rw [map_subtype_eq_map_unit_comp_coindIso, cor, Category.assoc, Iso.hom_inv_id_assoc,
    ← map_id_comp, Rep.resCoindUnit_comp_coindResCounit, map_id_nsmul]

omit [H.FiniteIndex] [DecidableRel (QuotientGroup.rightRel H)]

/-- For a finite group `G`, multiplication by `|G|` is zero on `Hⁿ⁺¹(G, A)`. -/
theorem card_smul_eq_zero [Finite G] (A : Rep.{u} k G) (n : ℕ) :
    Nat.card G • 𝟙 (groupCohomology A (n + 1)) = 0 := by
  classical
  rw [← Subgroup.index_bot, ← map_subtype_comp_cor (⊥ : Subgroup G),
    (isZero_groupCohomology_succ_of_subsingleton (G := ↥(⊥ : Subgroup G))
      (Rep.res (⊥ : Subgroup G).subtype A) n).eq_zero_of_tgt
      (map (⊥ : Subgroup G).subtype (𝟙 _) (n + 1)), Limits.zero_comp]

/-- For a finite group `G`, every class in `Hⁿ⁺¹(G, A)` is killed by `|G|`. -/
theorem card_smul_apply_eq_zero [Finite G] (A : Rep.{u} k G) (n : ℕ)
    (x : groupCohomology A (n + 1)) : Nat.card G • x = 0 := by
  have := congrArg (fun f => f.hom x) (card_smul_eq_zero A n)
  simpa using this

/-- For a finite group `G`, if multiplication by `|G|` is bijective on `A`, then
`Hⁿ⁺¹(G, A) = 0`. -/
theorem isZero_of_bijective_card_smul [Finite G] (A : Rep.{u} k G)
    (h : Function.Bijective (fun a : A => Nat.card G • a)) (n : ℕ) :
    Limits.IsZero (groupCohomology A (n + 1)) := by
  have : IsIso (Nat.card G • 𝟙 A) := (ConcreteCategory.isIso_iff_bijective _).mpr h
  have hi : IsIso (Nat.card G • 𝟙 (groupCohomology A (n + 1))) := by
    rw [← map_id_nsmul]
    change IsIso ((functor k G (n + 1)).map _)
    infer_instance
  rw [card_smul_eq_zero] at hi
  have e := @IsIso.hom_inv_id _ _ _ _ _ hi
  rw [Limits.zero_comp] at e
  exact (Limits.IsZero.iff_id_eq_zero _).2 e.symm

end groupCohomology
