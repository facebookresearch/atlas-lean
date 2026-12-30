/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.Algebra.Homology.Hochschild.HomologyZero
public import MathlibExt.Algebra.Homology.Hochschild.Maps
import MathlibExt.Algebra.Homology.ShortComplex.MapHomologyOpcycles

/-!
# Coefficient maps and right exactness in Hochschild degree zero

A ground-linear map that intertwines both actions along an algebra map carries bimodule
commutators to bimodule commutators. The induced quotient map agrees with the Hochschild
homology map `rawHomologyLinearMap` in degree zero. A surjective coefficient map for a fixed algebra
maps the source commutator submodule onto the target commutator submodule. Consequently
degree-zero Hochschild homology takes right exact sequences of coefficients to right exact
sequences of ground modules.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open scoped TensorProduct

universe u v v' w w' w'' z s

namespace ModuleCat.Algebra.Hochschild

attribute [local instance] uliftSMulCommClass

section Maps

variable {k : Type u} [CommRing k]
  {A : Type v} [Ring A] [Algebra k A]
  {B : Type v'} [Ring B] [Algebra k B]
  {M : Type w} {N : Type w'} [AddCommGroup M] [AddCommGroup N] [Module k M] [Module k N]
  [Module A M] [Module Aᵐᵒᵖ M] [SMulCommClass A Aᵐᵒᵖ M]
  [SMulCommClass k A M] [SMulCommClass k Aᵐᵒᵖ M]
  [IsScalarTower k A M] [IsScalarTower k Aᵐᵒᵖ M]
  [Module B N] [Module Bᵐᵒᵖ N] [SMulCommClass B Bᵐᵒᵖ N]
  [SMulCommClass k B N] [SMulCommClass k Bᵐᵒᵖ N]
  [IsScalarTower k B N] [IsScalarTower k Bᵐᵒᵖ N]

/-- Intertwining the left and right actions sends each commutator generator to the
corresponding generator in the target. -/
theorem commutatorSubmodule_map_le (g : A →ₙₐ[k] B) (f : M →ₗ[k] N)
    (hl : ∀ a m, f (a • m) = g a • f m)
    (hr : ∀ a m, f (MulOpposite.op a • m) = MulOpposite.op (g a) • f m) :
    (commutatorSubmodule k A M).map f ≤ commutatorSubmodule k B N := by
  apply Submodule.map_le_iff_le_comap.mpr
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨a, m⟩, rfl⟩
  change f (a • m - MulOpposite.op a • m) ∈ commutatorSubmodule k B N
  rw [map_sub, hl, hr]
  exact Submodule.subset_span ⟨(g a, f m), rfl⟩

/-- Surjectivity on the algebra and coefficient carriers gives surjectivity on the
commutator submodules. -/
theorem commutatorSubmodule_map_eq_of_surjective (g : A →ₙₐ[k] B) (f : M →ₗ[k] N)
    (hl : ∀ a m, f (a • m) = g a • f m)
    (hr : ∀ a m, f (MulOpposite.op a • m) = MulOpposite.op (g a) • f m)
    (hg : Function.Surjective g) (hf : Function.Surjective f) :
    (commutatorSubmodule k A M).map f = commutatorSubmodule k B N := by
  refine le_antisymm (commutatorSubmodule_map_le g f hl hr) ?_
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨b, n⟩, rfl⟩
  obtain ⟨a, rfl⟩ := hg b
  obtain ⟨m, rfl⟩ := hf n
  apply Submodule.mem_map.mpr
  refine ⟨a • m - MulOpposite.op a • m, Submodule.subset_span ⟨(a, m), rfl⟩, ?_⟩
  rw [map_sub, hl, hr]

variable (g : A →ₙₐ[k] B) (f : M →ₗ[k] N)
  (hl : ∀ a m, f (a • m) = g a • f m)
  (hr : ∀ a m, f (MulOpposite.op a • m) = MulOpposite.op (g a) • f m)

/-- The map of the literal commutator quotients. -/
def coinvariantsMap : coinvariants k A M →ₗ[k] coinvariants k B N :=
  (commutatorSubmodule k A M).mapQ (commutatorSubmodule k B N) f
    (Submodule.map_le_iff_le_comap.mp (commutatorSubmodule_map_le g f hl hr))

@[simp]
theorem coinvariantsMap_mkQ (m : M) :
    coinvariantsMap g f hl hr ((commutatorSubmodule k A M).mkQ m) =
      (commutatorSubmodule k B N).mkQ (f m) := rfl

private theorem homologyZeroClass_comp_mapHomologyIso_hom
    (K : ChainComplex (ModuleCat.{s} k) ℕ) :
    ChainComplex.homologyZeroClass
        (((ModuleCat.uliftFunctor.{z, s} k).mapHomologicalComplex
          (ComplexShape.down ℕ)).obj K) ≫
        ((K.sc 0).mapHomologyIso (ModuleCat.uliftFunctor.{z, s} k)).hom =
      (ModuleCat.uliftFunctor.{z, s} k).map (ChainComplex.homologyZeroClass K) := by
  let F : ModuleCat.{s} k ⥤ ModuleCat.{max s z} k :=
    ModuleCat.uliftFunctor.{z, s} k
  let L : ChainComplex (ModuleCat.{max s z} k) ℕ :=
    (F.mapHomologicalComplex (ComplexShape.down ℕ)).obj K
  have hK : K.isoHomologyι₀.inv ≫ (K.sc 0).homologyι = 𝟙 _ := K.isoHomologyι₀.inv_hom_id
  have hL : L.isoHomologyι₀.inv ≫ (L.sc 0).homologyι = 𝟙 _ := L.isoHomologyι₀.inv_hom_id
  have : IsIso (K.sc 0).homologyι := K.isoHomologyι₀.isIso_hom
  rw [← cancel_mono (F.map (K.sc 0).homologyι)]
  have h₁ : ((K.sc 0).mapHomologyIso F).hom ≫ F.map (K.sc 0).homologyι =
      (L.sc 0).homologyι ≫ ((K.sc 0).mapOpcyclesIso F).hom :=
    (K.sc 0).mapHomologyIso_hom_comp_homologyι F
  have h₂ : L.pOpcycles 0 ≫ ((K.sc 0).mapOpcyclesIso F).hom = F.map (K.pOpcycles 0) :=
    (K.sc 0).pOpcycles_comp_mapOpcyclesIso_hom F
  calc
    _ = L.pOpcycles 0 ≫ L.isoHomologyι₀.inv ≫
        ((K.sc 0).mapHomologyIso F).hom ≫ F.map (K.sc 0).homologyι := by
      simp only [ChainComplex.homologyZeroClass, Category.assoc]; rfl
    _ = L.pOpcycles 0 ≫ (L.isoHomologyι₀.inv ≫ (L.sc 0).homologyι) ≫
        ((K.sc 0).mapOpcyclesIso F).hom := by rw [h₁, Category.assoc]
    _ = F.map (K.pOpcycles 0) := by rw [hL, Category.id_comp, h₂]
    _ = F.map (ChainComplex.homologyZeroClass K) ≫ F.map (K.sc 0).homologyι := by
      rw [← F.map_comp, ChainComplex.homologyZeroClass, Category.assoc, hK, Category.comp_id]

omit [Module B N] [Module Bᵐᵒᵖ N] [SMulCommClass B Bᵐᵒᵖ N] [SMulCommClass k B N]
  [SMulCommClass k Bᵐᵒᵖ N] [IsScalarTower k B N] [IsScalarTower k Bᵐᵒᵖ N] in
private theorem coefficientLiftHomologyIso_hom_zeroClassMap (m : M) :
    (coefficientLiftHomologyIso.{u, v, w, z} k A M 0).hom.hom
        (zeroClassMap k A (ULift.{z} M) (ULift.up m)) = ULift.up (zeroClassMap k A M m) := by
  let K := chainComplex k A M
  let L := chainComplex k A (ULift.{z} M)
  let F : ModuleCat.{max u v w} k ⥤ ModuleCat.{max u v w z} k :=
    ModuleCat.uliftFunctor.{z, max u v w} k
  let φ : L ⟶ (F.mapHomologicalComplex (ComplexShape.down ℕ)).obj K :=
    (coefficientLiftComplexIso k A M).hom
  have h : ChainComplex.homologyZeroClass L ≫
      (coefficientLiftHomologyIso.{u, v, w, z} k A M 0).hom =
      φ.f 0 ≫ F.map (ChainComplex.homologyZeroClass K) := by
    rw [coefficientLiftHomologyIso_hom_eq]
    have h₁ : ChainComplex.homologyZeroClass L ≫ HomologicalComplex.homologyMap φ 0 =
        φ.f 0 ≫ ChainComplex.homologyZeroClass _ := ChainComplex.homologyZeroClass_naturality φ
    have h₂ := homologyZeroClass_comp_mapHomologyIso_hom K
    exact ((reassoc_of% h₁) _).trans (congrArg (fun f => φ.f 0 ≫ f) h₂)
  let x : K.X 0 := m ⊗ₜ[k] PiTensorProduct.tprod k (Fin.elim0 : Fin 0 → A)
  let y : L.X 0 := ULift.up m ⊗ₜ[k] PiTensorProduct.tprod k (Fin.elim0 : Fin 0 → A)
  have hx : (zeroEquiv k A M).symm m = x := by
    apply (zeroEquiv k A M).injective
    exact ((zeroEquiv k A M).apply_symm_apply m).trans (zeroEquiv_tprod k A M m Fin.elim0).symm
  have hy : (zeroEquiv k A (ULift.{z} M)).symm (ULift.up m) = y := by
    apply (zeroEquiv k A (ULift.{z} M)).injective
    exact ((zeroEquiv k A (ULift.{z} M)).apply_symm_apply _).trans
      (zeroEquiv_tprod k A (ULift.{z} M) (ULift.up m) Fin.elim0).symm
  have hxy : (φ.f 0).hom y = ULift.up x :=
    coefficientLiftEquiv_tprod k A M 0 (ULift.up m) Fin.elim0
  have hh := congrArg (fun f => f.hom y) h
  change (coefficientLiftHomologyIso.{u, v, w, z} k A M 0).hom.hom
      ((ChainComplex.homologyZeroClass L).hom ((zeroEquiv k A (ULift.{z} M)).symm (ULift.up m))) =
    ULift.up ((ChainComplex.homologyZeroClass K).hom ((zeroEquiv k A M).symm m))
  rw [hx, hy]
  exact hh.trans (congrArg (F.map (ChainComplex.homologyZeroClass K)).hom hxy)

private theorem liftedMap_zeroClassMap (m : M) :
    (HomologicalComplex.homologyMap (liftedMap g f hl hr) 0).hom
        (zeroClassMap k A (ULift.{max u v v' w w'} M) (ULift.up m)) =
      zeroClassMap k B (ULift.{max u v v' w w'} N) (ULift.up (f m)) := by
  let K := chainComplex k A (ULift.{max u v v' w w'} M)
  let L := chainComplex k B (ULift.{max u v v' w w'} N)
  let F : K ⟶ L := liftedMap g f hl hr
  let x : K.X 0 := ULift.up m ⊗ₜ[k] PiTensorProduct.tprod k (Fin.elim0 : Fin 0 → A)
  have hx : (zeroEquiv k A (ULift.{max u v v' w w'} M)).symm (ULift.up m) = x := by
    apply (zeroEquiv k A (ULift.{max u v v' w w'} M)).injective
    exact ((zeroEquiv k A (ULift.{max u v v' w w'} M)).apply_symm_apply _).trans
      (zeroEquiv_tprod k A (ULift.{max u v v' w w'} M) (ULift.up m) Fin.elim0).symm
  have hy : (zeroEquiv k B (ULift.{max u v v' w w'} N)).symm (ULift.up (f m)) = (F.f 0).hom x := by
    apply (zeroEquiv k B (ULift.{max u v v' w w'} N)).injective
    rw [LinearEquiv.apply_symm_apply]
    symm
    change zeroEquiv k B (ULift.{max u v v' w w'} N) (linearMap g (liftLinearMap f) 0
      (ULift.up m ⊗ₜ[k] PiTensorProduct.tprod k (Fin.elim0 : Fin 0 → A))) = ULift.up (f m)
    rw [linearMap_tprod, zeroEquiv_tprod]
    rfl
  have h : ChainComplex.homologyZeroClass K ≫ HomologicalComplex.homologyMap F 0 =
      F.f 0 ≫ ChainComplex.homologyZeroClass L := ChainComplex.homologyZeroClass_naturality F
  have hh := congrArg (fun v : K.X 0 ⟶ L.homology 0 => v.hom x) h
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hh
  change (HomologicalComplex.homologyMap F 0).hom ((ChainComplex.homologyZeroClass K).hom
      ((zeroEquiv k A (ULift.{max u v v' w w'} M)).symm (ULift.up m))) =
    (ChainComplex.homologyZeroClass L).hom
      ((zeroEquiv k B (ULift.{max u v v' w w'} N)).symm (ULift.up (f m)))
  rw [hx, hy]
  exact hh

/-- The Hochschild homology map takes the class of a coefficient to the class of its image. -/
@[simp]
theorem homologyZeroMap_zeroClassMap (m : M) :
    rawHomologyLinearMap g f hl hr 0 (zeroClassMap k A M m) = zeroClassMap k B N (f m) := by
  let eM := coefficientLiftHomologyIso.{u, v, w, max u v v' w w'} k A M 0
  let eN := coefficientLiftHomologyIso.{u, v', w', max u v v' w w'} k B N 0
  have hM : eM.inv.hom (ULift.up (zeroClassMap k A M m)) =
      zeroClassMap k A (ULift.{max u v v' w w'} M) (ULift.up m) := by
    rw [← coefficientLiftHomologyIso_hom_zeroClassMap (k := k) (A := A) m]
    exact congrArg (fun φ => φ.hom (zeroClassMap k A (ULift.{max u v v' w w'} M) (ULift.up m)))
      eM.hom_inv_id
  change (eN.hom.hom ((HomologicalComplex.homologyMap (liftedMap g f hl hr) 0).hom
    (eM.inv.hom (ULift.up (zeroClassMap k A M m))))).down = _
  rw [hM, liftedMap_zeroClassMap]
  exact congrArg ULift.down (coefficientLiftHomologyIso_hom_zeroClassMap (k := k) (A := B) (f m))

/-- Under the canonical presentations, the native homology map is the commutator quotient map. -/
theorem homologyZeroLinearEquiv_naturality (x : (homology k A M 0).carrier) :
    homologyZeroLinearEquiv k B N (rawHomologyLinearMap g f hl hr 0 x) =
      coinvariantsMap g f hl hr (homologyZeroLinearEquiv k A M x) := by
  obtain ⟨m, rfl⟩ := zeroClassMap_surjective k A M x
  simp only [homologyZeroMap_zeroClassMap, homologyZeroLinearEquiv_zeroClassMap,
    coinvariantsMap_mkQ]

/-- A surjective coefficient map is surjective on degree-zero homology. -/
theorem homologyZeroMap_surjective (hf : Function.Surjective f) :
    Function.Surjective (rawHomologyLinearMap g f hl hr 0) := by
  intro y
  obtain ⟨n, rfl⟩ := zeroClassMap_surjective k B N y
  obtain ⟨m, rfl⟩ := hf n
  exact ⟨zeroClassMap k A M m, homologyZeroMap_zeroClassMap g f hl hr m⟩

end Maps

section RightExactness

variable {k : Type u} [CommRing k] {A : Type v} [Ring A] [Algebra k A]
  {M : Type w} {N : Type w'} {P : Type w''} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
  [Module k M] [Module k N] [Module k P]
  [Module A M] [Module Aᵐᵒᵖ M] [SMulCommClass A Aᵐᵒᵖ M]
  [SMulCommClass k A M] [SMulCommClass k Aᵐᵒᵖ M]
  [IsScalarTower k A M] [IsScalarTower k Aᵐᵒᵖ M]
  [Module A N] [Module Aᵐᵒᵖ N] [SMulCommClass A Aᵐᵒᵖ N]
  [SMulCommClass k A N] [SMulCommClass k Aᵐᵒᵖ N]
  [IsScalarTower k A N] [IsScalarTower k Aᵐᵒᵖ N]
  [Module A P] [Module Aᵐᵒᵖ P] [SMulCommClass A Aᵐᵒᵖ P]
  [SMulCommClass k A P] [SMulCommClass k Aᵐᵒᵖ P]
  [IsScalarTower k A P] [IsScalarTower k Aᵐᵒᵖ P]

/-- For a right exact sequence of bimodules over the same algebra, the induced Hochschild
degree-zero maps are exact. The second induced map is surjective by `homologyZeroMap_surjective`. -/
theorem homologyZeroMap_exact (f : M →ₗ[k] N) (g : N →ₗ[k] P)
    (hfl : ∀ (a : A) m, f (a • m) = a • f m)
    (hfr : ∀ (a : A) m, f (MulOpposite.op a • m) = MulOpposite.op a • f m)
    (hgl : ∀ (a : A) n, g (a • n) = a • g n)
    (hgr : ∀ (a : A) n, g (MulOpposite.op a • n) = MulOpposite.op a • g n)
    (he : Function.Exact f g) (hg : Function.Surjective g) :
    Function.Exact (rawHomologyLinearMap (NonUnitalAlgHom.id k A) f hfl hfr 0)
      (rawHomologyLinearMap (NonUnitalAlgHom.id k A) g hgl hgr 0) := by
  have hId (a : A) : (NonUnitalAlgHom.id k A) a = a := rfl
  have hflId : ∀ (a : A) (m : M), f (a • m) = (NonUnitalAlgHom.id k A) a • f m := by
    intro a m
    rw [hId]
    exact hfl a m
  have hfrId : ∀ (a : A) (m : M),
      f (MulOpposite.op a • m) = MulOpposite.op ((NonUnitalAlgHom.id k A) a) • f m := by
    intro a m
    rw [hId]
    exact hfr a m
  have hglId : ∀ (a : A) (n : N), g (a • n) = (NonUnitalAlgHom.id k A) a • g n := by
    intro a n
    rw [hId]
    exact hgl a n
  have hgrId : ∀ (a : A) (n : N),
      g (MulOpposite.op a • n) = MulOpposite.op ((NonUnitalAlgHom.id k A) a) • g n := by
    intro a n
    rw [hId]
    exact hgr a n
  let F := rawHomologyLinearMap (NonUnitalAlgHom.id k A) f hflId hfrId 0
  let G := rawHomologyLinearMap (NonUnitalAlgHom.id k A) g hglId hgrId 0
  have fClass (m : M) : F (zeroClassMap k A M m) = zeroClassMap k A N (f m) :=
    homologyZeroMap_zeroClassMap (NonUnitalAlgHom.id k A) f hflId hfrId m
  have gClass (n : N) : G (zeroClassMap k A N n) = zeroClassMap k A P (g n) :=
    homologyZeroMap_zeroClassMap (NonUnitalAlgHom.id k A) g hglId hgrId n
  change Function.Exact F G
  intro x
  constructor
  · intro hx
    obtain ⟨n, rfl⟩ := zeroClassMap_surjective k A N x
    have hn : g n ∈ commutatorSubmodule k A P := by
      exact (zeroClassMap_eq_zero_iff k A P (g n)).mp ((gClass n).symm.trans hx)
    have hmap : (commutatorSubmodule k A N).map g = commutatorSubmodule k A P :=
      commutatorSubmodule_map_eq_of_surjective (NonUnitalAlgHom.id k A) g hglId hgrId
        (fun a => ⟨a, hId a⟩) hg
    have hn' : g n ∈ (commutatorSubmodule k A N).map g := hmap.symm ▸ hn
    obtain ⟨r, hr, hgr'⟩ := Submodule.mem_map.mp hn'
    have hz : g (n - r) = 0 := by rw [map_sub, hgr', sub_self]
    obtain ⟨m, hm⟩ := (he (n - r)).mp hz
    refine ⟨zeroClassMap k A M m, (fClass m).trans ?_⟩
    rw [hm, map_sub, (zeroClassMap_eq_zero_iff k A N r).mpr hr, sub_zero]
  · rintro ⟨y, rfl⟩
    obtain ⟨m, rfl⟩ := zeroClassMap_surjective k A M y
    have hm : g (f m) = 0 := (he (f m)).mpr ⟨m, rfl⟩
    exact (congrArg (fun z => G z) (fClass m)).trans
      ((gClass (f m)).trans ((congrArg (zeroClassMap k A P) hm).trans (map_zero _)))

end RightExactness

end ModuleCat.Algebra.Hochschild
