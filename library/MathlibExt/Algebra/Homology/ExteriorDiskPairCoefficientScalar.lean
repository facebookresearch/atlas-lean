/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Meta Platforms, Inc. and affiliates.
-/
module

public import MathlibExt.Algebra.Homology.ExteriorDiskPairCoefficientQuasiIso
public import MathlibExt.Algebra.Homology.ExteriorDiskPairScalar

/-!
# Scalar actions after additive coefficients

For the scalar disk pair the mixed coordinate identifies coefficient first homology with
the coefficient image of the ring module. The two endpoint scalars act by the coefficient
image of their product. Additivity alone identifies the endpoint action `(2,1)` with twice
the identity on that coefficient object.

\(H_1(F(E(K(R,R))))\cong F(R),\quad H_1(F(E(2,1)))\sim 1+1\).

Source: derived here.
-/

@[expose] public noncomputable section

universe uR uD vD

namespace exteriorPower

open CategoryTheory Limits HomologicalComplex

variable (R : Type uR) [CommRing R]
variable {D : Type uD} [Category.{vD} D] [Preadditive D] [Abelian D]
variable (F : ModuleCat.{uR} R ⥤ D) [F.Additive]

local notation "A" => ModuleCat.of R R
local notation "C" => exteriorDiskPairCoefficientComplex R A A F

/-- The scalar coefficient homology coordinate is the mixed coordinate followed by the
coefficient image of the scalar tensor unitor.

\(\Phi_F:H_1(C)\cong F(R)\).

Source: derived here. -/
def exteriorDiskPairCoefficientScalarIso : C.homology 1 ≅ F.obj A :=
  exteriorDiskPairCoefficientHomologyIso R A A F ≪≫
    F.mapIso ((exteriorDiskPairHomologyIso R A A).symm ≪≫ exteriorDiskPairScalarHomologyIso R)

/-- The scalar coefficient homology coordinate commutes with arbitrary coefficient
transformations.

\(\Phi_G\circ H_1(\alpha_E)=\alpha_R\circ\Phi_F\).

Source: derived here. -/
theorem exteriorDiskPairCoefficientScalarIso_naturality
    {G : ModuleCat.{uR} R ⥤ D} [G.Additive] (α : F ⟶ G) :
    HomologicalComplex.homologyMap
        ((α.mapHomologicalComplex (ComplexShape.down ℕ)).app (exteriorDiskPair R A A)) 1 ≫
          (exteriorDiskPairCoefficientScalarIso R G).hom =
      (exteriorDiskPairCoefficientScalarIso R F).hom ≫ α.app A := by
  let u := (exteriorDiskPairHomologyIso R A A).symm ≪≫ exteriorDiskPairScalarHomologyIso R
  change HomologicalComplex.homologyMap
      ((α.mapHomologicalComplex (ComplexShape.down ℕ)).app (exteriorDiskPair R A A)) 1 ≫
        ((exteriorDiskPairCoefficientHomologyIso R A A G).hom ≫ G.map u.hom) =
    ((exteriorDiskPairCoefficientHomologyIso R A A F).hom ≫ F.map u.hom) ≫ α.app A
  calc
    _ = ((exteriorDiskPairCoefficientHomologyIso R A A F).hom ≫
        α.app (diskPairMixedModule R A A)) ≫ G.map u.hom := by
          rw [← Category.assoc, exteriorDiskPairCoefficientHomologyIso_naturality]
    _ = _ := by
      rw [Category.assoc, ← α.naturality u.hom]
      simp only [Category.assoc]

/-- The two scalar endpoint actions are transported as a chain map by the coefficient functor.

\(E_F(a,b)=F(E(a,b))\).

Source: derived here. -/
def exteriorDiskPairCoefficientScalarMap (a b : R) : C ⟶ C :=
  (F.mapHomologicalComplex (ComplexShape.down ℕ)).map (exteriorDiskPairScalarMap R a b)

/-- The scalar coefficient homology coordinate reads the coefficient image of multiplication
by the product of the two endpoint scalars.

\(\Phi_F\circ H_1(E_F(a,b))=F(m_{ab})\circ\Phi_F\).

Source: derived here. -/
@[reassoc]
theorem exteriorDiskPairCoefficientScalarMap_homology (a b : R) :
    HomologicalComplex.homologyMap (exteriorDiskPairCoefficientScalarMap R F a b) 1 ≫
        (exteriorDiskPairCoefficientScalarIso R F).hom =
      (exteriorDiskPairCoefficientScalarIso R F).hom ≫
        F.map (ModuleCat.ofHom ((a * b) • (LinearMap.id : R →ₗ[R] R))) := by
  let a' : A ⟶ A := ModuleCat.ofHom (a • (LinearMap.id : R →ₗ[R] R))
  let b' : A ⟶ A := ModuleCat.ofHom (b • (LinearMap.id : R →ₗ[R] R))
  let p := diskPairMixedModuleMap R a' b'
  let e := exteriorDiskPairHomologyIso R A A
  let s := exteriorDiskPairScalarHomologyIso R
  let u := e.symm ≪≫ s
  let ef := exteriorDiskPairCoefficientHomologyIso R A A F
  let m : A ⟶ A := ModuleCat.ofHom ((a * b) • (LinearMap.id : R →ₗ[R] R))
  have he : HomologicalComplex.homologyMap (exteriorDiskPairScalarMap R a b) 1 ≫ e.hom =
      e.hom ≫ p := by
    exact exteriorDiskPairHomologyIso_naturality R a' b'
  have hs : HomologicalComplex.homologyMap (exteriorDiskPairScalarMap R a b) 1 ≫ s.hom =
      s.hom ≫ m := exteriorDiskPairScalarMap_homology R a b
  have hp : p ≫ u.hom = u.hom ≫ m := by
    apply (cancel_epi e.hom).1
    calc
      _ = (e.hom ≫ p) ≫ u.hom := by simp only [Category.assoc]
      _ = (HomologicalComplex.homologyMap (exteriorDiskPairScalarMap R a b) 1 ≫ e.hom) ≫
          u.hom := by rw [he]
      _ = HomologicalComplex.homologyMap (exteriorDiskPairScalarMap R a b) 1 ≫ s.hom := by
        simp only [u, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc]
      _ = s.hom ≫ m := hs
      _ = _ := by
        simp only [u, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc]
  have hf : HomologicalComplex.homologyMap (exteriorDiskPairCoefficientScalarMap R F a b) 1 ≫
      ef.hom = ef.hom ≫ F.map p := by
    exact exteriorDiskPairCoefficientHomologyReadout_map R a' b' F
  change HomologicalComplex.homologyMap (exteriorDiskPairCoefficientScalarMap R F a b) 1 ≫
    (ef.hom ≫ F.map u.hom) = (ef.hom ≫ F.map u.hom) ≫ F.map m
  calc
    _ = (ef.hom ≫ F.map p) ≫ F.map u.hom := by rw [← Category.assoc, hf]
    _ = ef.hom ≫ F.map (p ≫ u.hom) := by
      rw [Functor.map_comp]
      simp only [Category.assoc]
    _ = ef.hom ≫ F.map (u.hom ≫ m) := by rw [hp]
    _ = _ := by rw [Functor.map_comp]; simp only [Category.assoc]

/-- The scalar endpoint action `(2,1)` is read as twice the coefficient identity.

\(\Phi_F\circ H_1(E_F(2,1))=(1+1)\circ\Phi_F\).

Source: derived here. -/
@[reassoc]
theorem exteriorDiskPairCoefficientScalar_two :
    HomologicalComplex.homologyMap (exteriorDiskPairCoefficientScalarMap R F 2 1) 1 ≫
        (exteriorDiskPairCoefficientScalarIso R F).hom =
      (exteriorDiskPairCoefficientScalarIso R F).hom ≫ (𝟙 (F.obj A) + 𝟙 (F.obj A)) := by
  have h : (ModuleCat.ofHom ((2 : R) • (LinearMap.id : R →ₗ[R] R)) : A ⟶ A) = 𝟙 A + 𝟙 A := by
    ext x
    change (2 : R) • x = x + x
    exact two_smul R x
  simpa only [mul_one, h, Functor.map_add, Functor.map_id] using
    exteriorDiskPairCoefficientScalarMap_homology R F 2 1

/-- The coefficient scalar homology map vanishes exactly when doubling vanishes on the
coefficient ring object.

\(H_1(E_F(2,1))=0\iff 1_{F(R)}+1_{F(R)}=0\).

Source: derived here. -/
theorem exteriorDiskPairCoefficientScalar_two_zero_iff :
    HomologicalComplex.homologyMap (exteriorDiskPairCoefficientScalarMap R F 2 1) 1 = 0 ↔
      𝟙 (F.obj A) + 𝟙 (F.obj A) = 0 := by
  let e := exteriorDiskPairCoefficientScalarIso R F
  have h := exteriorDiskPairCoefficientScalar_two R F
  constructor
  · intro hz
    apply (cancel_epi e.hom).1
    rw [← h, hz, zero_comp, comp_zero]
  · intro hz
    apply (cancel_mono e.hom).1
    rw [h, hz, comp_zero, zero_comp]

/-- The coefficient scalar map is a quasi-isomorphism precisely when doubling is invertible
on the coefficient ring object.

\(E_F(2,1)\text{ is a quasi-isomorphism}\iff 1+1\text{ is invertible on }F(R)\).

Source: derived here. -/
theorem exteriorDiskPairCoefficientScalar_two_quasiIso_iff :
    HomologicalComplex.QuasiIso (exteriorDiskPairCoefficientScalarMap R F 2 1) ↔
      IsIso (𝟙 (F.obj A) + 𝟙 (F.obj A)) := by
  rw [exteriorDiskPairCoefficient_quasiIso_iff_homology_one R A A F]
  let e := exteriorDiskPairCoefficientScalarIso R F
  let f := HomologicalComplex.homologyMap (exteriorDiskPairCoefficientScalarMap R F 2 1) 1
  let d := 𝟙 (F.obj A) + 𝟙 (F.obj A)
  have h : f ≫ e.hom = e.hom ≫ d := exteriorDiskPairCoefficientScalar_two R F
  have hf : f = e.hom ≫ d ≫ e.inv := by
    calc
      _ = (f ≫ e.hom) ≫ e.inv := by simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
      _ = _ := by rw [h]
  have hd : d = e.inv ≫ f ≫ e.hom := by
    calc
      _ = e.inv ≫ (e.hom ≫ d) := by
        simp only [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
      _ = _ := by rw [← h]; simp only [Category.assoc]
  constructor
  · intro hi
    letI := hi
    change IsIso d
    rw [hd]
    infer_instance
  · intro hi
    letI := hi
    change IsIso f
    rw [hf]
    infer_instance

end exteriorPower
