/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Meta Platforms, Inc. and affiliates.
-/
module

public import MathlibExt.Algebra.Homology.ExteriorDiskPairCoefficientScalar
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.NormNum

/-!
# Integer homology and noninvertible coefficient transport

The mixed integer class is carried to a nonzero class after tensoring with `ZMod 2`.
The coefficient unit kills its nonzero double. The coefficient image of the scalar chain
map `(2,1)` has zero homology map on a proved nonzero homology object and is not monic.

\(g\ne0,\quad H_1(\eta_2)(g)=g_2\ne0,\quad H_1(\eta_2)(2g)=0\).

Source: derived here.
-/

@[expose] public noncomputable section

namespace MathlibExtTest.ExteriorDiskPairAdditiveControls

open CategoryTheory MonoidalCategory HomologicalComplex exteriorPower
open scoped TensorProduct

/-- The integer ring module is the endpoint module of the scalar disk pair.

\(A=\mathbb Z\).

Source: derived here. -/
abbrev A : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℤ

/-- The first coefficient functor tensors on the left with the two-element residue module.

\(F_2(X)=\mathbb Z/2\otimes_{\mathbb Z}X\).

Source: derived here. -/
abbrev F2 : ModuleCat.{0} ℤ ⥤ ModuleCat.{0} ℤ :=
  MonoidalCategory.tensorLeft (ModuleCat.of ℤ (ZMod 2))

private theorem residueTwo_smul (a : ZMod 2) : (2 : ℤ) • a = 0 := by
  calc
    _ = a + a := two_smul ℤ a
    _ = (2 : ZMod 2) * a := (two_mul a).symm
    _ = 0 := by norm_num

/-- Every tensor with the two-element residue module is annihilated by two.

\(2x=0\) for \(x\in F_2(X)\).

Source: derived here. -/
theorem tensorTwo_exponent (X : ModuleCat.{0} ℤ) (x : ZMod 2 ⊗[ℤ] X) : (2 : ℤ) • x = 0 := by
  induction x using TensorProduct.inductionOn with
  | tmul a m =>
    rw [TensorProduct.smul_tmul', residueTwo_smul, TensorProduct.zero_tmul]
  | add x y hx hy => rw [smul_add, hx, hy, zero_add]

/-- The coefficient tensor of the two integer units is nonzero.

\(1\otimes1\ne0\in F_2(\mathbb Z)\).

Source: derived here. -/
theorem tensorTwo_unit_ne_zero : ((1 : ZMod 2) ⊗ₜ[ℤ] (1 : ℤ)) ≠ 0 := by
  intro h
  have hu := congrArg (TensorProduct.rid ℤ (ZMod 2)) h
  norm_num at hu

/-- The coefficient unit is the natural transformation defined by the residue unit tensor.

\(\eta_{2,X}(x)=1\otimes x\).

Source: derived here. -/
def tensorTwoUnit : 𝟭 (ModuleCat.{0} ℤ) ⟶ F2 where
  app X := ModuleCat.ofHom (TensorProduct.mk ℤ (ZMod 2) X 1)
  naturality {X Y} f := by
    ext x
    change (1 : ZMod 2) ⊗ₜ[ℤ] f x =
      (TensorProduct.map (LinearMap.id : ZMod 2 →ₗ[ℤ] ZMod 2) f.hom)
        ((1 : ZMod 2) ⊗ₜ[ℤ] x)
    simp only [TensorProduct.map_tmul, LinearMap.id_apply]

/-- The integer mixed homology class is the inverse scalar coordinate of one.

\(g=\Phi_{\mathrm{id}}^{-1}(1)\).

Source: derived here. -/
def baseClass := (exteriorDiskPairCoefficientScalarIso ℤ (𝟭 (ModuleCat.{0} ℤ))).inv (1 : ℤ)

/-- The coefficient mixed homology class is the inverse coordinate of the unit tensor.

\(g_2=\Phi_{F_2}^{-1}(1\otimes1)\).

Source: derived here. -/
def modTwoClass :=
  (exteriorDiskPairCoefficientScalarIso ℤ F2).inv ((1 : ZMod 2) ⊗ₜ[ℤ] (1 : ℤ))

/-- The integer class has scalar coordinate one.

\(\Phi_{\mathrm{id}}(g)=1\).

Source: derived here. -/
theorem baseClass_coordinate :
    (exteriorDiskPairCoefficientScalarIso ℤ (𝟭 (ModuleCat.{0} ℤ))).hom baseClass = 1 :=
  congrArg (fun f => f (1 : ℤ))
    (exteriorDiskPairCoefficientScalarIso ℤ (𝟭 (ModuleCat.{0} ℤ))).inv_hom_id

/-- The coefficient class has scalar coordinate the unit tensor.

\(\Phi_{F_2}(g_2)=1\otimes1\).

Source: derived here. -/
theorem modTwoClass_coordinate :
    (exteriorDiskPairCoefficientScalarIso ℤ F2).hom modTwoClass =
      (1 : ZMod 2) ⊗ₜ[ℤ] (1 : ℤ) :=
  congrArg (fun f => f ((1 : ZMod 2) ⊗ₜ[ℤ] (1 : ℤ)))
    (exteriorDiskPairCoefficientScalarIso ℤ F2).inv_hom_id

/-- The coefficient homology class is nonzero.

\(g_2\ne0\).

Source: derived here. -/
theorem modTwoClass_ne_zero : modTwoClass ≠ 0 := by
  intro h
  apply tensorTwo_unit_ne_zero
  simpa only [modTwoClass_coordinate, map_zero] using
    congrArg (exteriorDiskPairCoefficientScalarIso ℤ F2).hom h

/-- The double of the integer homology class is nonzero.

\(2g\ne0\).

Source: derived here. -/
theorem baseClass_double_ne_zero : baseClass + baseClass ≠ 0 := by
  intro h
  have hu := congrArg (exteriorDiskPairCoefficientScalarIso ℤ (𝟭 (ModuleCat.{0} ℤ))).hom h
  norm_num [map_add, baseClass_coordinate, map_zero] at hu

/-- The double of the coefficient homology class is zero.

\(2g_2=0\).

Source: derived here. -/
theorem modTwoClass_double : modTwoClass + modTwoClass = 0 := by
  apply (ModuleCat.mono_iff_injective (exteriorDiskPairCoefficientScalarIso ℤ F2).hom).mp
    (inferInstance)
  rw [map_add, modTwoClass_coordinate, map_zero]
  exact (two_smul ℤ ((1 : ZMod 2) ⊗ₜ[ℤ] (1 : ℤ))).symm.trans
    (tensorTwo_exponent A ((1 : ZMod 2) ⊗ₜ[ℤ] (1 : ℤ)))

local notation "unitH" => HomologicalComplex.homologyMap
  ((tensorTwoUnit.mapHomologicalComplex (ComplexShape.down ℕ)).app (exteriorDiskPair ℤ A A)) 1

/-- The coefficient unit carries the integer mixed class to the coefficient mixed class.

\(H_1(\eta_2)(g)=g_2\).

Source: derived here. -/
theorem tensorTwoUnit_class : unitH baseClass = modTwoClass := by
  apply (ModuleCat.mono_iff_injective (exteriorDiskPairCoefficientScalarIso ℤ F2).hom).mp
    (inferInstance)
  have h := congrArg (fun f => f baseClass)
    (exteriorDiskPairCoefficientScalarIso_naturality ℤ (𝟭 (ModuleCat.{0} ℤ)) tensorTwoUnit)
  change (exteriorDiskPairCoefficientScalarIso ℤ F2).hom (unitH baseClass) =
    tensorTwoUnit.app A
      ((exteriorDiskPairCoefficientScalarIso ℤ (𝟭 (ModuleCat.{0} ℤ))).hom baseClass) at h
  rw [baseClass_coordinate] at h
  exact h.trans modTwoClass_coordinate.symm

/-- The coefficient unit kills the nonzero double of the integer mixed class.

\(H_1(\eta_2)(2g)=0\).

Source: derived here. -/
theorem tensorTwoUnit_double : unitH (baseClass + baseClass) = 0 := by
  rw [map_add, tensorTwoUnit_class, modTwoClass_double]

/-- The homology map of the noninvertible coefficient unit is not monic.

\(H_1(\eta_2)\text{ is not monic}\).

Source: derived here. -/
theorem tensorTwoUnit_not_mono : ¬Mono unitH := by
  intro h
  have hi := (ModuleCat.mono_iff_injective unitH).mp h
  apply baseClass_double_ne_zero
  apply hi
  rw [tensorTwoUnit_double, map_zero]

/-- Doubling is zero on the coefficient integer object.

\(1_{F_2(A)}+1_{F_2(A)}=0\).

Source: derived here. -/
theorem tensorTwo_doubling_zero : 𝟙 (F2.obj A) + 𝟙 (F2.obj A) = 0 := by
  ext x
  change x + x = 0
  exact (two_smul ℤ x).symm.trans (tensorTwo_exponent A x)

local notation "doubleH" => HomologicalComplex.homologyMap
  (exteriorDiskPairCoefficientScalarMap ℤ F2 2 1) 1

/-- The scalar coefficient chain map `(2,1)` has zero homology map.

\(H_1(F_2(E(2,1)))=0\).

Source: derived here. -/
theorem tensorTwo_scalar_homology_zero : doubleH = 0 :=
  (exteriorDiskPairCoefficientScalar_two_zero_iff ℤ F2).mpr tensorTwo_doubling_zero

/-- The scalar coefficient homology map is not monic on the nonzero homology object.

\(H_1(F_2(E(2,1)))\text{ is not monic}\).

Source: derived here. -/
theorem tensorTwo_scalar_not_mono : ¬Mono doubleH := by
  intro h
  have hi := (ModuleCat.mono_iff_injective doubleH).mp h
  apply modTwoClass_ne_zero
  apply hi
  rw [tensorTwo_scalar_homology_zero]
  rfl

/-- The scalar coefficient chain map `(2,1)` is not a quasi-isomorphism after tensoring with two.

\(F_2(E(2,1))\text{ is not a quasi-isomorphism}\).

Source: derived here. -/
theorem tensorTwo_scalar_not_quasiIso :
    ¬HomologicalComplex.QuasiIso (exteriorDiskPairCoefficientScalarMap ℤ F2 2 1) := by
  intro h
  letI := h
  letI : IsIso doubleH :=
    (HomologicalComplex.quasiIsoAt_iff_isIso_homologyMap
      (exteriorDiskPairCoefficientScalarMap ℤ F2 2 1) 1).mp (inferInstance)
  exact tensorTwo_scalar_not_mono (inferInstance)

end MathlibExtTest.ExteriorDiskPairAdditiveControls
