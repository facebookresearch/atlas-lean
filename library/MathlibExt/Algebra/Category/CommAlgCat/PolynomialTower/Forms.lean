/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/

module

public import MathlibExt.LinearAlgebra.ExteriorPower.ProductFiltration
public import Mathlib.RingTheory.Kaehler.JacobiZariski

/-!
# Actual two-polynomial-level form modules and their finite filtration

Given original generator presentations k[I]→K and K[J]→A, the native composite
presentation has source k[I][J] and its original augmentation to A. The native
cotangent-space basis decomposition splits its actual ordinary form module
into base and relative parts. Its two maps are the native maps of the original
presentations; no desired splitting or transitivity comparison is input.

Exterior powers of this actual module have the finite mixed filtration with
successive grades Λ^i(base)⊗Λ^(m−i)(relative), including both zero weights.
This is the module-level prerequisite for a compatible two-stage simplicial
resolution filtration. It does not identify the naive H1 module with all
canonical AQ degrees or assert the higher Jacobi–Zariski spectral sequence.

All rings and generator types have independent original universes. No field,
flat coefficient, finite generator type, or Small hypothesis is imposed.
Source proposal; native verification is unexecuted.
-/

@[expose] public section

noncomputable section

open scoped TensorProduct

universe u v w s t

namespace CommAlgCat.PolynomialTower

variable {k : Type u} {K : Type v} {A : Type w}
  [CommRing k] [CommRing K] [CommRing A]
  [Algebra k K] [Algebra k A] [Algebra K A] [IsScalarTower k K A]
  {I : Type s} {J : Type t}
  (P : Algebra.Generators k K I) (Q : Algebra.Generators K A J)

/-- The actual form module of the original composite polynomial presentation. -/
abbrev absoluteForms := (Q.comp P).toExtension.CotangentSpace

/-- The original base-presentation form module, extended to the actual target A. -/
abbrev baseForms := A ⊗[K] P.toExtension.CotangentSpace

/-- The actual relative-presentation form module. -/
abbrev relativeForms := Q.toExtension.CotangentSpace

/-- Native two-level polynomial coordinates; the first factor is the base form module. -/
def ordinaryEquiv : absoluteForms P Q ≃ₗ[A] baseForms (A := A) P × relativeForms Q :=
  (Algebra.Generators.CotangentSpace.compEquiv (R := k) (S := K) (T := A) Q P).trans
    (LinearEquiv.prodComm A (relativeForms Q) (baseForms (A := A) P))

/-- The original base-presentation inclusion after scalar extension to A. -/
def baseMap : baseForms (A := A) P →ₗ[A] absoluteForms P Q :=
  (Algebra.Extension.CotangentSpace.map (Q.toComp P).toExtensionHom).liftBaseChange A

/-- The original projection to the relative-presentation form module. -/
def relativeMap : absoluteForms P Q →ₗ[A] relativeForms Q :=
  Algebra.Extension.CotangentSpace.map (Q.ofComp P).toExtensionHom

/-- The earned coordinates identify the actual base map with the original inclusion. -/
theorem ordinaryEquiv_baseMap (x : baseForms (A := A) P) :
    ordinaryEquiv P Q (baseMap P Q x) = (x, 0) := by
  rw [show baseMap P Q x =
      (Algebra.Generators.CotangentSpace.compEquiv (R := k) (S := K) (T := A) Q P).symm (0, x) from
    (Algebra.Generators.CotangentSpace.compEquiv_symm_zero (R := k) (S := K) (T := A) Q P x).symm]
  simp only [ordinaryEquiv, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  rfl

/-- The earned coordinates identify the actual relative map with the original projection. -/
theorem relativeMap_ordinaryEquiv (x : absoluteForms P Q) :
    relativeMap P Q x = (ordinaryEquiv P Q x).2 :=
  (Algebra.Generators.CotangentSpace.fst_compEquiv_apply (R := k) (S := K) (T := A) Q P x).symm

theorem baseMap_injective : Function.Injective (baseMap P Q) :=
  Algebra.Generators.CotangentSpace.map_toComp_injective Q P

theorem relativeMap_surjective : Function.Surjective (relativeMap P Q) :=
  Algebra.Generators.CotangentSpace.map_ofComp_surjective Q P

/-- The module-level transitivity row is exact for the actual original maps. -/
theorem ordinary_exact : Function.Exact (baseMap P Q) (relativeMap P Q) :=
  Algebra.Generators.CotangentSpace.exact Q P

/-- The actual exterior module of the absolute two-polynomial-level presentation. -/
abbrev forms (m : ℕ) := ⋀[A]^m (absoluteForms P Q)

/-- The finite filtration is transported through the earned original ordinary form coordinates. -/
abbrev formFiltration (m i : ℕ) : Submodule A (forms P Q m) :=
  exteriorPower.ProductFiltration.transportedFiltration
    A (baseForms (A := A) P) (relativeForms Q) (ordinaryEquiv P Q) m i

abbrev nextFormStage (m i : ℕ) : Submodule A (formFiltration P Q m i) :=
  exteriorPower.ProductFiltration.transportedNextStage
    A (baseForms (A := A) P) (relativeForms Q) (ordinaryEquiv P Q) m i

/-- The native quotient uses the actual stage monoid and its unchanged A-module action. -/
local instance formFiltration_addCommGroup (m i : ℕ) :
    AddCommGroup (formFiltration P Q m i) := Module.addCommMonoidToAddCommGroup A

/-- The original quotient of adjacent form-filtration stages. -/
abbrev associatedForms (m i : ℕ) := formFiltration P Q m i ⧸ nextFormStage P Q m i

/-- All actual graded pieces have the printed complementary exterior-weight shape. -/
def associatedFormsEquiv (m i : ℕ) (hi : i ≤ m) :
    associatedForms P Q m i ≃ₗ[A]
      (⋀[A]^i (baseForms (A := A) P)) ⊗[A] (⋀[A]^(m - i) (relativeForms Q)) :=
  exteriorPower.ProductFiltration.transportedAssociatedGradedEquiv
    A (baseForms (A := A) P) (relativeForms Q) (ordinaryEquiv P Q) m i hi

end CommAlgCat.PolynomialTower

end
