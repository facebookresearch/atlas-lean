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

public import MathlibExt.Algebra.Homology.ShortComplex.UnitScale
public import MathlibExt.Algebra.Homology.TensorSignsDownInt
public import Mathlib.Algebra.Homology.HomologicalComplex
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.CategoryTheory.Linear.Basic

/-!
# Normalizing a fixed integer-unit differential

Multiplying every cochain differential by a fixed integer unit is removed
by the degree-p component u^p. This is an actual complex isomorphism for
all integer degrees, followed by native homology transport.
-/

@[expose] public noncomputable section

namespace HomologicalComplex

open CategoryTheory CategoryTheory.Limits

variable {C : Type*} [Category* C] [Abelian C]

/-- The complex obtained by multiplying each differential by a fixed integer unit. -/
noncomputable def integerUnitScaled {ι : Type*} {c : ComplexShape ι}
    (K : HomologicalComplex C c) (u : ℤˣ) : HomologicalComplex C c where
  X := K.X
  d i j := u • K.d i j
  shape i j hij := by rw [K.shape i j hij, smul_zero]
  d_comp_d' i j k _ _ := by
    calc
      (u • K.d i j) ≫ (u • K.d j k) = u • (u • (K.d i j ≫ K.d j k)) := by
        rw [Linear.units_smul_comp, Linear.comp_units_smul]
      _ = 0 := by rw [K.d_comp_d i j k, smul_zero, smul_zero]

/-- Multiplication by the degree power of the unit identifies the two cochain complexes. -/
noncomputable def integerUnitScaledCochainIso (K : CochainComplex C ℤ)
    (u : ℤˣ) : K ≅ K.integerUnitScaled u :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n => ShortComplex.unitSmulSelfIso (u ^ n) (K.X n)) (by
      intro i j hij
      change (u ^ i • 𝟙 (K.X i)) ≫ (u • K.d i j) =
        K.d i j ≫ (u ^ j • 𝟙 (K.X j))
      rw [Linear.units_smul_comp, Category.id_comp,
        Linear.comp_units_smul, Category.comp_id, ← mul_smul]
      have hi : i + 1 = j := by
        change i + 1 = j at hij
        exact hij
      have hu : u ^ i * u = u ^ (i + 1) := by
        simpa only [zpow_one] using (zpow_add u i (1 : ℤ)).symm
      rw [hu, hi])

/-- Scaling by an integer unit preserves all cohomology objects. -/
noncomputable def integerUnitScaledCochainHomologyIso (K : CochainComplex C ℤ)
    (u : ℤˣ) (n : ℤ) : (K.integerUnitScaled u).homology n ≅ K.homology n :=
  (HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) n).mapIso
    (K.integerUnitScaledCochainIso u).symm

end HomologicalComplex
