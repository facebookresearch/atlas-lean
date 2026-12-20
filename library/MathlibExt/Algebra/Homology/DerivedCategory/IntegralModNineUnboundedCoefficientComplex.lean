/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Data.ZMod.Basic

/-!
# Torsion coefficient classes in an unbounded complex

The zero-differential complex with term ℤ/9 in every integer degree has
cohomology ℤ/9 in every degree. Multiplication by 3 sends the class of 1 to
the nonzero class of 3 and sends that class to zero. Its cohomology map is
not surjective and differs from the identity.
-/

@[expose] public noncomputable section

namespace CochainComplex

open CategoryTheory CategoryTheory.Limits

/-- The integral coefficient complex with term ℤ/9 in every degree and zero differentials. -/
def integralModNineUnboundedZero : CochainComplex (ModuleCat ℤ) ℤ where
  X _ := ModuleCat.of ℤ (ZMod 9)
  d _ _ := 0
  shape _ _ _ := rfl
  d_comp_d' _ _ _ _ _ := by simp

/-- The cycle and homology projection isomorphisms give the degreewise coefficient chart. -/
def integralModNineUnboundedHomologyIso (i : ℤ) :
    integralModNineUnboundedZero.homology i ≅ ModuleCat.of ℤ (ZMod 9) :=
  (integralModNineUnboundedZero.isoHomologyπ ((ComplexShape.up ℤ).prev i) i rfl rfl).symm ≪≫
    integralModNineUnboundedZero.iCyclesIso i ((ComplexShape.up ℤ).next i) rfl rfl

/-- A coefficient defines a cohomology class through the inverse coefficient chart. -/
def integralModNineUnboundedClass (i : ℤ) (x : ZMod 9) :
    integralModNineUnboundedZero.homology i :=
  (integralModNineUnboundedHomologyIso i).inv.hom x

/-- Reading a coefficient class recovers its defining coefficient. -/
theorem integralModNineUnboundedClass_read (i : ℤ) (x : ZMod 9) :
    (integralModNineUnboundedHomologyIso i).hom.hom
      (integralModNineUnboundedClass i x) = x := by
  change ((integralModNineUnboundedHomologyIso i).inv ≫
    (integralModNineUnboundedHomologyIso i).hom).hom x = x
  rw [Iso.inv_hom_id]

/-- Reconstructing a class from its coefficient gives the same cohomology class. -/
theorem integralModNineUnboundedClass_of_read (i : ℤ)
    (y : integralModNineUnboundedZero.homology i) :
    integralModNineUnboundedClass i ((integralModNineUnboundedHomologyIso i).hom.hom y) =
      y := by
  change ((integralModNineUnboundedHomologyIso i).hom ≫
    (integralModNineUnboundedHomologyIso i).inv).hom y = y
  rw [Iso.hom_inv_id]

/-- The class of 3 is nonzero in every integer degree. -/
theorem integralModNineUnboundedClass_three_ne_zero (i : ℤ) :
    integralModNineUnboundedClass i (3 : ZMod 9) ≠ 0 := by
  intro h
  have hx := congrArg ((integralModNineUnboundedHomologyIso i).hom.hom) h
  rw [integralModNineUnboundedClass_read, map_zero] at hx
  exact (by decide : (3 : ZMod 9) ≠ 0) hx

/-- Multiplication by 3 acts on the coefficient represented by each cohomology class. -/
theorem integralModNineUnboundedHomology_mul3_class (i : ℤ) (x : ZMod 9) :
    (HomologicalComplex.homologyMap ((3 : ℕ) • 𝟙 integralModNineUnboundedZero) i).hom
        (integralModNineUnboundedClass i x) =
      integralModNineUnboundedClass i ((3 : ℕ) • x) := by
  change ((HomologicalComplex.homologyFunctor (ModuleCat ℤ) (ComplexShape.up ℤ) i).map
    ((3 : ℕ) • 𝟙 integralModNineUnboundedZero)).hom
      (integralModNineUnboundedClass i x) = integralModNineUnboundedClass i ((3 : ℕ) • x)
  rw [Functor.map_nsmul, Functor.map_id]
  change (3 : ℕ) • integralModNineUnboundedClass i x =
    integralModNineUnboundedClass i ((3 : ℕ) • x)
  exact (map_nsmul (integralModNineUnboundedHomologyIso i).inv.hom 3 x).symm

/-- The class of 1 maps to the nonzero class of 3. -/
theorem integralModNineUnboundedHomology_mul3_one (i : ℤ) :
    (HomologicalComplex.homologyMap ((3 : ℕ) • 𝟙 integralModNineUnboundedZero) i).hom
        (integralModNineUnboundedClass i (1 : ZMod 9)) =
      integralModNineUnboundedClass i (3 : ZMod 9) := by
  have h : (3 : ℕ) • (1 : ZMod 9) = 3 := by decide
  simpa only [h] using integralModNineUnboundedHomology_mul3_class i (1 : ZMod 9)

/-- The second multiplication-by-3 step sends the class of 3 to zero. -/
theorem integralModNineUnboundedHomology_mul3_three (i : ℤ) :
    (HomologicalComplex.homologyMap ((3 : ℕ) • 𝟙 integralModNineUnboundedZero) i).hom
      (integralModNineUnboundedClass i (3 : ZMod 9)) = 0 := by
  have h : (3 : ℕ) • (3 : ZMod 9) = 0 := by decide
  calc
    _ = integralModNineUnboundedClass i ((3 : ℕ) • (3 : ZMod 9)) :=
      integralModNineUnboundedHomology_mul3_class i (3 : ZMod 9)
    _ = integralModNineUnboundedClass i (0 : ZMod 9) :=
      congrArg (integralModNineUnboundedClass i) h
    _ = 0 := map_zero (integralModNineUnboundedHomologyIso i).inv.hom

/-- The cohomology action of multiplication by 3 differs from the identity map. -/
theorem integralModNineUnboundedHomology_mul3_ne_identity (i : ℤ) :
    HomologicalComplex.homologyMap ((3 : ℕ) • 𝟙 integralModNineUnboundedZero) i ≠
      𝟙 (integralModNineUnboundedZero.homology i) := by
  intro h
  have hx := congrArg (fun f => f.hom (integralModNineUnboundedClass i (1 : ZMod 9))) h
  change (HomologicalComplex.homologyMap ((3 : ℕ) • 𝟙 integralModNineUnboundedZero) i).hom
      (integralModNineUnboundedClass i (1 : ZMod 9)) =
    integralModNineUnboundedClass i (1 : ZMod 9) at hx
  rw [integralModNineUnboundedHomology_mul3_one] at hx
  have hc := congrArg ((integralModNineUnboundedHomologyIso i).hom.hom) hx
  rw [integralModNineUnboundedClass_read, integralModNineUnboundedClass_read] at hc
  exact (by decide : (3 : ZMod 9) ≠ 1) hc

/-- The class of 1 has no preimage under the multiplication-by-3 cohomology map. -/
theorem integralModNineUnboundedHomology_mul3_not_surjective (i : ℤ) :
    ¬ Function.Surjective
      (HomologicalComplex.homologyMap ((3 : ℕ) • 𝟙 integralModNineUnboundedZero) i).hom := by
  intro h
  obtain ⟨y, hy⟩ := h (integralModNineUnboundedClass i (1 : ZMod 9))
  rw [← integralModNineUnboundedClass_of_read i y,
    integralModNineUnboundedHomology_mul3_class] at hy
  have hc := congrArg ((integralModNineUnboundedHomologyIso i).hom.hom) hy
  rw [integralModNineUnboundedClass_read, integralModNineUnboundedClass_read] at hc
  have hmiss : ∀ x : ZMod 9, (3 : ℕ) • x ≠ 1 := by decide
  exact hmiss ((integralModNineUnboundedHomologyIso i).hom.hom y) hc

end CochainComplex
