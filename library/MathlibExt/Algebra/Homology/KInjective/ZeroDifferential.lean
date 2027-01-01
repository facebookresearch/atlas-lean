/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.HomotopyCategory.KInjective
public import Mathlib.Algebra.Homology.Single

/-!
# Zero-differential complexes of injectives

Exactness of the original source short complex lets each component of a
chain map extend across its outgoing differential. These extensions give
a native null homotopy in an arbitrary complex shape when the target
differential is zero. For integer cochain complexes this proves
K-injectivity without a boundedness or product hypothesis.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u v w

namespace Homotopy

variable {C : Type u} [Category.{v} C] [Abelian C]
    {I : Type w} {c : ComplexShape I} {K L : HomologicalComplex C c}
    (f : K ⟶ L) (hL : ∀ i j, L.d i j = 0) (hK : K.Acyclic)
    [∀ i, Injective (L.X i)]

/-- Extend the original component across the original outgoing differential. -/
def zeroDifferentialComponent (i : I) : K.xNext i ⟶ L.X i :=
  ((K.exactAt_iff i).mp (hK i)).descToInjective (f.f i) (by
    change K.d (c.prev i) i ≫ f.f i = 0
    rw [← f.comm (c.prev i) i, hL, comp_zero])

/-- The extension retains the original component of the chain map. -/
@[reassoc]
theorem dFrom_zeroDifferentialComponent (i : I) :
    K.dFrom i ≫ zeroDifferentialComponent f hL hK i = f.f i := by
  dsimp only [zeroDifferentialComponent]
  exact ShortComplex.Exact.comp_descToInjective
    ((K.exactAt_iff i).mp (hK i)) (J := L.X i) (f.f i) (by
      change K.d (c.prev i) i ≫ f.f i = 0
      rw [← f.comm (c.prev i) i, hL, comp_zero])

/-- Native null homotopy for an acyclic source and a zero-differential injective target. -/
def toZeroOfZeroDifferential : Homotopy f 0 := by
  classical
  let h : ∀ i j, c.Rel j i → (K.X i ⟶ L.X j) := fun i j hij => by
    obtain rfl := c.next_eq' hij
    exact zeroDifferentialComponent f hL hK j
  refine (Homotopy.ofEq ?_).trans (Homotopy.nullHomotopy' h)
  apply HomologicalComplex.hom_ext
  intro i
  change f.f i = K.d i (c.next i) ≫
      (if hi : c.Rel i (c.next i) then h (c.next i) i hi else 0) +
    (if hi : c.Rel (c.prev i) i then h i (c.prev i) hi else 0) ≫ L.d (c.prev i) i
  rw [hL, comp_zero, add_zero]
  by_cases hi : c.Rel i (c.next i)
  · rw [dite_eq_left hi]
    change f.f i = K.dFrom i ≫ zeroDifferentialComponent f hL hK i
    exact (dFrom_zeroDifferentialComponent f hL hK i).symm
  · rw [dite_eq_right hi, comp_zero]
    have hf := dFrom_zeroDifferentialComponent f hL hK i
    change K.d i (c.next i) ≫ _ = f.f i at hf
    rw [K.shape _ _ hi, zero_comp] at hf
    exact hf.symm

end Homotopy

namespace CochainComplex

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- An unbounded zero-differential cochain complex of injectives is K-injective. -/
theorem isKInjective_of_zero_differential (L : CochainComplex C ℤ)
    (hL : ∀ i j, L.d i j = 0) [∀ i, Injective (L.X i)] : L.IsKInjective where
  nonempty_homotopy_zero f hK := ⟨Homotopy.toZeroOfZeroDifferential f hL hK⟩

/-- The existing native single complex on an injective object is K-injective. -/
theorem isKInjective_single (J : C) [Injective J] (i : ℤ) :
    CochainComplex.IsKInjective
      ((HomologicalComplex.single C (.up ℤ) i).obj J : CochainComplex C ℤ) := by
  haveI : ∀ q, Injective (((HomologicalComplex.single C (.up ℤ) i).obj J).X q) := by
    intro q
    by_cases hq : q = i
    · exact Injective.of_iso
        (HomologicalComplex.singleObjXIsoOfEq (.up ℤ) i J q hq).symm
        (inferInstance : Injective J)
    · exact (HomologicalComplex.isZero_single_obj_X (.up ℤ) i J q hq).injective
  exact isKInjective_of_zero_differential
    ((HomologicalComplex.single C (.up ℤ) i).obj J : CochainComplex C ℤ)
    (fun p q => HomologicalComplex.single_obj_d (.up ℤ) i J p q)

end CochainComplex
