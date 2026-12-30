/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Abelian.RightDerived
public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
public import Mathlib.Data.ZMod.Basic

import Mathlib.Tactic.NormNum

/-!
# Integer restriction and the signed triple over the nine-element quotient ring

The native restriction functor is exact and has ordinary right-derived dimension
zero. Its triple coefficient is nonzero and square-zero. On the free rank-one
quotient module, doubling sends three to six, while tripling kills three.
These values distinguish the native cone boundary from its negative.
-/

@[expose] public noncomputable section

namespace CategoryTheory.IntegerNineLowerEdgeCoefficients

open Limits

/-- The nine-element quotient coefficient ring. -/
abbrev R := ZMod 9

/-- The free rank-one module over the quotient coefficient ring. -/
abbrev V : ModuleCat.{0} R := ModuleCat.of R R

/-- Native restriction along the integer quotient homomorphism. -/
abbrev integerNineRestriction : ModuleCat.{0} R ⥤ ModuleCat.{0} ℤ :=
  ModuleCat.restrictScalars (Int.castRingHom R)

/-- Doubling on the actual restricted modules. -/
def integerNineDouble : integerNineRestriction ⟶ integerNineRestriction :=
  𝟙 integerNineRestriction + 𝟙 integerNineRestriction

/-- Tripling on the actual restricted modules. -/
def integerNineTriple : integerNineRestriction ⟶ integerNineRestriction :=
  (𝟙 integerNineRestriction + 𝟙 integerNineRestriction) + 𝟙 integerNineRestriction

/-- Tripling on the original free rank-one quotient module. -/
def threeOnV : V ⟶ V := (𝟙 V + 𝟙 V) + 𝟙 V

@[simp]
theorem integerNineDouble_app_apply (M : ModuleCat.{0} R) (x : M) :
    (integerNineDouble.app M).hom x = x + x := rfl

@[simp]
theorem integerNineTriple_app_apply (M : ModuleCat.{0} R) (x : M) :
    (integerNineTriple.app M).hom x = (x + x) + x := rfl

@[simp]
theorem threeOnV_apply (x : R) : threeOnV.hom x = (x + x) + x := rfl

private theorem ninefold_add_eq_zero
    {M : Type*} [AddCommGroup M] [Module R M] (x : M) :
    (((x + x) + x) + ((x + x) + x)) + ((x + x) + x) = 0 := by
  let r : R := ((1 : R) + 1) + 1
  have hr : r * r = 0 := by
    dsimp [r]
    decide
  calc
    (((x + x) + x) + ((x + x) + x)) + ((x + x) + x) = r • (r • x) := by
      simp only [r, add_smul, one_smul]
    _ = (r * r) • x := (mul_smul r r x).symm
    _ = 0 := by rw [hr, zero_smul]

/-- The actual triple coefficient has square zero on every original module. -/
theorem integerNineTriple_comp_self : integerNineTriple ≫ integerNineTriple = 0 := by
  apply NatTrans.ext
  first | intro M | funext M
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (((x + x) + x) + ((x + x) + x)) + ((x + x) + x) = 0
  exact ninefold_add_eq_zero (M := M) x

/-- The original module map used by the native cone has square zero. -/
theorem threeOnV_comp_self : threeOnV ≫ threeOnV = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (((x + x) + x) + ((x + x) + x)) + ((x + x) + x) = 0
  exact ninefold_add_eq_zero (M := R) x

/-- Restriction computes the original triple as the actual triple coefficient component. -/
@[simp]
theorem integerNineRestriction_map_threeOnV :
    integerNineRestriction.map threeOnV = integerNineTriple.app V := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rfl

/-- The original triple map is nonzero, witnessed by the element one. -/
theorem threeOnV_ne_zero : threeOnV ≠ 0 := by
  intro h
  have hx := congrArg (fun f : V ⟶ V => f.hom (1 : R)) h
  change ((1 : R) + 1) + 1 = 0 at hx
  exact (by decide : ((1 : R) + 1) + 1 ≠ 0) hx

/-- The original triple differs from identity on the same module. -/
theorem threeOnV_ne_id : threeOnV ≠ 𝟙 V := by
  intro h
  have hx := congrArg (fun f : V ⟶ V => f.hom (1 : R)) h
  change ((1 : R) + 1) + 1 = 1 at hx
  exact (by decide : ((1 : R) + 1) + 1 ≠ 1) hx

/-- The original triple differs from its negative, which sends one to six. -/
theorem threeOnV_ne_neg : threeOnV ≠ -threeOnV := by
  intro h
  have hx := congrArg (fun f : V ⟶ V => f.hom (1 : R)) h
  change ((1 : R) + 1) + 1 = -(((1 : R) + 1) + 1) at hx
  exact (by decide : ((1 : R) + 1) + 1 ≠ -(((1 : R) + 1) + 1)) hx

/-- The original triple is nonzero, has square zero, and fails to be monic. -/
theorem threeOnV_not_mono : ¬ Mono threeOnV := by
  intro h
  letI : Mono threeOnV := h
  have hc : threeOnV ≫ threeOnV = (0 : V ⟶ V) ≫ threeOnV := by
    simpa only [CategoryTheory.Limits.zero_comp] using threeOnV_comp_self
  exact threeOnV_ne_zero ((cancel_mono threeOnV).mp hc)

/-- The original triple fails to be epic for the same nonzero square-zero reason. -/
theorem threeOnV_not_epi : ¬ Epi threeOnV := by
  intro h
  letI : Epi threeOnV := h
  have hc : threeOnV ≫ threeOnV = threeOnV ≫ (0 : V ⟶ V) := by
    simpa only [CategoryTheory.Limits.comp_zero] using threeOnV_comp_self
  exact threeOnV_ne_zero ((cancel_epi threeOnV).mp hc)

/-- The actual triple coefficient is nonzero on the free rank-one module. -/
theorem integerNineTriple_ne_zero : integerNineTriple ≠ 0 := by
  intro h
  have hx := congrArg
    (fun η : integerNineRestriction ⟶ integerNineRestriction => (η.app V).hom (1 : R)) h
  change ((1 : R) + 1) + 1 = 0 at hx
  exact (by decide : ((1 : R) + 1) + 1 ≠ 0) hx

/-- The actual triple coefficient differs from identity. -/
theorem integerNineTriple_ne_id : integerNineTriple ≠ 𝟙 integerNineRestriction := by
  intro h
  have hx := congrArg
    (fun η : integerNineRestriction ⟶ integerNineRestriction => (η.app V).hom (1 : R)) h
  change ((1 : R) + 1) + 1 = 1 at hx
  exact (by decide : ((1 : R) + 1) + 1 ≠ 1) hx

/-- The actual triple coefficient retains the distinction between three and negative three. -/
theorem integerNineTriple_ne_neg : integerNineTriple ≠ -integerNineTriple := by
  intro h
  have hx := congrArg
    (fun η : integerNineRestriction ⟶ integerNineRestriction => (η.app V).hom (1 : R)) h
  change ((1 : R) + 1) + 1 = -(((1 : R) + 1) + 1) at hx
  exact (by decide : ((1 : R) + 1) + 1 ≠ -(((1 : R) + 1) + 1)) hx

/-- Doubling the positive native boundary value gives six. -/
@[simp]
theorem integerNineDouble_three_apply : (integerNineDouble.app V).hom (3 : R) = (6 : R) := by
  change (3 : R) + 3 = 6
  decide

/-- The square-zero triple coefficient kills the positive boundary value three. -/
@[simp]
theorem integerNineTriple_three_apply : (integerNineTriple.app V).hom (3 : R) = 0 := by
  change ((3 : R) + 3) + 3 = 0
  decide

/-- Three is a nonzero quotient-ring value. -/
theorem three_ne_zero : (3 : R) ≠ 0 := by decide

/-- The positive and negative boundary values remain distinct in the quotient ring. -/
theorem three_ne_six : (3 : R) ≠ 6 := by decide

/-- Exact native restriction supplies its genuine ordinary dimension-zero certificate. -/
theorem integerNineRestriction_dimension_zero :
    ∀ (X : ModuleCat.{0} R) (p : ℕ), 0 < p →
      IsZero ((integerNineRestriction.rightDerived p).obj X) := by
  intro X p hp
  cases p with
  | zero => omega
  | succ p =>
    let I : InjectiveResolution X :=
      Classical.choice (HasInjectiveResolution.out (Z := X))
    have hExact : ((integerNineRestriction.mapHomologicalComplex (ComplexShape.up ℕ)).obj
        I.cocomplex).ExactAt (p + 1) := by
      change ((I.cocomplex.sc (p + 1)).map integerNineRestriction).Exact
      exact (I.cocomplex_exactAt_succ p).map integerNineRestriction
    exact hExact.isZero_homology.of_iso
      (I.isoRightDerivedObj integerNineRestriction (p + 1))

end CategoryTheory.IntegerNineLowerEdgeCoefficients
