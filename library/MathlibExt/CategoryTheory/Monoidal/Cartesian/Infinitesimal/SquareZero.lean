/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Monoidal.Ring
public import Mathlib.CategoryTheory.Limits.Shapes.Equalizers

/-!
# The object of first-order infinitesimals

Let `R` be a ring object in a cartesian monoidal category `C`, with a chosen equalizer of the
squaring morphism `𝟙 R * 𝟙 R`, that is `x ↦ x * x`, and the zero morphism `0 : R ⟶ R`. The
object of first-order infinitesimals `firstOrderInfinitesimals R` is this equalizer: the
subobject `D = {d ∈ R | d * d = 0}` of `R`, with coordinate `ι : D ⟶ R`.

For every parameter object `T`, a morphism `d : T ⟶ R` factors through `ι` exactly when
`d * d = 0` in the ring `T ⟶ R`, and then uniquely (`existsUnique_lift_iff`); so morphisms
`T ⟶ D` are the square-zero morphisms `T ⟶ R`, naturally in `T` (`homEquiv`). The zero of `R`
factors through the point `0_D : 𝟙_ C ⟶ D`, and every equalizer of the same pair is isomorphic
to `D` over `R` (`isoOfIsLimit`). For a commutative ring object, `R` acts on `D` by
multiplication, `(r, d) ↦ r * d`.

Only this one equalizer is assumed: no other limits, no closed structure, and no hypothesis on
`R` such as being a field, nontrivial or of a given characteristic. Mathlib's ring objects are
stated for a braided cartesian monoidal category; a cartesian monoidal category has exactly one
braiding.

## References

* A. Kock, *Synthetic Differential Geometry*, 2nd ed., London Math. Soc. Lecture Note Ser. 333,
  Cambridge University Press, 2006, §I.1 (the definition of `D`) and §II.5.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory Limits
open CartesianMonoidalCategory (fst snd toUnit toUnit_unique leftUnitor_hom whiskerRight_fst
  whiskerRight_snd whiskerLeft_fst whiskerLeft_snd whiskerRight_fst_assoc whiskerRight_snd_assoc
  whiskerLeft_fst_assoc whiskerLeft_snd_assoc associator_hom_fst associator_hom_snd_fst
  associator_hom_snd_snd associator_hom_snd_snd_assoc)
open scoped AddMonObj RingObj

namespace CategoryTheory

universe v u

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]

section Ring

variable (R : C) [RingObj R] [HasEqualizer (𝟙 R * 𝟙 R) (0 : R ⟶ R)]

/-- For a ring object `R` with a chosen equalizer of squaring `𝟙 R * 𝟙 R` (the morphism
`x ↦ x * x`) and the zero morphism `0 : R ⟶ R`, the object of first-order infinitesimals is that
equalizer: the subobject `D = {d ∈ R | d * d = 0}` of `R`. -/
def firstOrderInfinitesimals : C :=
  equalizer (𝟙 R * 𝟙 R) (0 : R ⟶ R)

namespace firstOrderInfinitesimals

/-- The coordinate `ι : D ⟶ R` of the object of first-order infinitesimals
`D = firstOrderInfinitesimals R`: the inclusion of the equalizer of `𝟙 R * 𝟙 R` and `0`. -/
def ι : firstOrderInfinitesimals R ⟶ R :=
  equalizer.ι (𝟙 R * 𝟙 R) (0 : R ⟶ R)

/-- The coordinate of the object of first-order infinitesimals is a monomorphism. -/
instance : Mono (ι R) :=
  inferInstanceAs (Mono (equalizer.ι (𝟙 R * 𝟙 R) (0 : R ⟶ R)))

/-- The coordinate of the object of first-order infinitesimals `D` squares to zero:
`ι * ι = 0` in the ring `D ⟶ R`. -/
theorem ι_mul_ι : ι R * ι R = 0 := by
  have h := equalizer.condition (𝟙 R * 𝟙 R) (0 : R ⟶ R)
  rwa [MonObj.comp_mul, Category.comp_id, AddMonObj.comp_zero] at h

/-- For every generalized element `x : T ⟶ D`, its coordinate `x ≫ ι` squares to zero. -/
theorem comp_ι_mul_comp_ι {T : C} (x : T ⟶ firstOrderInfinitesimals R) :
    (x ≫ ι R) * (x ≫ ι R) = 0 := by
  rw [← MonObj.comp_mul, ι_mul_ι, AddMonObj.comp_zero]

variable {R}

/-- The factorization `T ⟶ D` through the object of first-order infinitesimals of a morphism
`d : T ⟶ R` with `d * d = 0`: the equalizer lift `equalizer.lift d _`. -/
def lift {T : C} (d : T ⟶ R) (hd : d * d = 0) : T ⟶ firstOrderInfinitesimals R :=
  equalizer.lift d (by rw [MonObj.comp_mul, Category.comp_id, hd, AddMonObj.comp_zero])

/-- The factorization of `d` has coordinate `d`. -/
@[reassoc (attr := simp)]
theorem lift_ι {T : C} (d : T ⟶ R) (hd : d * d = 0) : lift d hd ≫ ι R = d :=
  equalizer.lift_ι _ _

/-- Two generalized elements of the object of first-order infinitesimals with the same
coordinate are equal. -/
@[ext]
theorem hom_ext {T : C} {x y : T ⟶ firstOrderInfinitesimals R} (h : x ≫ ι R = y ≫ ι R) :
    x = y :=
  (cancel_mono (ι R)).1 h

/-- Restricting the factorization of `d` along `q : T' ⟶ T` gives the factorization of
`q ≫ d`. -/
theorem comp_lift {T T' : C} (q : T' ⟶ T) (d : T ⟶ R) (hd : d * d = 0) :
    q ≫ lift d hd = lift (q ≫ d) (by rw [← MonObj.comp_mul, hd, AddMonObj.comp_zero]) :=
  hom_ext (by simp)

/-- A morphism `d : T ⟶ R` factors through the coordinate `ι : D ⟶ R` if and only if
`d * d = 0`, and then the factorization is unique. -/
theorem existsUnique_lift_iff {T : C} (d : T ⟶ R) :
    (∃! x : T ⟶ firstOrderInfinitesimals R, x ≫ ι R = d) ↔ d * d = 0 := by
  constructor
  · rintro ⟨x, rfl, -⟩
    exact comp_ι_mul_comp_ι R x
  · intro hd
    exact ⟨lift d hd, lift_ι d hd, fun x hx ↦ hom_ext (by rw [hx, lift_ι])⟩

variable (R)

/-- The bijection `(T ⟶ D) ≃ {d : T ⟶ R // d * d = 0}` between generalized elements of the
object of first-order infinitesimals and square-zero generalized elements of `R`: it sends `x`
to its coordinate `x ≫ ι`, and its inverse sends `d` to `lift d`. -/
@[simps]
def homEquiv (T : C) : (T ⟶ firstOrderInfinitesimals R) ≃ {d : T ⟶ R // d * d = 0} where
  toFun x := ⟨x ≫ ι R, comp_ι_mul_comp_ι R x⟩
  invFun d := lift d.1 d.2
  left_inv _ := hom_ext (lift_ι _ _)
  right_inv _ := Subtype.ext (lift_ι _ _)

/-- The bijection `homEquiv` is natural in the parameter object: the coordinate of `q ≫ x` is
`q ≫ (x ≫ ι)`. -/
theorem homEquiv_comp {T T' : C} (q : T' ⟶ T) (x : T ⟶ firstOrderInfinitesimals R) :
    ((homEquiv R T') (q ≫ x)).1 = q ≫ ((homEquiv R T) x).1 :=
  Category.assoc _ _ _

/-- The point `0_D : 𝟙_ C ⟶ D` of the object of first-order infinitesimals: the factorization
of the zero `0 : 𝟙_ C ⟶ R`. -/
def zero : 𝟙_ C ⟶ firstOrderInfinitesimals R :=
  lift 0 (zero_mul 0)

/-- The point `0_D` has coordinate `0`. -/
@[reassoc (attr := simp)]
theorem zero_ι : zero R ≫ ι R = 0 :=
  lift_ι _ _

/-- At every parameter object `T`, the point `0_D` has coordinate `0 : T ⟶ R`. -/
@[reassoc]
theorem toUnit_zero_ι (T : C) : (toUnit T ≫ zero R) ≫ ι R = 0 := by
  rw [Category.assoc, zero_ι, AddMonObj.comp_zero]

variable {R}

/-- The isomorphism `c.pt ≅ D` from the vertex of an equalizer `c` of `𝟙 R * 𝟙 R` and `0`: its
two morphisms are the factorizations of `c.ι` through `ι` and of `ι` through `c.ι` given by the
universal properties of the two equalizers. -/
def isoOfIsLimit {c : Fork (𝟙 R * 𝟙 R) (0 : R ⟶ R)} (hc : IsLimit c) :
    c.pt ≅ firstOrderInfinitesimals R :=
  IsLimit.conePointUniqueUpToIso hc (limit.isLimit _)

/-- The isomorphism `isoOfIsLimit hc` preserves coordinates: it sends `c.ι` to `ι`. -/
@[reassoc (attr := simp)]
theorem isoOfIsLimit_hom_ι {c : Fork (𝟙 R * 𝟙 R) (0 : R ⟶ R)} (hc : IsLimit c) :
    (isoOfIsLimit hc).hom ≫ ι R = c.ι :=
  IsLimit.conePointUniqueUpToIso_hom_comp hc (limit.isLimit _) WalkingParallelPair.zero

/-- The inverse of `isoOfIsLimit hc` sends `ι` to `c.ι`. -/
@[reassoc (attr := simp)]
theorem isoOfIsLimit_inv_ι {c : Fork (𝟙 R * 𝟙 R) (0 : R ⟶ R)} (hc : IsLimit c) :
    (isoOfIsLimit hc).inv ≫ c.ι = ι R :=
  IsLimit.conePointUniqueUpToIso_inv_comp hc (limit.isLimit _) WalkingParallelPair.zero

end firstOrderInfinitesimals

end Ring

section Comm

open scoped CommRingObj

variable (R : C) [CommRingObj R] [HasEqualizer (𝟙 R * 𝟙 R) (0 : R ⟶ R)]

namespace firstOrderInfinitesimals

/-- For a commutative ring object `R`, the multiplicative monoid of `R` acts on `D` by
multiplication: the action `R ⊗ D ⟶ D` is `(r, d) ↦ r * d`, the factorization of
`fst * (snd ≫ ι)` through `ι`. -/
instance : ModObj R (firstOrderInfinitesimals R) where
  smul := lift (fst R _ * (snd R _ ≫ ι R)) (by
    rw [mul_mul_mul_comm, comp_ι_mul_comp_ι, mul_zero])
  one_smul := hom_ext (by
    have h : fst (𝟙_ C) (firstOrderInfinitesimals R) ≫ MonObj.one = (1 : _ ⟶ R) := by
      rw [Hom.one_def, toUnit_unique (fst _ _) (toUnit _)]
    simp only [selfLeftAction_actionHomLeft, selfLeftAction_actionUnitIso, Category.assoc, lift_ι,
      MonObj.comp_mul, whiskerRight_fst, whiskerRight_snd_assoc, leftUnitor_hom, h, one_mul])
  mul_smul := hom_ext (by
    have h : fst (R ⊗ R) (firstOrderInfinitesimals R) ≫ MonObj.mul =
        (fst _ _ ≫ fst R R) * (fst _ _ ≫ snd R R) := by
      rw [Hom.mul_def, ← CartesianMonoidalCategory.comp_lift,
        CartesianMonoidalCategory.lift_fst_snd, Category.comp_id]
    simp only [selfLeftAction_actionHomLeft, selfLeftAction_actionHomRight,
      selfLeftAction_actionAssocIso, selfLeftAction_actionObj, Category.assoc, lift_ι,
      MonObj.comp_mul, whiskerRight_fst,
      whiskerRight_snd_assoc, whiskerLeft_fst, whiskerLeft_snd_assoc, associator_hom_fst,
      associator_hom_snd_fst, associator_hom_snd_snd_assoc, h, mul_assoc])

/-- The action of `R` on the object of first-order infinitesimals has coordinate
`fst * (snd ≫ ι)`: `(r, d) ↦ r * d`. -/
@[reassoc (attr := simp)]
theorem smul_ι :
    ModObj.smul (M := R) (X := firstOrderInfinitesimals R) ≫ ι R = fst R _ * (snd R _ ≫ ι R) :=
  lift_ι _ _

variable {R} in
/-- For generalized elements `r : T ⟶ R` and `x : T ⟶ D`, the coordinate of `r • x` is
`r * (x ≫ ι)`. -/
theorem smul_comp_ι {T : C} (r : T ⟶ R) (x : T ⟶ firstOrderInfinitesimals R) :
    (r • x) ≫ ι R = r * (x ≫ ι R) := by
  rw [Hom.smul_def, Category.assoc, smul_ι, MonObj.comp_mul, CartesianMonoidalCategory.lift_fst,
    CartesianMonoidalCategory.lift_snd_assoc]

end firstOrderInfinitesimals

end Comm

end CategoryTheory
