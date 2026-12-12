/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.Derivative
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.CategoryTheory.Limits.Shapes.Products

/-!
# Derivatives along infinitesimal paths, the internal derivative and partial derivatives

Let `R` be a commutative ring object satisfying the Kock–Lawvere axiom, for its object of
first-order infinitesimals `D` with a closed structure.

* The derivative of `f : U ⟶ R` along infinitesimal paths is
  `KockLawvere.pathDerivative f = (ihom D).map f ≫ slope R : U^D ⟶ R`: for every family of paths
  `p : T ⟶ U^D`, `f (p t d) = f (p t 0_D) + d * pathDerivative f (p t)`. For a morphism `u`
  invariant under addition of `D`, the derivative along its chosen translation is
  `τ_U ≫ pathDerivative f`.
* For a morphism `u : U ⟶ R` invariant under addition of `D`, with a closed structure on `U`, the
  internal derivative `KockLawvere.internalDerivative u : R^U ⊗ U ⟶ R`, `(f, x) ↦ f' x`, is uniform
  in the function and its parameters: `f (x + d) = f x + d * internalDerivative u (f, x)` for all
  generalized elements, and it computes `derivative u f` and every `familyDerivative u F`.
* For an object `E` with infinitesimal paths `τ : E ⟶ E^D` and a morphism `u : U ⟶ E`, the
  derivative `KockLawvere.derivativeAlong τ u f` of `f : U ⟶ R` lives on the pullback `U_τ` of
  `u^D : U^D ⟶ E^D` along `τ`, the points `x` of `E` whose path `τ x` lies in `U`.
  For `E = R` and `τ x = (d ↦ x + d)`, `U_τ = U_D` is the subobject of points `x` with `x + D ⊆ U`
  for an arbitrary subobject `U` of `R`, which maps to `U` by evaluation at `0_D`; for an invariant
  subobject the derivative on `U_D` restricts to the derivative on `U`.
  For `E = R^J`, the product of copies of `R` indexed by `J`, and `τ x = (d ↦ x + d e_i)`, it is the
  `i`th partial derivative `KockLawvere.partialDerivative i u f`, with
  `f (x + d e_i) = f x + d * ∂_i f x`.

No invertibility of `2` is used.

## References

* A. Kock, *Synthetic Differential Geometry*, 2nd ed., London Math. Soc. Lecture Note Ser. 333,
  Cambridge University Press, 2006, §I.2 after Theorem 2.1; §I.4, (4.4) and the definition of
  partial derivatives; §II.5, (5.5)–(5.7).
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits MonoidalClosed
open scoped AddMonObj RingObj CommRingObj

namespace CategoryTheory

universe w v u

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]

variable [BraidedCategory C]

namespace KockLawvere

variable {R : C} [CommRingObj R] [HasEqualizer (𝟙 R * 𝟙 R) (0 : R ⟶ R)]
  [Closed (firstOrderInfinitesimals R)] [KockLawvere R]

section Paths

variable {U : C}

/-- Under the Kock–Lawvere axiom, the derivative of `f : U ⟶ R` along infinitesimal paths: the
slope `(ihom D).map f ≫ slope R : (ihom D).obj U ⟶ R` of `d ↦ f (p d)` at a path `p : D ⟶ U`. -/
def pathDerivative (f : U ⟶ R) : (ihom (firstOrderInfinitesimals R)).obj U ⟶ R :=
  (ihom _).map f ≫ slope R

/-- Under the Kock–Lawvere axiom, along a family of infinitesimal paths `p : T ⟶ (ihom D).obj U`,
`f (p t d) = f (p t 0_D) + d * pathDerivative f (p t)`, as an equality of morphisms `D ⊗ T ⟶ R`. -/
theorem uncurry_comp_map_eq {T : C} (f : U ⟶ R)
    (p : T ⟶ (ihom (firstOrderInfinitesimals R)).obj U) :
    uncurry (p ≫ (ihom _).map f) =
      snd _ T ≫ (p ≫ evalAt (firstOrderInfinitesimals.zero R) U ≫ f) +
        (fst _ T ≫ firstOrderInfinitesimals.ι R) * (snd _ T ≫ p ≫ pathDerivative f) := by
  rw [uncurry_eq_constantPart_add_slope, Category.assoc, constantPart_eq_evalAt, map_comp_evalAt,
    pathDerivative, Category.assoc]

/-- Under the Kock–Lawvere axiom, the slope of a family `X : T ⟶ (ihom D).obj R` is determined by
its uncurried expansion: if `uncurry X = (d, t) ↦ a t + d * g t`, then `X ≫ slope R = g`. -/
theorem comp_slope_eq {T : C} {X : T ⟶ (ihom (firstOrderInfinitesimals R)).obj R} {a g : T ⟶ R}
    (h : uncurry X = snd _ T ≫ a + (fst _ T ≫ firstOrderInfinitesimals.ι R) * (snd _ T ≫ g)) :
    X ≫ slope R = g := by
  have hX : X = lift a g ≫ affineMap (firstOrderInfinitesimals.ι R) :=
    uncurry_injective (h.trans (uncurry_lift_comp_affineMap a g).symm)
  rw [hX, Category.assoc, affineMap_comp_slope, lift_snd]

/-- Under the Kock–Lawvere axiom, for a morphism `u` invariant under addition of `D`, the derivative
along its chosen translation is the derivative along the paths `d ↦ x + d`:
`f' = τ_U ≫ pathDerivative f`. -/
theorem derivative_eq_transposeTranslate_comp_pathDerivative (u : U ⟶ R)
    [IsInvariantUnderInfinitesimals u] (f : U ⟶ R) :
    derivative u f = transposeTranslate u ≫ pathDerivative f :=
  derivative_eq_transposeTranslate f

end Paths

section Internal

variable {U : C} (u : U ⟶ R) [IsInvariantUnderInfinitesimals u] [Closed U]

omit [BraidedCategory C] [CommRingObj R] [HasEqualizer (𝟙 R * 𝟙 R) (0 : R ⟶ R)]
  [Closed (firstOrderInfinitesimals R)] [KockLawvere R] [IsInvariantUnderInfinitesimals u] in
/-- The value `f y` of a family of functions `f : T ⟶ (ihom U).obj R` at a generalized element
`y : T ⟶ U` is the evaluation `(f, x) ↦ f x`, `lift (snd _ _) (fst _ _) ≫ uncurry (𝟙 _)`, at
`(f, y)`. -/
theorem lift_comp_uncurry {T : C} (y : T ⟶ U) (f : T ⟶ (ihom U).obj R) :
    lift y (𝟙 T) ≫ uncurry f = lift f y ≫ lift (snd ((ihom U).obj R) U) (fst ((ihom U).obj R) U) ≫
      uncurry (𝟙 ((ihom U).obj R)) := by
  rw [← Category.comp_id f, uncurry_natural_left, ← Category.assoc, ← Category.assoc]
  congr 1
  ext <;> simp

/-- Under the Kock–Lawvere axiom, the internal derivative `(ihom U).obj R ⊗ U ⟶ R`,
`(f, x) ↦ f' x`, of a morphism `u : U ⟶ R` invariant under addition of `D` (a subobject when `u`
is a monomorphism), along its chosen translation, with a closed structure on `U`: the derivative
`familyDerivative u` of the evaluation
`lift (snd _ _) (fst _ _) ≫ uncurry (𝟙 _)`, `(f, x) ↦ f x`. -/
def internalDerivative : (ihom U).obj R ⊗ U ⟶ R :=
  familyDerivative u
    (lift (snd ((ihom U).obj R) U) (fst ((ihom U).obj R) U) ≫ uncurry (𝟙 ((ihom U).obj R)))

variable {u}

/-- Under the Kock–Lawvere axiom, for a monomorphism `u`, the internal derivative satisfies the
defining identity uniformly in the function and its parameters: for generalized elements
`f : T ⟶ (ihom U).obj R`, `x : T ⟶ U` and `d : T ⟶ D`,
`f (x + d) = f x + d * internalDerivative u (f, x)`, where `f y = lift y (𝟙 T) ≫ uncurry f`. -/
theorem lift_translate_comp_uncurry_eq [Mono u] {T : C} (f : T ⟶ (ihom U).obj R) (x : T ⟶ U)
    (d : T ⟶ firstOrderInfinitesimals R) :
    lift (lift x d ≫ translate u) (𝟙 T) ≫ uncurry f =
      lift x (𝟙 T) ≫ uncurry f +
        (d ≫ firstOrderInfinitesimals.ι R) * (lift f x ≫ internalDerivative u) := by
  have h := lift (lift f x) d ≫= associator_comp_translate_comp_eq (u := u)
    (lift (snd ((ihom U).obj R) U) (fst ((ihom U).obj R) U) ≫ uncurry (𝟙 ((ihom U).obj R)))
  rw [AddMonObj.comp_add, MonObj.comp_mul, lift_fst_assoc, lift_snd_assoc, lift_fst_assoc] at h
  rw [lift_comp_uncurry, lift_comp_uncurry, internalDerivative, ← h]
  simp only [← Category.assoc]
  congr 1
  ext <;> simp

/-- Under the Kock–Lawvere axiom, any `Φ : (ihom U).obj R ⊗ U ⟶ R` satisfying the uniform identity
`f (x + d) = f x + d * Φ (f, x)`, along the chosen translation, for all generalized elements
`f : T ⟶ (ihom U).obj R`, `x : T ⟶ U` and `d : T ⟶ D`, is the internal derivative
`internalDerivative u`. -/
theorem internalDerivative_eq {Φ : (ihom U).obj R ⊗ U ⟶ R}
    (h : ∀ {T : C} (f : T ⟶ (ihom U).obj R) (x : T ⟶ U) (d : T ⟶ firstOrderInfinitesimals R),
      lift (lift x d ≫ translate u) (𝟙 T) ≫ uncurry f =
        lift x (𝟙 T) ≫ uncurry f + (d ≫ firstOrderInfinitesimals.ι R) * (lift f x ≫ Φ)) :
    internalDerivative u = Φ := by
  apply familyDerivative_eq
  have h' := h (fst _ _ ≫ fst _ _) (fst _ _ ≫ snd _ _) (snd ((ihom U).obj R ⊗ U) _)
  rw [lift_comp_uncurry, lift_comp_uncurry, lift_comp_fst_snd] at h'
  have hα : (α_ ((ihom U).obj R) U (firstOrderInfinitesimals R)).hom ≫ snd _ _ =
      lift (fst _ _ ≫ snd _ _) (snd _ _) := by
    ext <;> simp
  rw [← h']
  simp only [← Category.assoc]
  congr 1
  ext <;> simp [reassoc_of% hα]

/-- Under the Kock–Lawvere axiom, the internal derivative computes the derivative of every family
`F : T ⊗ U ⟶ R`, through its transpose `curry ((β_ U T).hom ≫ F) : T ⟶ (ihom U).obj R`. -/
theorem whiskerRight_comp_internalDerivative {T : C} (F : T ⊗ U ⟶ R) :
    (curry ((β_ U T).hom ≫ F) ▷ U) ≫ internalDerivative u = familyDerivative u F := by
  rw [internalDerivative, ← familyDerivative_whiskerRight_comp]
  congr 1
  have h : (curry ((β_ U T).hom ≫ F) ▷ U) ≫ lift (snd ((ihom U).obj R) U)
      (fst ((ihom U).obj R) U) = lift (snd T U) (fst T U) ≫ (U ◁ curry ((β_ U T).hom ≫ F)) := by
    ext <;> simp
  rw [reassoc_of% h, ← uncurry_natural_left, Category.comp_id, uncurry_curry, ← Category.assoc,
    show lift (snd T U) (fst T U) ≫ (β_ U T).hom = 𝟙 _ by ext <;> simp, Category.id_comp]

/-- Under the Kock–Lawvere axiom, the internal derivative at a global function `curry' f`, for
`f : U ⟶ R`, is the derivative of `f`. -/
theorem lift_curry'_comp_internalDerivative (f : U ⟶ R) :
    lift (toUnit U ≫ curry' f) (𝟙 U) ≫ internalDerivative u = derivative u f := by
  have hq : curry ((β_ U (𝟙_ C)).hom ≫ snd (𝟙_ C) U ≫ f) = curry' f := by
    rw [curry', braiding_hom_snd_assoc, rightUnitor_hom]
  have h := whiskerRight_comp_internalDerivative (u := u) (snd (𝟙_ C) U ≫ f)
  rw [familyDerivative_snd_comp, hq] at h
  have h' := lift (toUnit U) (𝟙 U) ≫= h
  rwa [lift_snd_assoc, Category.id_comp, lift_whiskerRight_assoc] at h'

end Internal

section Along

variable {E U : C} (τ : E ⟶ (ihom (firstOrderInfinitesimals R)).obj E) (u : U ⟶ E)
  [HasPullback ((ihom (firstOrderInfinitesimals R)).map u) τ]

/-- For infinitesimal paths `τ : E ⟶ (ihom D).obj E` on an object `E` and a morphism `u : U ⟶ E`,
the base point `U_τ ⟶ U`, `(y, x) ↦ y 0_D`, of the pullback `U_τ` of `(ihom D).map u` along `τ`,
whose generalized elements are the points `x` of `E` with a path `y : D ⟶ U` over `τ x`. -/
def basePoint : pullback ((ihom (firstOrderInfinitesimals R)).map u) τ ⟶ U :=
  pullback.fst _ _ ≫ evalAt (firstOrderInfinitesimals.zero R) U

/-- Under the Kock–Lawvere axiom, the derivative of `f : U ⟶ R` along the infinitesimal paths
`τ : E ⟶ (ihom D).obj E`, on the pullback `U_τ` of `(ihom D).map u` along `τ`: the derivative
`pullback.fst _ _ ≫ pathDerivative f` along the path `y : D ⟶ U` of each point. -/
def derivativeAlong (f : U ⟶ R) : pullback ((ihom (firstOrderInfinitesimals R)).map u) τ ⟶ R :=
  pullback.fst _ _ ≫ pathDerivative f

variable {τ u}

omit [KockLawvere R] in
/-- If `τ x` passes through `x` at `0_D`, the base point of a point `x` of `U_τ` lies over `x`. -/
theorem basePoint_comp (hτ : τ ≫ evalAt (firstOrderInfinitesimals.zero R) E = 𝟙 E) :
    basePoint τ u ≫ u = pullback.snd _ _ := by
  rw [basePoint, Category.assoc, ← map_comp_evalAt, pullback.condition_assoc, hτ,
    Category.comp_id]

/-- Under the Kock–Lawvere axiom, the derivative along `τ` is characterized by
`f (y d) = f (y 0_D) + d * derivativeAlong τ u f`, an equality of morphisms `D ⊗ U_τ ⟶ R`, where
`y = pullback.fst _ _` is the path of a point. -/
theorem uncurry_fst_comp_map_eq (f : U ⟶ R) :
    uncurry (pullback.fst ((ihom (firstOrderInfinitesimals R)).map u) τ ≫ (ihom _).map f) =
      snd _ _ ≫ (basePoint τ u ≫ f) +
        (fst _ _ ≫ firstOrderInfinitesimals.ι R) * (snd _ _ ≫ derivativeAlong τ u f) := by
  rw [uncurry_comp_map_eq, basePoint, derivativeAlong, Category.assoc]

/-- Under the Kock–Lawvere axiom, any `g` with `f (y d) = f (y 0_D) + d * g` along the path `y` of
each point, as an equality of morphisms `D ⊗ U_τ ⟶ R`, is the derivative `derivativeAlong τ u f`. -/
theorem derivativeAlong_eq {f : U ⟶ R}
    {g : pullback ((ihom (firstOrderInfinitesimals R)).map u) τ ⟶ R}
    (h : uncurry (pullback.fst ((ihom (firstOrderInfinitesimals R)).map u) τ ≫ (ihom _).map f) =
      snd _ _ ≫ (basePoint τ u ≫ f) + (fst _ _ ≫ firstOrderInfinitesimals.ι R) * (snd _ _ ≫ g)) :
    derivativeAlong τ u f = g := by
  rw [derivativeAlong, pathDerivative, ← Category.assoc]
  exact comp_slope_eq h

/-- Under the Kock–Lawvere axiom, the sum rule along `τ`. -/
theorem derivativeAlong_add (f g : U ⟶ R) :
    derivativeAlong τ u (f + g) = derivativeAlong τ u f + derivativeAlong τ u g := by
  apply derivativeAlong_eq
  rw [uncurry_natural_right, AddMonObj.comp_add, ← uncurry_natural_right,
    ← uncurry_natural_right, uncurry_fst_comp_map_eq, uncurry_fst_comp_map_eq]
  simp only [AddMonObj.comp_add]
  ring

/-- Under the Kock–Lawvere axiom, the product rule along `τ`:
`∂(f g) = ∂f * g (y 0_D) + f (y 0_D) * ∂g`. -/
theorem derivativeAlong_mul (f g : U ⟶ R) :
    derivativeAlong τ u (f * g) = derivativeAlong τ u f * (basePoint τ u ≫ g) +
      (basePoint τ u ≫ f) * derivativeAlong τ u g := by
  apply derivativeAlong_eq
  rw [uncurry_natural_right, MonObj.comp_mul, ← uncurry_natural_right,
    ← uncurry_natural_right, uncurry_fst_comp_map_eq, uncurry_fst_comp_map_eq]
  have hd := firstOrderInfinitesimals.comp_ι_mul_comp_ι R
    (fst (firstOrderInfinitesimals R) (pullback ((ihom (firstOrderInfinitesimals R)).map u) τ))
  simp only [AddMonObj.comp_add, MonObj.comp_mul]
  linear_combination ((snd _ _ ≫ derivativeAlong τ u f) * (snd _ _ ≫ derivativeAlong τ u g)) * hd

/-- Under the Kock–Lawvere axiom, a constant function `toUnit U ≫ r` has derivative zero along `τ`.
-/
theorem derivativeAlong_toUnit_comp (r : 𝟙_ C ⟶ R) : derivativeAlong τ u (toUnit U ≫ r) = 0 := by
  apply derivativeAlong_eq
  rw [uncurry_natural_right, ← Category.assoc, toUnit_unique (uncurry _ ≫ toUnit U)
    (snd _ _ ≫ basePoint τ u ≫ toUnit U), AddMonObj.comp_zero, mul_zero, add_zero]
  simp only [Category.assoc]

end Along

section Subobject

variable {U : C} (u : U ⟶ R)
  [HasPullback ((ihom (firstOrderInfinitesimals R)).map u) (transposeTranslate (𝟙 R))]

/-- Under the Kock–Lawvere axiom, the derivative of `f : U ⟶ R` for an arbitrary morphism
`u : U ⟶ R`, defined on the pullback `U_D` of `(ihom D).map u` along `τ_R : R ⟶ (ihom D).obj R`,
`x ↦ (d ↦ x + d)`: the points `x` of `R` with `x + D` in `U`. It is
`derivativeAlong (transposeTranslate (𝟙 R)) u f`. -/
def derivativeOn (f : U ⟶ R) :
    pullback ((ihom (firstOrderInfinitesimals R)).map u) (transposeTranslate (𝟙 R)) ⟶ R :=
  derivativeAlong (transposeTranslate (𝟙 R)) u f

variable {u}

omit [KockLawvere R] in
/-- A point `x` of `U_D` maps to `U` by evaluation at `0_D`, over `x`. -/
@[reassoc (attr := simp)]
theorem basePoint_transposeTranslate_comp :
    basePoint (transposeTranslate (𝟙 R)) u ≫ u = pullback.snd _ _ :=
  basePoint_comp (transposeTranslate_comp_evalAt (u := 𝟙 R))

/-- Under the Kock–Lawvere axiom, on `U_D`, `f (y d) = f (y 0_D) + d * derivativeOn u f`, where the
path `y` of a point `x` lies over `d ↦ x + d`. -/
theorem uncurry_fst_comp_map_eq_derivativeOn (f : U ⟶ R) :
    uncurry (pullback.fst ((ihom (firstOrderInfinitesimals R)).map u)
      (transposeTranslate (𝟙 R)) ≫ (ihom _).map f) =
      snd _ _ ≫ (basePoint (transposeTranslate (𝟙 R)) u ≫ f) +
        (fst _ _ ≫ firstOrderInfinitesimals.ι R) * (snd _ _ ≫ derivativeOn u f) :=
  uncurry_fst_comp_map_eq f

omit [KockLawvere R] in
/-- The path of a point `x` of `U_D` lies over `d ↦ x + d`. -/
theorem uncurry_fst_comp_map_self :
    uncurry (pullback.fst ((ihom (firstOrderInfinitesimals R)).map u)
      (transposeTranslate (𝟙 R)) ≫ (ihom _).map u) =
      snd _ _ ≫ pullback.snd _ _ + fst _ _ ≫ firstOrderInfinitesimals.ι R := by
  rw [pullback.condition, uncurry_natural_left]
  simp only [transposeTranslate, uncurry_curry, translate_id]
  simp [AddMonObj.comp_add]
  rfl

variable (u) [IsInvariantUnderInfinitesimals u]

omit [KockLawvere R] [HasPullback ((ihom (firstOrderInfinitesimals R)).map u)
  (transposeTranslate (𝟙 R))] in
/-- For a morphism `u` invariant under addition of `D`, the paths `d ↦ x + d` in `U`, along the
chosen translation, and in `R` agree: `τ_U ≫ (ihom D).map u = u ≫ τ_R`. -/
theorem transposeTranslate_comp_map :
    transposeTranslate u ≫ (ihom (firstOrderInfinitesimals R)).map u =
      u ≫ transposeTranslate (𝟙 R) := by
  rw [transposeTranslate, transposeTranslate, ← curry_natural_right, ← curry_natural_left]
  congr 1
  rw [Category.assoc, translate_comp, translate_id]
  simp [AddMonObj.comp_add]

/-- For a morphism `u` invariant under addition of `D`, the comparison `U ⟶ U_D`,
`x ↦ (τ_U x, u x)`; for a monomorphism it is the inclusion of `U` in `U_D`. -/
def toPullbackTransposeTranslate :
    U ⟶ pullback ((ihom (firstOrderInfinitesimals R)).map u) (transposeTranslate (𝟙 R)) :=
  pullback.lift (transposeTranslate u) u (transposeTranslate_comp_map u)

omit [KockLawvere R] in
/-- For a monomorphism `u`, the inclusion `U ⟶ U_D` is a section of the base point. -/
@[reassoc (attr := simp)]
theorem toPullbackTransposeTranslate_comp_basePoint [Mono u] :
    toPullbackTransposeTranslate u ≫ basePoint (transposeTranslate (𝟙 R)) u = 𝟙 U := by
  rw [toPullbackTransposeTranslate, basePoint, pullback.lift_fst_assoc,
    transposeTranslate_comp_evalAt]

/-- Under the Kock–Lawvere axiom, for a morphism `u` invariant under addition of `D`, the derivative
on `U_D` restricts along `U ⟶ U_D` to the derivative along the chosen translation of `u`. -/
@[reassoc (attr := simp)]
theorem toPullbackTransposeTranslate_comp_derivativeOn (f : U ⟶ R) :
    toPullbackTransposeTranslate u ≫ derivativeOn u f = derivative u f := by
  rw [derivativeOn, derivativeAlong, toPullbackTransposeTranslate, pullback.lift_fst_assoc,
    derivative_eq_transposeTranslate_comp_pathDerivative]

omit [KockLawvere R] in
/-- For a monomorphism `u` invariant under addition of `D`, the isomorphism `U_D ≅ U` whose forward
map is the base point `basePoint (transposeTranslate (𝟙 R)) u` and whose inverse is the inclusion
`toPullbackTransposeTranslate u`, `x ↦ (τ_U x, u x)`. -/
@[simps]
def pullbackTransposeTranslateIso [Mono u] :
    pullback ((ihom (firstOrderInfinitesimals R)).map u) (transposeTranslate (𝟙 R)) ≅ U where
  hom := basePoint (transposeTranslate (𝟙 R)) u
  inv := toPullbackTransposeTranslate u
  hom_inv_id := by
    apply pullback.hom_ext
    · apply (cancel_mono ((ihom (firstOrderInfinitesimals R)).map u)).1
      simp only [Category.assoc, toPullbackTransposeTranslate, pullback.lift_fst_assoc,
        Category.id_comp]
      rw [transposeTranslate_comp_map, basePoint_transposeTranslate_comp_assoc, pullback.condition]
    · rw [Category.assoc, toPullbackTransposeTranslate, pullback.lift_snd,
        basePoint_transposeTranslate_comp, Category.id_comp]
  inv_hom_id := toPullbackTransposeTranslate_comp_basePoint u

end Subobject

section Partial

variable {J : Type w} [DecidableEq J] [HasProduct fun _ : J => R] (i : J)

/-- The translation `R^J ⊗ D ⟶ R^J`, `(x, d) ↦ x + d e_i`, of the product `R^J` of copies of `R`
in the direction `i`: its `j`th coordinate is `x_j + d` for `j = i` and `x_j` otherwise. -/
def coordinateTranslate : (∏ᶜ fun _ : J => R) ⊗ firstOrderInfinitesimals R ⟶ ∏ᶜ fun _ : J => R :=
  Pi.lift fun j => fst (∏ᶜ fun _ : J => R) (firstOrderInfinitesimals R) ≫ Pi.π (fun _ : J => R) j +
    if j = i then snd (∏ᶜ fun _ : J => R) (firstOrderInfinitesimals R) ≫
      firstOrderInfinitesimals.ι R else 0

/-- The infinitesimal paths `x ↦ (d ↦ x + d e_i)` of `R^J` in the direction `i`: the transpose
`curry ((β_ D _).hom ≫ coordinateTranslate i)`. -/
def coordinatePath : (∏ᶜ fun _ : J => R) ⟶
    (ihom (firstOrderInfinitesimals R)).obj (∏ᶜ fun _ : J => R) :=
  curry ((β_ (firstOrderInfinitesimals R) _).hom ≫ coordinateTranslate i)

omit [Closed (firstOrderInfinitesimals R)] [KockLawvere R] in
/-- The coordinates of `x + d e_i`. -/
@[reassoc (attr := simp)]
theorem coordinateTranslate_π (j : J) :
    coordinateTranslate i ≫ Pi.π _ j =
      fst (∏ᶜ fun _ : J => R) (firstOrderInfinitesimals R) ≫ Pi.π (fun _ : J => R) j +
        if j = i then snd (∏ᶜ fun _ : J => R) (firstOrderInfinitesimals R) ≫
          firstOrderInfinitesimals.ι R else 0 :=
  Pi.lift_comp_π _ _

omit [KockLawvere R] in
/-- The paths `x ↦ (d ↦ x + d e_i)` uncurry to `(d, x) ↦ x + d e_i`. -/
theorem uncurry_coordinatePath :
    uncurry (coordinatePath (R := R) i) =
      (β_ (firstOrderInfinitesimals R) _).hom ≫ coordinateTranslate i := by
  rw [coordinatePath, uncurry_curry]

omit [KockLawvere R] in
/-- The path `d ↦ x + d e_i` passes through `x` at `0_D`. -/
theorem coordinatePath_comp_evalAt :
    coordinatePath i ≫ evalAt (firstOrderInfinitesimals.zero R) _ = 𝟙 _ := by
  rw [comp_evalAt, coordinatePath, uncurry_curry]
  refine Pi.hom_ext _ _ fun j ↦ ?_
  rw [Category.assoc, Category.assoc, coordinateTranslate_π]
  split_ifs <;> simp [AddMonObj.comp_add]

variable {U : C} (u : U ⟶ ∏ᶜ fun _ : J => R)
  [HasPullback ((ihom (firstOrderInfinitesimals R)).map u) (coordinatePath i)]

/-- Under the Kock–Lawvere axiom, the `i`th partial derivative of `f : U ⟶ R` for `u : U ⟶ R^J`,
on the pullback of `(ihom D).map u` along `x ↦ (d ↦ x + d e_i)`:
`derivativeAlong (coordinatePath i) u f`. -/
def partialDerivative (f : U ⟶ R) :
    pullback ((ihom (firstOrderInfinitesimals R)).map u) (coordinatePath i) ⟶ R :=
  derivativeAlong (coordinatePath i) u f

variable {i u}

omit [KockLawvere R] in
/-- The path of a point `x` of the pullback lies over `d ↦ x + d e_i`: its `j`th coordinate is
`x_j + d` for `j = i` and `x_j` otherwise. -/
theorem uncurry_fst_comp_map_π (j : J) :
    uncurry (pullback.fst ((ihom (firstOrderInfinitesimals R)).map u) (coordinatePath i) ≫
      (ihom _).map u) ≫ Pi.π _ j =
      snd _ _ ≫ pullback.snd _ _ ≫ Pi.π _ j +
        if j = i then fst (firstOrderInfinitesimals R)
          (pullback ((ihom (firstOrderInfinitesimals R)).map u) (coordinatePath i)) ≫
            firstOrderInfinitesimals.ι R
        else 0 := by
  rw [pullback.condition, uncurry_natural_left, uncurry_coordinatePath, Category.assoc,
    Category.assoc, coordinateTranslate_π]
  split_ifs <;> simp [AddMonObj.comp_add]

omit [KockLawvere R] in
/-- A point of the pullback maps to `U` by evaluation at `0_D`, over `x`. -/
@[reassoc (attr := simp)]
theorem basePoint_coordinatePath_comp :
    basePoint (coordinatePath i) u ≫ u = pullback.snd _ _ :=
  basePoint_comp (coordinatePath_comp_evalAt i)

/-- Under the Kock–Lawvere axiom, the `i`th partial derivative is characterized by
`f (x + d e_i) = f x + d * ∂_i f x`: along the path `y` of a point `x`,
`f (y d) = f (y 0_D) + d * partialDerivative i u f`. -/
theorem uncurry_fst_comp_map_eq_partialDerivative (f : U ⟶ R) :
    uncurry (pullback.fst ((ihom (firstOrderInfinitesimals R)).map u) (coordinatePath i) ≫
      (ihom _).map f) =
      snd _ _ ≫ (basePoint (coordinatePath i) u ≫ f) +
        (fst _ _ ≫ firstOrderInfinitesimals.ι R) * (snd _ _ ≫ partialDerivative i u f) :=
  uncurry_fst_comp_map_eq f

/-- Under the Kock–Lawvere axiom, any `g` with `f (y d) = f (y 0_D) + d * g` along the path `y` of
each point, as an equality of morphisms out of `D` times the pullback, is the `i`th partial
derivative `partialDerivative i u f`. -/
theorem partialDerivative_eq {f : U ⟶ R}
    {g : pullback ((ihom (firstOrderInfinitesimals R)).map u) (coordinatePath i) ⟶ R}
    (h : uncurry (pullback.fst ((ihom (firstOrderInfinitesimals R)).map u) (coordinatePath i) ≫
      (ihom _).map f) = snd _ _ ≫ (basePoint (coordinatePath i) u ≫ f) +
        (fst _ _ ≫ firstOrderInfinitesimals.ι R) * (snd _ _ ≫ g)) :
    partialDerivative i u f = g :=
  derivativeAlong_eq h

end Partial

end KockLawvere

end CategoryTheory
