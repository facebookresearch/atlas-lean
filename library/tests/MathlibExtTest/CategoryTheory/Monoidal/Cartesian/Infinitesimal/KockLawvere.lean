/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.KockLawvere
public import MathlibExtTest.CategoryTheory.Monoidal.Cartesian.Infinitesimal.SquareZero
public import Mathlib.CategoryTheory.Monoidal.Closed.Types

/-!
Consumer tests for the Kock–Lawvere axiom. The affine-map section uses an arbitrary coordinate on
an arbitrary ring object, with no axiom. The axiomatic section assumes the named axiom
`KockLawvere R` for an abstract commutative ring object and extracts the affine coefficients of an
arbitrary family `F : T ⊗ D ⟶ R` at an arbitrary parameter object `T`, compares them with the
constant-part and slope morphisms, and checks evaluation at `0_D`, cancellation, rescaling and the
supplied-equalizer bridge. No concrete model of the axiom is asserted. The last section shows that
ordinary sets give no model: `ZMod 4` in `Type` fails the axiom, since its first-order
infinitesimals `0` and `2` both kill `2`, and so does every nontrivial commutative ring without
zero divisors, such as a field or `ℤ`, whose only first-order infinitesimal is `0`.
-/

@[expose] public section

open CategoryTheory MonoidalCategory Limits MonoidalClosed
open CartesianMonoidalCategory (fst snd toUnit lift lift_fst lift_snd)
open scoped AddMonObj RingObj CommRingObj CategoryTheory.MonoidalClosed.Pointwise

universe v u

noncomputable section

namespace KockLawvereTest

section Affine

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  {R : C} [RingObj R] {E : C} (ε : E ⟶ R)

example [Closed E] : IsIso (affineMap ε) ↔ HasUniqueAffineExpansion ε :=
  isIso_affineMap_iff ε

example [Closed E] {T : C} (a b : T ⟶ R) :
    uncurry (lift a b ≫ affineMap ε) = snd E T ≫ a + (fst E T ≫ ε) * (snd E T ≫ b) :=
  uncurry_lift_comp_affineMap a b

/-- An affine expansion restricts along every change of parameters `q : T' ⟶ T`, with the
restricted coefficients; no axiom is needed. -/
example {T T' : C} (q : T' ⟶ T) (a b : T ⟶ R) :
    (q ▷ E) ≫ (fst T E ≫ a + (snd T E ≫ ε) * (fst T E ≫ b)) =
      fst T' E ≫ (q ≫ a) + (snd T' E ≫ ε) * (fst T' E ≫ (q ≫ b)) :=
  whiskerRight_comp_affine q a b

/-- Restricting affine functions along `h : E' ⟶ E` gives the affine functions of `h ≫ ε`. -/
example [Closed E] {E' : C} [Closed E'] (h : E' ⟶ E) :
    affineMap ε ≫ (pre h).app R = affineMap (h ≫ ε) :=
  affineMap_comp_pre h

example {E' : C} (e : E' ≅ E) :
    HasUniqueAffineExpansion (e.hom ≫ ε) ↔ HasUniqueAffineExpansion ε :=
  hasUniqueAffineExpansion_iff_of_iso e

example [Closed E] {E' : C} [Closed E'] (e : E' ≅ E) :
    IsIso (affineMap (e.hom ≫ ε)) ↔ IsIso (affineMap ε) :=
  isIso_affineMap_iff_of_iso e

end Affine

section Axiom

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  (R : C) [CommRingObj R] [HasEqualizer (𝟙 R * 𝟙 R) (0 : R ⟶ R)]
  [Closed (firstOrderInfinitesimals R)]

open firstOrderInfinitesimals

example : KockLawvere R ↔ HasUniqueAffineExpansion (ι R) :=
  kockLawvere_iff R

/-- A supplied equalizer with its own closed structure gives the same axiom. -/
example {c : Fork (𝟙 R * 𝟙 R) (0 : R ⟶ R)} (hc : IsLimit c) [Closed c.pt] :
    KockLawvere R ↔ IsIso (affineMap c.ι) :=
  kockLawvere_iff_isIso_affineMap_of_isLimit R hc

/-- Without the axiom, the constant coefficient of an expansion is the value at `0_D`. -/
example {T : C} (a b : T ⟶ R) :
    a = lift (𝟙 T) (toUnit T ≫ zero R) ≫
      (fst T _ ≫ a + (snd T _ ≫ ι R) * (fst T _ ≫ b)) :=
  eq_lift_zero_comp_of_eq rfl

variable [KockLawvere R]

example : IsIso (affineMap (ι R)) := inferInstance

/-- Every family `F : T ⊗ D ⟶ R`, at an arbitrary parameter object `T`, has affine coefficients
`a` and `b`, and `a t = F (t, 0_D)`. -/
example {T : C} (F : T ⊗ firstOrderInfinitesimals R ⟶ R) :
    ∃ a b : T ⟶ R, fst T _ ≫ a + (snd T _ ≫ ι R) * (fst T _ ≫ b) = F ∧
      a = lift (𝟙 T) (toUnit T ≫ zero R) ≫ F := by
  obtain ⟨⟨a, b⟩, h, -⟩ := (kockLawvere_iff R).1 inferInstance T F
  exact ⟨a, b, h, eq_lift_zero_comp_of_eq h⟩

/-- The coefficients of `F` are the constant part and the slope of its transpose
`curry ((β_ D T).hom ≫ F)`. -/
example {T : C} (F : T ⊗ firstOrderInfinitesimals R ⟶ R) :
    fst T _ ≫ (curry ((β_ _ T).hom ≫ F) ≫ KockLawvere.constantPart R) +
      (snd T _ ≫ ι R) * (fst T _ ≫ (curry ((β_ _ T).hom ≫ F) ≫ KockLawvere.slope R)) = F := by
  have h := KockLawvere.uncurry_eq_constantPart_add_slope
    (curry ((β_ (firstOrderInfinitesimals R) T).hom ≫ F))
  rw [uncurry_curry] at h
  have h' := congrArg ((β_ T _).hom ≫ ·) h
  have hββ : (β_ T (firstOrderInfinitesimals R)).hom ≫ (β_ _ T).hom = 𝟙 _ := by
    ext <;> simp
  rw [← Category.assoc, hββ, Category.id_comp, AddMonObj.comp_add, MonObj.comp_mul,
    CartesianMonoidalCategory.braiding_hom_snd_assoc,
    CartesianMonoidalCategory.braiding_hom_fst_assoc,
    CartesianMonoidalCategory.braiding_hom_snd_assoc] at h'
  exact h'.symm

/-- The affine family of `a` and `b` has constant part `a` and slope `b`, and every family is
the affine family of its constant part and slope. -/
example {T : C} (a b : T ⟶ R) :
    (lift a b ≫ affineMap (ι R)) ≫ KockLawvere.constantPart R = a ∧
      (lift a b ≫ affineMap (ι R)) ≫ KockLawvere.slope R = b := by
  simp

example : affineMap (ι R) ≫ KockLawvere.constantPart R = fst R R ∧
    affineMap (ι R) ≫ KockLawvere.slope R = snd R R :=
  ⟨KockLawvere.affineMap_comp_constantPart R, KockLawvere.affineMap_comp_slope R⟩

example {T : C} (f : T ⟶ (ihom (firstOrderInfinitesimals R)).obj R) :
    lift (f ≫ KockLawvere.constantPart R) (f ≫ KockLawvere.slope R) ≫ affineMap (ι R) = f :=
  KockLawvere.lift_comp_constantPart_slope_comp_affineMap f

example : lift (KockLawvere.constantPart R) (KockLawvere.slope R) = inv (affineMap (ι R)) :=
  CartesianMonoidalCategory.lift_comp_fst_snd _

/-- The constant part is evaluation at `0_D`. -/
example {T : C} (f : T ⟶ (ihom (firstOrderInfinitesimals R)).obj R) :
    f ≫ KockLawvere.constantPart R = lift (toUnit T ≫ zero R) (𝟙 T) ≫ uncurry f := by
  rw [KockLawvere.constantPart_eq_evalAt, comp_evalAt]

/-- Cancellation of a universally quantified infinitesimal. -/
example {T : C} (b₁ b₂ : T ⟶ R)
    (h : (snd T _ ≫ ι R) * (fst T _ ≫ b₁) = (snd T _ ≫ ι R) * (fst T _ ≫ b₂)) : b₁ = b₂ :=
  KockLawvere.eq_of_ι_mul_eq h

/-- Rescaling the infinitesimal by `r` multiplies the second coefficient by `r`: every affine
expansion `p` of `(t, d) ↦ F (t, r t * d)`, where `F (t, d) = a t + d * b t`, is `(a, r * b)`. -/
example {T : C} (a b r : T ⟶ R) (p : (T ⟶ R) × (T ⟶ R))
    (hp : fst T _ ≫ p.1 + (snd T _ ≫ ι R) * (fst T _ ≫ p.2) =
      lift (fst T _) ((fst T (firstOrderInfinitesimals R) ≫ r) • snd T _) ≫
        (fst T _ ≫ a + (snd T _ ≫ ι R) * (fst T _ ≫ b))) :
    p = (a, r * b) := by
  rw [lift_smul_comp_of_eq r rfl] at hp
  obtain ⟨q, -, hu⟩ := (kockLawvere_iff R).1 inferInstance T
    (fst T _ ≫ a + (snd T _ ≫ ι R) * (fst T _ ≫ (r * b)))
  exact (hu p hp).trans (hu (a, r * b) rfl).symm

end Axiom

section Types

attribute [local instance] PointwiseRingTest.typeCommRingObj

open firstOrderInfinitesimals

theorem mul_two_eq_zero_of_mul_self_eq_zero (x : ZMod 4) (hx : x * x = 0) : x * 2 = 0 := by
  revert x
  decide

/-- `ZMod 4` in `Type` does not satisfy the Kock–Lawvere axiom: the zero family on `D` has the two
expansions `0 + d * 0` and `0 + d * 2`, since `d * 2 = 0` for both infinitesimals `0` and `2`. -/
theorem not_kockLawvere_zmod : ¬ KockLawvere (ZMod 4) := by
  rw [kockLawvere_iff]
  intro h
  obtain ⟨p, -, hu⟩ := h (𝟙_ Type) 0
  have h₁ := hu (0, 0) (by simp)
  have h₂ := hu (0, SquareZeroTest.two) (by
    ext q
    have hq := congrArg (fun f : 𝟙_ Type ⊗ firstOrderInfinitesimals (ZMod 4) ⟶ ZMod 4 ↦ f q)
      (comp_ι_mul_comp_ι (ZMod 4) (snd _ _))
    change ((snd _ _ ≫ ι (ZMod 4)) q) * ((snd _ _ ≫ ι (ZMod 4)) q) = 0 at hq
    change 0 + (snd _ _ ≫ ι (ZMod 4)) q * 2 = 0
    rw [zero_add, mul_two_eq_zero_of_mul_self_eq_zero _ hq])
  have h₃ := congrArg (fun f : 𝟙_ Type ⟶ ZMod 4 ↦ f PUnit.unit) (congrArg (·.2) (h₁.trans h₂.symm))
  change (0 : ZMod 4) = 2 at h₃
  exact absurd h₃ (by decide)

/-- No nontrivial commutative ring without zero divisors, such as a field or `ℤ`, satisfies the
axiom in `Type`: its only first-order infinitesimal is `0`, so the zero family is both
`0 + d * 0` and `0 + d * 1`. -/
theorem not_kockLawvere_of_noZeroDivisors (S : Type) [CommRing S] [Nontrivial S]
    [NoZeroDivisors S] : ¬ KockLawvere S := by
  rw [kockLawvere_iff]
  intro h
  obtain ⟨p, -, hu⟩ := h (𝟙_ Type) 0
  have h₁ := hu (0, 0) (by simp)
  have h₂ := hu (0, 1) (by
    ext q
    have hq := congrArg (fun f : 𝟙_ Type ⊗ firstOrderInfinitesimals S ⟶ S ↦ f q)
      (comp_ι_mul_comp_ι S (snd _ _))
    change ((snd _ _ ≫ ι S) q) * ((snd _ _ ≫ ι S) q) = 0 at hq
    change 0 + (snd _ _ ≫ ι S) q * 1 = 0
    rw [zero_add, mul_one, mul_self_eq_zero.1 hq])
  have h₃ := congrArg (fun f : 𝟙_ Type ⟶ S ↦ f PUnit.unit) (congrArg (·.2) (h₁.trans h₂.symm))
  change (0 : S) = 1 at h₃
  exact zero_ne_one h₃

example : ¬ KockLawvere ℤ := not_kockLawvere_of_noZeroDivisors ℤ

end Types

end KockLawvereTest
