/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialLimOne
public import Mathlib.CategoryTheory.EqToHom
meta import Lean.Elab.Tactic.Omega

/-!
# Countable product tails of an arbitrary integer-indexed family

The tail at `p` is the chosen product of `A (p + m)` over natural `m`.
Its coordinate at an arbitrary integer is zero below `p`. The original
coordinates define every zero-prepending map, including the successor
bonding maps. Coefficient maps use arbitrary morphisms of the family.
Only Preadditive structure and countable products are required.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Opposite

universe u v

namespace CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCountableProducts C]
    (A : ℤ → C)

/-- The chosen countable product of the ORIGINAL integer-family factors at and after `p`. -/
abbrev integerProductTail (p : ℤ) : C := ∏ᶜ fun m : ℕ => A (p + (m : ℤ))

/-- A tail coordinate is its ORIGINAL factor projection, or zero below the actual cutoff. -/
def integerProductTailCoordinate (p s : ℤ) : integerProductTail A p ⟶ A s :=
  if hps : p ≤ s then
    Pi.π (fun m : ℕ => A (p + (m : ℤ))) (s - p).toNat ≫
      eqToHom (congrArg A (show p + ((s - p).toNat : ℤ) = s from by omega))
  else 0

/-- Equality of original factor indices transports the SAME coordinate. -/
@[reassoc]
theorem integerProductTailCoordinate_comp_eq (p s t : ℤ) (hst : s = t) :
    integerProductTailCoordinate A p s ≫ eqToHom (congrArg A hst) =
      integerProductTailCoordinate A p t := by
  subst t
  simp only [eqToHom_refl, Category.comp_id]

/-- At an actual tail factor, the coordinate is exactly the chosen product projection. -/
@[reassoc (attr := simp)]
theorem integerProductTailCoordinate_nat (p : ℤ) (m : ℕ) :
    integerProductTailCoordinate A p (p + (m : ℤ)) =
      Pi.π (fun m : ℕ => A (p + (m : ℤ))) m := by
  dsimp only [integerProductTailCoordinate]
  rw [dif_pos (show p ≤ p + (m : ℤ) from by omega)]
  have h (k : ℕ) (hk : p + (k : ℤ) = p + (m : ℤ)) :
      Pi.π (fun j : ℕ => A (p + (j : ℤ))) k ≫ eqToHom (congrArg A hk) =
        Pi.π (fun j : ℕ => A (p + (j : ℤ))) m := by
    have hkm : k = m := by omega
    subst k
    simp only [eqToHom_refl, Category.comp_id]
  exact h (p + (m : ℤ) - p).toNat (by omega)

/-- Coordinates below the ORIGINAL cutoff are zero. -/
@[simp]
theorem integerProductTailCoordinate_below (p s : ℤ) (hsp : s < p) :
    integerProductTailCoordinate A p s = 0 := by
  simp only [integerProductTailCoordinate, dif_neg (show ¬ p ≤ s from by omega)]

/-- The ORIGINAL zero-prepending map is constructed from its actual integer coordinates. -/
def integerProductTailMap (p q : ℤ) (hpq : p ≤ q) :
    integerProductTail A q ⟶ integerProductTail A p :=
  Pi.lift (fun m => integerProductTailCoordinate A q (p + (m : ℤ)))

/-- Every zero-prepending map retains the SAME original coordinate,
including its vanishing cases. -/
@[reassoc (attr := simp)]
theorem integerProductTailMap_coordinate (p q s : ℤ) (hpq : p ≤ q) :
    integerProductTailMap A p q hpq ≫ integerProductTailCoordinate A p s =
      integerProductTailCoordinate A q s := by
  by_cases hps : p ≤ s
  · rw [integerProductTailCoordinate, dif_pos hps, ← Category.assoc,
      integerProductTailMap, Pi.lift_comp_π,
      integerProductTailCoordinate_comp_eq]
    omega
  · have hsp : s < p := by omega
    rw [integerProductTailCoordinate_below A p s hsp,
      integerProductTailCoordinate_below A q s (by omega), comp_zero]

/-- ORIGINAL integer coordinates jointly determine a map into the chosen tail product. -/
theorem integerProductTail_hom_ext (p : ℤ) {W : C}
    {f g : W ⟶ integerProductTail A p}
    (h : ∀ s : ℤ, f ≫ integerProductTailCoordinate A p s =
      g ≫ integerProductTailCoordinate A p s) : f = g := by
  apply Pi.hom_ext
  intro m
  simpa only [integerProductTailCoordinate_nat] using h (p + (m : ℤ))

/-- An unchanged zero-prepending map is the identity of its ORIGINAL product. -/
@[simp]
theorem integerProductTailMap_self (p : ℤ) : integerProductTailMap A p p le_rfl = 𝟙 _ := by
  apply Pi.hom_ext
  intro m
  simp only [integerProductTailMap, Pi.lift_comp_π, integerProductTailCoordinate_nat,
    Category.id_comp]

/-- All ORIGINAL zero-prepending maps compose through the SAME integer coordinates. -/
@[reassoc]
theorem integerProductTailMap_comp (p q s : ℤ) (hpq : p ≤ q) (hqs : q ≤ s) :
    integerProductTailMap A q s hqs ≫ integerProductTailMap A p q hpq =
      integerProductTailMap A p s (le_trans hpq hqs) := by
  apply integerProductTail_hom_ext
  intro t
  simp only [Category.assoc, integerProductTailMap_coordinate]

/-- The ORIGINAL successor bonding map zero-prepends its first actual factor. -/
theorem integerProductTailMap_successor_first (p : ℤ) :
    integerProductTailMap A p (p + 1) (by omega) ≫
      integerProductTailCoordinate A p p = 0 := by
  rw [integerProductTailMap_coordinate, integerProductTailCoordinate_below A (p + 1) p
    (by omega)]

/-- The remaining successor coordinates are the SAME inherited original factors. -/
theorem integerProductTailMap_successor_coordinate (p : ℤ) (m : ℕ) :
    integerProductTailMap A p (p + 1) (by omega) ≫
        integerProductTailCoordinate A p (p + ((m + 1 : ℕ) : ℤ)) =
      Pi.π (fun m : ℕ => A ((p + 1) + (m : ℤ))) m ≫
        eqToHom (congrArg A (show (p + 1) + (m : ℤ) =
          p + ((m + 1 : ℕ) : ℤ) from by omega)) := by
  rw [integerProductTailMap_coordinate]
  simpa only [integerProductTailCoordinate_nat] using
    (integerProductTailCoordinate_comp_eq A (p + 1) ((p + 1) + (m : ℤ))
      (p + ((m + 1 : ℕ) : ℤ)) (by omega)).symm

variable {A} {B D : ℤ → C} (α : ∀ s, A s ⟶ B s)

/-- An arbitrary family of coefficient morphisms gives its ORIGINAL componentwise tail map. -/
def integerProductTailCoefficientMap (p : ℤ) : integerProductTail A p ⟶ integerProductTail B p :=
  Pi.map (fun m => α (p + (m : ℤ)))

/-- The coefficient map retains the SAME original integer factor, including zero coordinates. -/
@[reassoc (attr := simp)]
theorem integerProductTailCoefficientMap_coordinate (p s : ℤ) :
    integerProductTailCoefficientMap α p ≫ integerProductTailCoordinate B p s =
      integerProductTailCoordinate A p s ≫ α s := by
  by_cases hps : p ≤ s
  · have hidx : p + ((s - p).toNat : ℤ) = s := by omega
    rw [integerProductTailCoordinate, integerProductTailCoordinate, dif_pos hps, dif_pos hps,
      ← Category.assoc, integerProductTailCoefficientMap, Pi.map_π, Category.assoc,
      eqToHom_naturality α hidx]
    simp only [Category.assoc]
  · have hsp : s < p := by omega
    rw [integerProductTailCoordinate_below A p s hsp,
      integerProductTailCoordinate_below B p s hsp, comp_zero, zero_comp]

/-- Coefficient maps commute with all ORIGINAL zero-prepending maps. -/
theorem integerProductTailCoefficientMap_naturality (p q : ℤ) (hpq : p ≤ q) :
    integerProductTailCoefficientMap α q ≫ integerProductTailMap B p q hpq =
      integerProductTailMap A p q hpq ≫ integerProductTailCoefficientMap α p := by
  apply integerProductTail_hom_ext
  intro s
  simp only [Category.assoc, integerProductTailMap_coordinate,
    integerProductTailCoefficientMap_coordinate, integerProductTailMap_coordinate_assoc]

/-- The identity family map is the identity of every ORIGINAL chosen tail. -/
@[simp]
theorem integerProductTailCoefficientMap_id (p : ℤ) :
    integerProductTailCoefficientMap (fun s => 𝟙 (A s)) p = 𝟙 (integerProductTail A p) := by
  change Pi.map (fun m : ℕ => 𝟙 (A (p + (m : ℤ)))) = 𝟙 _
  exact Pi.map_id

/-- All original coefficient maps compose factor by factor. -/
theorem integerProductTailCoefficientMap_comp (β : ∀ s, B s ⟶ D s) (p : ℤ) :
    integerProductTailCoefficientMap (fun s => α s ≫ β s) p =
      integerProductTailCoefficientMap α p ≫ integerProductTailCoefficientMap β p := by
  apply Pi.hom_ext
  intro m
  simp only [integerProductTailCoefficientMap, Category.assoc, Pi.map_π, Pi.map_π_assoc]

end CategoryTheory.Limits
