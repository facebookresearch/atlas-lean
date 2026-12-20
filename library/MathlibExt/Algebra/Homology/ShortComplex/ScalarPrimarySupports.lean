/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.ScalarPrimaryPowerRefinement
public import MathlibExt.Algebra.Homology.ShortComplex.CoprimeScalarSupports

/-!
# Original primary supports and invertible complementary powers

Coprimality of the original integers separates every pair of their nonnegative
power supports. Native scalar-annihilator isomorphisms make the complementary
power invertible on either support. Exponent zero is included explicitly: its
torsion and coinvariants are actual zero objects, with no positivity assumption.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ShortComplex

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- The actual torsion of the unit integer scalar is zero. -/
theorem scalarTorsion_one_isZero (M : C) : IsZero (kernel ((1 : ℤ) • 𝟙 M)) := by
  apply (IsZero.iff_id_eq_zero _).2
  simpa only [one_zsmul] using scalarKernel_annihilator M 1

/-- The actual coinvariants of the unit integer scalar are zero. -/
theorem scalarCoinvariant_one_isZero (M : C) : IsZero (cokernel ((1 : ℤ) • 𝟙 M)) := by
  apply (IsZero.iff_id_eq_zero _).2
  simpa only [one_zsmul] using scalarCokernel_annihilator M 1

/-- The zero-th original scalar power has no torsion. -/
theorem scalarTorsion_pow_zero_isZero (M : C) (p : ℤ) :
    IsZero (kernel (p ^ (0 : ℕ) • 𝟙 M)) := by
  simpa only [pow_zero] using scalarTorsion_one_isZero M

/-- The zero-th original scalar power has no coinvariants. -/
theorem scalarCoinvariant_pow_zero_isZero (M : C) (p : ℤ) :
    IsZero (cokernel (p ^ (0 : ℕ) • 𝟙 M)) := by
  simpa only [pow_zero] using scalarCoinvariant_one_isZero M

/-- Original coprime power supports force any intervening coefficient map to vanish. -/
theorem hom_eq_zero_of_primary_power_supports {X Y : C} (p q : ℤ) (r s : ℕ)
    (h : IsCoprime p q) (hX : p ^ r • 𝟙 X = 0) (hY : q ^ s • 𝟙 Y = 0)
    (u : X ⟶ Y) : u = 0 :=
  hom_eq_zero_of_coprime_scalar_supports (p ^ r) (q ^ s)
    (scalarPowerBezout p q r s h).first (scalarPowerBezout p q r s h).second u hX hY
    (scalarPowerBezout_identity p q r s h)

/-- Torsion for two original coprime primary powers has no cross coefficient map. -/
theorem scalarPrimaryTorsion_cross_zero (M N : C) (p q : ℤ) (r s : ℕ)
    (h : IsCoprime p q) (u : kernel (p ^ r • 𝟙 M) ⟶ kernel (q ^ s • 𝟙 N)) : u = 0 :=
  hom_eq_zero_of_primary_power_supports p q r s h
    (scalarKernel_annihilator M (p ^ r)) (scalarKernel_annihilator N (q ^ s)) u

/-- Coinvariants for two original coprime primary powers have no cross coefficient map. -/
theorem scalarPrimaryCoinvariant_cross_zero (M N : C) (p q : ℤ) (r s : ℕ)
    (h : IsCoprime p q) (u : cokernel (p ^ r • 𝟙 M) ⟶ cokernel (q ^ s • 𝟙 N)) : u = 0 :=
  hom_eq_zero_of_primary_power_supports p q r s h
    (scalarCokernel_annihilator M (p ^ r)) (scalarCokernel_annihilator N (q ^ s)) u

/-- A torsion support has no coefficient map to the other primary coinvariant support. -/
theorem scalarPrimaryTorsion_coinvariant_zero (M N : C) (p q : ℤ) (r s : ℕ)
    (h : IsCoprime p q) (u : kernel (p ^ r • 𝟙 M) ⟶ cokernel (q ^ s • 𝟙 N)) : u = 0 :=
  hom_eq_zero_of_primary_power_supports p q r s h
    (scalarKernel_annihilator M (p ^ r)) (scalarCokernel_annihilator N (q ^ s)) u

/-- A coinvariant support has no coefficient map to the other primary torsion support. -/
theorem scalarPrimaryCoinvariant_torsion_zero (M N : C) (p q : ℤ) (r s : ℕ)
    (h : IsCoprime p q) (u : cokernel (p ^ r • 𝟙 M) ⟶ kernel (q ^ s • 𝟙 N)) : u = 0 :=
  hom_eq_zero_of_primary_power_supports p q r s h
    (scalarCokernel_annihilator M (p ^ r)) (scalarKernel_annihilator N (q ^ s)) u

/-- The complementary original power is a native scalar automorphism on a primary support. -/
def scalarPrimaryComplementIso (X : C) (p q : ℤ) (r s : ℕ) (h : IsCoprime p q)
    (hX : p ^ r • 𝟙 X = 0) : X ≅ X :=
  scalarAnnihilatorBezoutIso X (p ^ r) (q ^ s)
    (scalarPowerBezout p q r s h).second (scalarPowerBezout p q r s h).first hX
    ((add_comm _ _).trans (scalarPowerBezout_identity p q r s h))

/-- The complementary automorphism acts by the original complementary scalar power. -/
@[simp] theorem scalarPrimaryComplementIso_hom (X : C) (p q : ℤ) (r s : ℕ)
    (h : IsCoprime p q) (hX : p ^ r • 𝟙 X = 0) :
    (scalarPrimaryComplementIso X p q r s h hX).hom = q ^ s • 𝟙 X := rfl

/-- The complementary automorphism has the selected original Bezout scalar inverse. -/
@[simp] theorem scalarPrimaryComplementIso_inv (X : C) (p q : ℤ) (r s : ℕ)
    (h : IsCoprime p q) (hX : p ^ r • 𝟙 X = 0) :
    (scalarPrimaryComplementIso X p q r s h hX).inv =
      (scalarPowerBezout p q r s h).second • 𝟙 X := rfl

end CategoryTheory.ShortComplex
