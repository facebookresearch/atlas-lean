/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.CoprimeScalarBiproduct
public import Mathlib.RingTheory.Coprime.Lemmas

/-!
# Primary-power scalar torsion and coinvariant decomposition

Native coprimality of the original integer scalars gives coprimality of every
pair of nonnegative powers. A chosen native Bezout witness for those powers
then instantiates the existing actual scalar-product decomposition. Neither
a decomposition nor any torsion-free or divisibility outcome is supplied.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ShortComplex

universe u v

/-- Integer Bezout data for two original scalar powers. -/
structure ScalarPowerBezout (p q : ℤ) (r s : ℕ) where
  /-- the first coefficient -/
  first : ℤ
  /-- the second coefficient -/
  second : ℤ
  /-- the original power identity -/
  identity : first * p ^ r + second * q ^ s = 1

/-- Native coprimality constructs actual integer Bezout coefficients for both powers. -/
def scalarPowerBezout (p q : ℤ) (r s : ℕ) (h : IsCoprime p q) :
    ScalarPowerBezout p q r s := by
  classical
  have H : ∃ a b : ℤ, a * p ^ r + b * q ^ s = 1 := h.pow (m := r) (n := s)
  exact ⟨H.choose, H.choose_spec.choose, H.choose_spec.choose_spec⟩

/-- The selected coefficients retain their original native power identity. -/
theorem scalarPowerBezout_identity (p q : ℤ) (r s : ℕ) (h : IsCoprime p q) :
    (scalarPowerBezout p q r s h).first * p ^ r +
      (scalarPowerBezout p q r s h).second * q ^ s = 1 :=
  (scalarPowerBezout p q r s h).identity

variable {C : Type u} [Category.{v} C] [Abelian C]
variable (M : C) (p q : ℤ) (r s : ℕ)

/-- The actual native product-power connecting morphism vanishes by original coprimality. -/
theorem scalarPrimaryPowerConnecting_zero (h : IsCoprime p q) :
    scalarProductConnecting M (p ^ r) (q ^ s) = 0 :=
  scalarProductConnecting_zero_of_coprime M (p ^ r) (q ^ s)
    (scalarPowerBezout p q r s h).first (scalarPowerBezout p q r s h).second
    (scalarPowerBezout_identity p q r s h)

/-- The actual product-power torsion row is short exact from the original scalar data. -/
theorem scalarPrimaryPowerKernelRow_shortExact (h : IsCoprime p q) :
    (scalarProductKernelRow M (p ^ r) (q ^ s)).ShortExact :=
  scalarProductKernelRow_shortExact_of_coprime M (p ^ r) (q ^ s)
    (scalarPowerBezout p q r s h).first (scalarPowerBezout p q r s h).second
    (scalarPowerBezout_identity p q r s h)

/-- The actual product-power coinvariant row is short exact from the original scalar data. -/
theorem scalarPrimaryPowerCokernelRow_shortExact (h : IsCoprime p q) :
    (scalarProductCokernelRow M (p ^ r) (q ^ s)).ShortExact :=
  scalarProductCokernelRow_shortExact_of_coprime M (p ^ r) (q ^ s)
    (scalarPowerBezout p q r s h).first (scalarPowerBezout p q r s h).second
    (scalarPowerBezout_identity p q r s h)

/-- Original primary-power torsion has the existing native endpoint biproduct chart. -/
def scalarPrimaryPowerKernelIso (h : IsCoprime p q) :
    kernel ((p ^ r * q ^ s) • 𝟙 M) ≅ kernel (p ^ r • 𝟙 M) ⊞ kernel (q ^ s • 𝟙 M) :=
  scalarProductKernelBiproductIso (p ^ r) (q ^ s)
    (scalarPowerBezout p q r s h).first (scalarPowerBezout p q r s h).second M
    (scalarPowerBezout_identity p q r s h)

/-- Original primary-power coinvariants have the existing native endpoint chart. -/
def scalarPrimaryPowerCokernelIso (h : IsCoprime p q) :
    cokernel ((p ^ r * q ^ s) • 𝟙 M) ≅
      cokernel (p ^ r • 𝟙 M) ⊞ cokernel (q ^ s • 𝟙 M) :=
  scalarProductCokernelBiproductIso (p ^ r) (q ^ s)
    (scalarPowerBezout p q r s h).first (scalarPowerBezout p q r s h).second M
    (scalarPowerBezout_identity p q r s h)

end CategoryTheory.ShortComplex
