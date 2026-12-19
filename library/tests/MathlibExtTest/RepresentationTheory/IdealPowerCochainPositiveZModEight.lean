/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RepresentationTheory.IdealPowerCochainNilpotence
public import MathlibExtTest.RepresentationTheory.ZModEightStableIdealPowerProductControls

/-!
# Nonzero filtered and quotient cochain products over ZMod eight

Constant degree-one cochains with ideal-power value two have product value four
in degree two. This value survives in the second ideal-power quotient. Products
in output ideal degree three vanish because the third power of `(2)` is zero.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace IdealPowerCochainPositiveZModEight

open CategoryTheory MonoidalCategory
open Representation.StableIdealPowerProducts
open ZModEightStableIdealPowerProductControls
open groupCohomology.IdealPowerFiltration
open scoped TensorProduct

abbrev G := Multiplicative (ZMod 2)

/-- The trivial action on the algebra ZMod eight. -/
abbrev α : G →* (R ≃ₐ[ℤ] R) := 1

/-- The ideal `(2)` is stable under the trivial algebra action. -/
lemma hI : ∀ g : G, ∀ ⦃x : R⦄, x ∈ I → α g x ∈ I := by
  intro g x hx
  exact hx

/-- The constant degree-one cochain with value two in the first ideal power. -/
def x : (powerCochains ℤ G α I hI 1).X 1 := fun _ => generator 1

/-- The filtered product of the two degree-one cochains. -/
def filteredProduct : (powerCochains ℤ G α I hI 2).X 2 :=
  ((powerPairing ℤ G α I hI 1 1).pair 1 1).hom (x ⊗ₜ[ℤ] x)

/-- The pair of nontrivial group elements used to read the degree-two cochain value. -/
def v : Fin 2 → G := fun _ => Multiplicative.ofAdd (1 : ZMod 2)

/-- The filtered degree-two product has value four at the chosen tuple. -/
theorem filteredProduct_value : (filteredProduct v : R) = 4 := by
  rw [filteredProduct, powerPairing_apply]
  change (2 : R) * 2 = 4
  decide

/-- The filtered product is a nonzero degree-two cochain. -/
theorem filteredProduct_ne_zero : filteredProduct ≠ 0 := by
  intro h
  have hv := congrArg (fun f : (powerCochains ℤ G α I hI 2).X 2 => (f v : R)) h
  rw [filteredProduct_value] at hv
  exact (by decide : (4 : R) ≠ 0) hv

/-- The degree-one input after projection to the first ideal-power quotient. -/
def qx : (gradedCochains ℤ G α I hI 1).X 1 :=
  ((cochainProjection ℤ G α I hI 1).f 1).hom x

/-- The product of the projected degree-one cochains. -/
def quotientProduct : (gradedCochains ℤ G α I hI 2).X 2 :=
  ((gradedPairing ℤ G α I hI 1 1).pair 1 1).hom (qx ⊗ₜ[ℤ] qx)

/-- The cochain quotient projection preserves the filtered product. -/
theorem projected_product :
    ((cochainProjection ℤ G α I hI 2).f 2).hom filteredProduct = quotientProduct := by
  have h := congrArg (fun f => f.hom (x ⊗ₜ[ℤ] x))
    (cochainProjection_pairing ℤ G α I hI 1 1 1 1)
  exact h

/-- The quotient product has the nonzero class of four as its degree-two value. -/
theorem quotientProduct_value : quotientProduct v = fourClass := by
  rw [← projected_product]
  change Submodule.Quotient.mk (filteredProduct v) = Submodule.Quotient.mk (generator 2)
  apply congrArg Submodule.Quotient.mk
  apply Subtype.ext
  rw [filteredProduct_value, generator_two_value]

/-- The quotient product remains a nonzero degree-two cochain. -/
theorem quotientProduct_ne_zero : quotientProduct ≠ 0 := by
  intro h
  have hv := congrArg (fun f : (gradedCochains ℤ G α I hI 2).X 2 => f v) h
  rw [quotientProduct_value] at hv
  exact fourClass_ne_zero hv

/-- Combining ideal degrees two and one gives zero in every cochain-degree component. -/
theorem third_ideal_degree_product_zero (p q : ℕ) :
    (powerPairing ℤ G α I hI 2 1).pair p q = 0 :=
  powerPairing_zero ℤ G α I hI third_power_zero (by decide : 3 ≤ 2 + 1) p q

end IdealPowerCochainPositiveZModEight
