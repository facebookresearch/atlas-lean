/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialPeriodTwoPrimitiveAgreement
public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialPeriodTwoZeroModel
public import Mathlib.Data.ZMod.Basic

/-!
# Native period-two limit models over integers and zero-divisor rings

The actual original polynomial middle limit is the regular module over
\(\mathbb Z[X]\) and over \((\mathbb Z/6)[X]\), with the same signed periodic
forward map and explicit negative first-coordinate inverse. The original
quotient-limit map remains non-epic.

A separate arbitrary-module zero-bond model is instantiated over
\(\mathbb Z/6\) with the two nonzero word maps 2 and 3. Its native inverse-limit
isomorphism retains the actual alternating word components.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.Limits.PeriodTwo
open CategoryTheory.Limits.PeriodTwo.PolynomialModel
open CategoryTheory.Limits.SequentialSplitPolynomial

namespace MathlibExtTest.PeriodTwoLimitModels

/-- **Integral actual inverse laws.** For the original polynomial tower
over \(\mathbb Z\), the published periodic forward map and the explicit
negative first-coordinate inverse satisfy both native identity equations.

Source: derived here. -/
theorem integral_actual_inverse_laws :
    (periodicCoherentLift ℤ).val ≫ originalLimitToRegular ℤ =
        𝟙 (SequentialPolynomial.regular ℤ) ∧
      originalLimitToRegular ℤ ≫ (periodicCoherentLift ℤ).val =
        𝟙 (limit (middleTower ℤ)) :=
  ⟨periodicCoherentLift_originalInverse ℤ, originalInverse_periodicCoherentLift ℤ⟩

/-- **Zero-divisor actual inverse laws.** The identical original maps
over \(\mathbb Z/6\) satisfy both native inverse equations. The coefficient
ring remains nontrivial with zero divisors.

Source: derived here. -/
theorem mod_six_actual_inverse_laws :
    (periodicCoherentLift (ZMod 6)).val ≫ originalLimitToRegular (ZMod 6) =
        𝟙 (SequentialPolynomial.regular (ZMod 6)) ∧
      originalLimitToRegular (ZMod 6) ≫ (periodicCoherentLift (ZMod 6)).val =
        𝟙 (limit (middleTower (ZMod 6))) :=
  ⟨periodicCoherentLift_originalInverse (ZMod 6),
    originalInverse_periodicCoherentLift (ZMod 6)⟩

/-- **The integral forward model retains its signed components.** On
one, the first two original middle-limit components are
\((-1,1-X^2)\) and \((-X,1-X^2)\), as actual module values.

Source: derived here. -/
theorem integral_first_two_components :
    ((regularOriginalLimitIso ℤ).hom ≫ limit.π (middleTower ℤ) (op 0)).hom 1 =
        (-1, SequentialPolynomial.annihilatorPolynomial ℤ) ∧
      ((regularOriginalLimitIso ℤ).hom ≫ limit.π (middleTower ℤ) (op 1)).hom 1 =
        (-Polynomial.X, SequentialPolynomial.annihilatorPolynomial ℤ) := by
  constructor <;> rw [regularOriginalLimitIso_apply] <;> simp

/-- **A free middle limit does not make the original integral quotient
map epic.** The coherent unit obstruction remains nonzero in the original
sequence over \(\mathbb Z\).

Source: derived here. -/
theorem integral_quotient_not_epi : ¬ Epi (limMap (sequence ℤ).g) :=
  originalQuotient_not_epi ℤ

/-- **The original zero-divisor quotient is also non-epic.** Over
\(\mathbb Z/6\), the same native quotient-limit map has the original unit
obstruction, while the middle-limit object has its actual regular model.

Source: derived here. -/
theorem mod_six_quotient_not_epi : ¬ Epi (limMap (sequence (ZMod 6)).g) :=
  originalQuotient_not_epi (ZMod 6)

/-- **The actual zero-divisor coefficient module.** Use the regular
module over \(\mathbb Z/6\) as both arbitrary-module endpoints.

Source: derived here. -/
abbrev sixModule : ModuleCat.{0} (ZMod 6) := ModuleCat.of (ZMod 6) (ZMod 6)

/-- **First nonzero word map.** Multiplication by two is the even word
endomorphism of the actual regular six-element module.

Source: derived here. -/
abbrev sixEven : sixModule ⟶ sixModule := (2 : ℕ) • 𝟙 sixModule

/-- **Second nonzero word map.** Multiplication by three is the odd word
endomorphism on the same module and original carrier.

Source: derived here. -/
abbrev sixOdd : sixModule ⟶ sixModule := (3 : ℕ) • 𝟙 sixModule

/-- **Native actual zero-bond inverse-limit model.** With homogeneous
bond zero and the two word maps, the actual chosen middle limit is the original
regular module over \(\mathbb Z/6\). Its left vanishing is proved, not assumed.

Source: derived here. -/
abbrev sixZeroBondModel :
    limit (tower sixModule sixModule (0 : sixModule ⟶ sixModule) sixEven sixOdd) ≅ sixModule :=
  zeroMiddleLimitIso sixModule sixModule sixEven sixOdd

/-- **Both original word maps are nonzero.** Evaluation at one witnesses
nonzero maps 2 and 3 on the same actual six-element module.

Source: derived here. -/
theorem sixWords_ne_zero : sixEven ≠ 0 ∧ sixOdd ≠ 0 := by
  constructor
  · intro h
    have hv := congrArg (fun f : sixModule ⟶ sixModule => f.hom (1 : ZMod 6)) h
    change (2 : ℕ) • (1 : ZMod 6) = 0 at hv
    rw [nsmul_eq_mul, mul_one] at hv
    exact (by decide : (2 : ZMod 6) ≠ 0) hv
  · intro h
    have hv := congrArg (fun f : sixModule ⟶ sixModule => f.hom (1 : ZMod 6)) h
    change (3 : ℕ) • (1 : ZMod 6) = 0 at hv
    rw [nsmul_eq_mul, mul_one] at hv
    exact (by decide : (3 : ZMod 6) ≠ 0) hv

/-- **Actual alternating inverse components.** The native inverse model
at one has components \((2,1)\), \((3,1)\) at indices zero and one in the
original zero-bond module tower.

Source: derived here. -/
theorem sixZeroBondModel_first_two :
    ((sixZeroBondModel).inv ≫
      limit.π (tower sixModule sixModule (0 : sixModule ⟶ sixModule) sixEven sixOdd)
        (op 0)).hom 1 = (2, 1) ∧
      ((sixZeroBondModel).inv ≫
        limit.π (tower sixModule sixModule (0 : sixModule ⟶ sixModule) sixEven sixOdd)
          (op 1)).hom 1 = (3, 1) := by
  constructor <;> rw [zeroMiddleLimitIso_inv_apply]
  · change ((2 : ℕ) • (1 : ZMod 6), 1) = (2, 1)
    rw [nsmul_eq_mul, mul_one]
  · change ((3 : ℕ) • (1 : ZMod 6), 1) = (3, 1)
    rw [nsmul_eq_mul, mul_one]

end MathlibExtTest.PeriodTwoLimitModels
