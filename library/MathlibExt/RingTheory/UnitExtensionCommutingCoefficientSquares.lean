/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.UnitExtensionCoefficientChainCoherence

/-!
# Original commuting coefficient squares retain actual unit-extension and ideal-action routes

An actual ring-map square induces equal original ideal and
unit-extension maps through both routes. Native representative
values retain the complete commuting-square hypothesis and all original ideal inclusions.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR₁ uR₂ uS₁ uS₂

namespace MathlibExt.UnitExtensionCoefficients

open MathlibExt.SquareZeroBoundary

variable {R₁ : Type uR₁} [Ring R₁] {R₂ : Type uR₂} [Ring R₂]
variable {S₁ : Type uS₁} [Ring S₁] {S₂ : Type uS₂} [Ring S₂]

/-- **The actual ideal coefficient square retains the original ring-map equality.**
Fix original arbitrary ring maps \(R_1\xrightarrow{f_1}S_1\),
\(R_2\xrightarrow{f_2}S_2\), \(a:R_1\to R_2\), \(b:S_1\to S_2\),
and actual two-sided ideals with the displayed original membership inclusions.

For an original square \(b f_1=f_2 a\), the two original ideal
coefficient routes agree on each actual \(x\in I_1\), by applying that same ring-map equation.

Source: derived here.
-/
theorem idealCoefficientAddMap_commuting_square
    (I₁ : Ideal R₁) (I₂ : Ideal R₂) (J₁ : Ideal S₁) (J₂ : Ideal S₂)
    (f₁ : R₁ →+* S₁) (f₂ : R₂ →+* S₂) (a : R₁ →+* R₂) (b : S₁ →+* S₂)
    (hf₁ : I₁ ≤ J₁.comap f₁) (hf₂ : I₂ ≤ J₂.comap f₂)
    (ha : I₁ ≤ I₂.comap a) (hb : J₁ ≤ J₂.comap b)
    (hsq : b.comp f₁ = f₂.comp a) (x : I₁) :
    idealCoefficientAddMap J₁ J₂ b hb (idealCoefficientAddMap I₁ J₁ f₁ hf₁ x) =
      idealCoefficientAddMap I₂ J₂ f₂ hf₂ (idealCoefficientAddMap I₁ I₂ a ha x) := by
  apply Subtype.ext
  exact congrArg (fun f : R₁ →+* S₂ => f x.val) hsq

/-- **The actual quotient-unit coefficient square retains original unit representatives.**
Fix original arbitrary ring maps \(R_1\xrightarrow{f_1}S_1\),
\(R_2\xrightarrow{f_2}S_2\), \(a:R_1\to R_2\), \(b:S_1\to S_2\),
and actual two-sided ideals with the displayed original membership inclusions.

For the same actual ring square, the two quotient-unit routes agree.
An original representative of the quotient unit value and the unchanged original ring-map equality
prove the native unit equality without an expected-square premise.

Source: derived here.
-/
theorem quotientUnitCoefficientMap_commuting_square
    (I₁ : Ideal R₁) [I₁.IsTwoSided] (I₂ : Ideal R₂) [I₂.IsTwoSided]
    (J₁ : Ideal S₁) [J₁.IsTwoSided] (J₂ : Ideal S₂) [J₂.IsTwoSided]
    (f₁ : R₁ →+* S₁) (f₂ : R₂ →+* S₂) (a : R₁ →+* R₂) (b : S₁ →+* S₂)
    (hf₁ : I₁ ≤ J₁.comap f₁) (hf₂ : I₂ ≤ J₂.comap f₂)
    (ha : I₁ ≤ I₂.comap a) (hb : J₁ ≤ J₂.comap b)
    (hsq : b.comp f₁ = f₂.comp a) (q : (R₁ ⧸ I₁)ˣ) :
    quotientUnitCoefficientMap J₁ J₂ b hb (quotientUnitCoefficientMap I₁ J₁ f₁ hf₁ q) =
      quotientUnitCoefficientMap I₂ J₂ f₂ hf₂ (quotientUnitCoefficientMap I₁ I₂ a ha q) := by
  apply Units.ext
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective q.val
  change Ideal.quotientMap J₂ b hb (Ideal.quotientMap J₁ f₁ hf₁ q.val) =
    Ideal.quotientMap J₂ f₂ hf₂ (Ideal.quotientMap I₂ a ha q.val)
  rw [← hr, Ideal.quotientMap_mk, Ideal.quotientMap_mk,
    Ideal.quotientMap_mk, Ideal.quotientMap_mk]
  exact congrArg (fun x : S₂ => Ideal.Quotient.mk J₂ x)
    (congrArg (fun f : R₁ →+* S₂ => f r) hsq)

/-- **The actual invisible-kernel unit coefficient square retains original inverse values.**
Fix original arbitrary ring maps \(R_1\xrightarrow{f_1}S_1\),
\(R_2\xrightarrow{f_2}S_2\), \(a:R_1\to R_2\), \(b:S_1\to S_2\),
and actual two-sided ideals with the displayed original membership inclusions.

For the same original square, both routes on a native invisible-kernel
unit agree because its actual original ring value satisfies the same square equation.
Its unit and ideal membership data are retained by the native coefficient maps.

Source: derived here.
-/
theorem invisibleKernelUnitCoefficientMap_commuting_square
    (I₁ : Ideal R₁) [I₁.IsTwoSided] (I₂ : Ideal R₂) [I₂.IsTwoSided]
    (J₁ : Ideal S₁) [J₁.IsTwoSided] (J₂ : Ideal S₂) [J₂.IsTwoSided]
    (f₁ : R₁ →+* S₁) (f₂ : R₂ →+* S₂) (a : R₁ →+* R₂) (b : S₁ →+* S₂)
    (hf₁ : I₁ ≤ J₁.comap f₁) (hf₂ : I₂ ≤ J₂.comap f₂)
    (ha : I₁ ≤ I₂.comap a) (hb : J₁ ≤ J₂.comap b)
    (hsq : b.comp f₁ = f₂.comp a) (u : (idealUnitReduction I₁).ker) :
    invisibleKernelUnitCoefficientMap J₁ J₂ b hb
      (invisibleKernelUnitCoefficientMap I₁ J₁ f₁ hf₁ u) =
      invisibleKernelUnitCoefficientMap I₂ J₂ f₂ hf₂
        (invisibleKernelUnitCoefficientMap I₁ I₂ a ha u) := by
  apply Subtype.ext
  apply Units.ext
  exact congrArg (fun f : R₁ →+* S₂ => f u.val.val) hsq

end MathlibExt.UnitExtensionCoefficients
