/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.Algebra.Category.FGModuleCat.GeneralCentralLocalizationLift

/-!
# The original balanced tensor pairing on native central localization

For an associative ring R and an arbitrary central multiplicative set S,
the native Ore module realizes the balanced tensor universal property.
The actual pairing sends a,m to a times the original localization unit.

Right R balance uses the original ring map and original R action on M.
A map additive in M, left A linear and right R balanced descends through
the earned original semilinear localization lift. The original unit gives
uniqueness, and every fraction is the literal pairing with 1/s.

All module carrier universes remain independent. Noetherianity enters the
subsequent abelian finite-category theorem.

Source: Weibel II.Application 6.4.1 and V.Application 6.1, printed pages 120 and 406.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace FGModuleCat

universe uR uM uN

variable {R : Type uR} [Ring R] (S : Submonoid (Subring.center R))
variable {M : Type uM} [AddCommGroup M] [Module R M]

/-- The literal balanced scalar-extension pairing on the actual native localized module. -/
def generalCentralLocalizationTensorPair
    (a : GeneralCentralLocalizationRing S) (m : M) : GeneralCentralLocalization S M :=
  a • generalCentralLocalizationUnit S m

/-- The original tensor pairing at the ring unit is the original localization unit. -/
theorem generalCentralLocalizationTensorPair_one (m : M) :
    generalCentralLocalizationTensorPair S 1 m = generalCentralLocalizationUnit S m :=
  one_smul _ _

/-- Addition in the original localized-ring coordinate is actual scalar addition. -/
theorem generalCentralLocalizationTensorPair_add_left
    (a b : GeneralCentralLocalizationRing S) (m : M) :
    generalCentralLocalizationTensorPair S (a + b) m =
      generalCentralLocalizationTensorPair S a m +
        generalCentralLocalizationTensorPair S b m :=
  add_smul _ _ _

/-- Addition in the original module coordinate follows the actual original unit. -/
theorem generalCentralLocalizationTensorPair_add_right
    (a : GeneralCentralLocalizationRing S) (m n : M) :
    generalCentralLocalizationTensorPair S a (m + n) =
      generalCentralLocalizationTensorPair S a m +
        generalCentralLocalizationTensorPair S a n := by
  simp only [generalCentralLocalizationTensorPair, map_add, smul_add]

/-- The literal pairing is linear for the original left localized-ring action. -/
theorem generalCentralLocalizationTensorPair_smul_left
    (a b : GeneralCentralLocalizationRing S) (m : M) :
    generalCentralLocalizationTensorPair S (a * b) m =
      a • generalCentralLocalizationTensorPair S b m :=
  mul_smul _ _ _

/-- The original right R balance uses actual multiplication by the original ring map. -/
theorem generalCentralLocalizationTensorPair_balance
    (a : GeneralCentralLocalizationRing S) (r : R) (m : M) :
    generalCentralLocalizationTensorPair S (a * generalCentralLocalizationRingMap S r) m =
      generalCentralLocalizationTensorPair S a (r • m) := by
  change (a * generalCentralLocalizationRingMap S r) • generalCentralLocalizationUnit S m =
    a • generalCentralLocalizationUnit S (r • m)
  rw [mul_smul, generalCentralLocalizationRingMap_smul,
    (generalCentralLocalizationUnit S).map_smul]

/-- Every original native fraction is the tensor pairing of its numerator with 1/s. -/
theorem generalCentralLocalizationTensorPair_fraction (m : M) (s : S) :
    generalCentralLocalizationTensorPair S (generalCentralLocalizationMk S (1 : R) s) m =
      generalCentralLocalizationMk S m s := by
  simpa only [generalCentralLocalizationTensorPair, generalCentralLocalizationMk] using
    (generalCentralLocalizationMk_as_smul_unit S m s).symm

section BalancedLift

variable {N : Type uN} [AddCommGroup N] [Module (GeneralCentralLocalizationRing S) N]

/-- Actual balance and left linearity derive the original ring-semilinear numerator map. -/
def generalCentralLocalizationTensorLinearSource
    (b : GeneralCentralLocalizationRing S → M → N)
    (hAdd : ∀ a m n, b a (m + n) = b a m + b a n)
    (hLeft : ∀ a a' m, b (a * a') m = a • b a' m)
    (hBalance : ∀ a r m, b (a * generalCentralLocalizationRingMap S r) m = b a (r • m)) :
    M →ₛₗ[generalCentralLocalizationRingMap S] N where
  toFun m := b 1 m
  map_add' := hAdd 1
  map_smul' r m := by
    calc
      b 1 (r • m) = b (generalCentralLocalizationRingMap S r) m := by
        simpa only [one_mul] using (hBalance 1 r m).symm
      _ = generalCentralLocalizationRingMap S r • b 1 m := by
        simpa only [mul_one] using hLeft (generalCentralLocalizationRingMap S r) 1 m

/-- The actual semilinear numerator is the original balanced map at the ring unit. -/
theorem generalCentralLocalizationTensorLinearSource_apply
    (b : GeneralCentralLocalizationRing S → M → N)
    (hAdd : ∀ a m n, b a (m + n) = b a m + b a n)
    (hLeft : ∀ a a' m, b (a * a') m = a • b a' m)
    (hBalance : ∀ a r m, b (a * generalCentralLocalizationRingMap S r) m = b a (r • m))
    (m : M) :
    generalCentralLocalizationTensorLinearSource S b hAdd hLeft hBalance m = b 1 m := rfl

/-- The original balanced map descends by the actual original native localization lift. -/
def generalCentralLocalizationTensorLift
    (b : GeneralCentralLocalizationRing S → M → N)
    (hAdd : ∀ a m n, b a (m + n) = b a m + b a n)
    (hLeft : ∀ a a' m, b (a * a') m = a • b a' m)
    (hBalance : ∀ a r m, b (a * generalCentralLocalizationRingMap S r) m = b a (r • m)) :
    GeneralCentralLocalization S M →ₗ[GeneralCentralLocalizationRing S] N :=
  generalCentralLocalizationLiftSemilinear S
    (generalCentralLocalizationTensorLinearSource S b hAdd hLeft hBalance)

/-- The whole original balanced lift retains its literal unit value. -/
theorem generalCentralLocalizationTensorLift_unit
    (b : GeneralCentralLocalizationRing S → M → N)
    (hAdd : ∀ a m n, b a (m + n) = b a m + b a n)
    (hLeft : ∀ a a' m, b (a * a') m = a • b a' m)
    (hBalance : ∀ a r m, b (a * generalCentralLocalizationRingMap S r) m = b a (r • m))
    (m : M) :
    generalCentralLocalizationTensorLift S b hAdd hLeft hBalance
      (generalCentralLocalizationUnit S m) = b 1 m :=
  generalCentralLocalizationLiftSemilinear_unit S
    (generalCentralLocalizationTensorLinearSource S b hAdd hLeft hBalance) m

/-- Every original tensor-pairing value is the specified original balanced value. -/
theorem generalCentralLocalizationTensorLift_pair
    (b : GeneralCentralLocalizationRing S → M → N)
    (hAdd : ∀ a m n, b a (m + n) = b a m + b a n)
    (hLeft : ∀ a a' m, b (a * a') m = a • b a' m)
    (hBalance : ∀ a r m, b (a * generalCentralLocalizationRingMap S r) m = b a (r • m))
    (a : GeneralCentralLocalizationRing S) (m : M) :
    generalCentralLocalizationTensorLift S b hAdd hLeft hBalance
      (generalCentralLocalizationTensorPair S a m) = b a m := by
  change generalCentralLocalizationTensorLift S b hAdd hLeft hBalance
    (a • generalCentralLocalizationUnit S m) = b a m
  rw [map_smul, generalCentralLocalizationTensorLift_unit]
  simpa only [mul_one] using (hLeft a 1 m).symm

/-- The actual native module realizes the original noncommutative balanced tensor property. -/
theorem generalCentralLocalizationTensor_universal
    (b : GeneralCentralLocalizationRing S → M → N)
    (hAdd : ∀ a m n, b a (m + n) = b a m + b a n)
    (hLeft : ∀ a a' m, b (a * a') m = a • b a' m)
    (hBalance : ∀ a r m, b (a * generalCentralLocalizationRingMap S r) m = b a (r • m)) :
    ∃! f : GeneralCentralLocalization S M →ₗ[GeneralCentralLocalizationRing S] N,
      ∀ a m, f (generalCentralLocalizationTensorPair S a m) = b a m := by
  refine ⟨generalCentralLocalizationTensorLift S b hAdd hLeft hBalance,
    generalCentralLocalizationTensorLift_pair S b hAdd hLeft hBalance, ?_⟩
  intro f hf
  apply generalCentralLocalizationLiftSemilinear_unique S
    (generalCentralLocalizationTensorLinearSource S b hAdd hLeft hBalance) f
  intro m
  simpa only [generalCentralLocalizationTensorPair, one_smul,
    generalCentralLocalizationTensorLinearSource_apply] using hf 1 m

end BalancedLift

section OriginalMaps

variable {N : Type uN} [AddCommGroup N] [Module R N]

/-- The original native map acts on the original tensor pairing by its original numerator map. -/
theorem generalCentralLocalizationMap_tensorPair
    (f : M →ₗ[R] N) (a : GeneralCentralLocalizationRing S) (m : M) :
    generalCentralLocalizationMap S f (generalCentralLocalizationTensorPair S a m) =
      generalCentralLocalizationTensorPair S a (f m) := by
  simp only [generalCentralLocalizationTensorPair, map_smul, generalCentralLocalizationMap_unit]

end OriginalMaps

end FGModuleCat
