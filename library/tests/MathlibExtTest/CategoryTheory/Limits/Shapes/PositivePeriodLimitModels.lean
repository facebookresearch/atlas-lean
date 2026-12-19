/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialPositivePeriodPolynomialPulse
public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialPositivePeriodTwoSpecialization
public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialPeriodTwoZeroModel
public import Mathlib.Data.ZMod.Basic

/-!
# Actual positive-period kernel and polynomial controls

The polynomial pulse tower has an actual regular-module middle-limit model
for every positive period. Period three gives nonzero models over both
\(\mathbb Z\) and \(\mathbb Z/6\), with both native inverse laws.

An independent zero-homogeneous-bond example over \(\mathbb Z/6\) has a
three-letter nonzero word 2,3,1 and the actual finite categorical kernel model.
The actual period-two specialization is also bound to the original tower.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.Limits.PeriodicGeneral
open CategoryTheory.Limits.PeriodicGeneral.PolynomialPulse

namespace MathlibExtTest.PositivePeriodLimitModels

/-- **Integral period-three actual regular model.** The original
polynomial pulse tower at period three has both native inverse laws and a
nonzero forward map on the regular \(\mathbb Z[X]\)-module.

Source: derived here. -/
theorem integral_period_three_model :
    (pulseRegularLimitIso ℤ 3 (by decide)).hom ≫
        (pulseRegularLimitIso ℤ 3 (by decide)).inv =
          𝟙 (SequentialPolynomial.regular ℤ) ∧
    (pulseRegularLimitIso ℤ 3 (by decide)).inv ≫
        (pulseRegularLimitIso ℤ 3 (by decide)).hom =
          𝟙 (limit (pulseTower ℤ 3 (by decide))) ∧
    (pulseRegularLimitIso ℤ 3 (by decide)).hom ≠ 0 :=
  ⟨(pulseRegularLimitIso ℤ 3 (by decide)).hom_inv_id,
    (pulseRegularLimitIso ℤ 3 (by decide)).inv_hom_id,
    pulseRegularLimitIso_hom_ne_zero ℤ 3 (by decide)⟩

/-- **Zero-divisor period-three actual regular model.** The same
original tower over \(\mathbb Z/6\) has both inverse laws and a nonzero
forward map. No domain or flatness condition is imposed on the coefficient ring.

Source: derived here. -/
theorem mod_six_period_three_model :
    (pulseRegularLimitIso (ZMod 6) 3 (by decide)).hom ≫
        (pulseRegularLimitIso (ZMod 6) 3 (by decide)).inv =
          𝟙 (SequentialPolynomial.regular (ZMod 6)) ∧
    (pulseRegularLimitIso (ZMod 6) 3 (by decide)).inv ≫
        (pulseRegularLimitIso (ZMod 6) 3 (by decide)).hom =
          𝟙 (limit (pulseTower (ZMod 6) 3 (by decide))) ∧
    (pulseRegularLimitIso (ZMod 6) 3 (by decide)).hom ≠ 0 :=
  ⟨(pulseRegularLimitIso (ZMod 6) 3 (by decide)).hom_inv_id,
    (pulseRegularLimitIso (ZMod 6) 3 (by decide)).inv_hom_id,
    pulseRegularLimitIso_hom_ne_zero (ZMod 6) 3 (by decide)⟩

/-- **The actual six-element endpoint module.** Use the original regular
module over \(\mathbb Z/6\), with its smallest carrier universe.

Source: derived here. -/
abbrev sixModule : ModuleCat.{0} (ZMod 6) := ModuleCat.of (ZMod 6) (ZMod 6)

/-- **An actual three-letter word.** The finite word on the same module
has maps 2,3,1 at its original indices 0,1,2. The endomorphisms are actual
module maps, independent of any expected kernel outcome.

Source: derived here. -/
def sixWord (i : Fin 3) : sixModule ⟶ sixModule :=
  if i.val = 0 then (2 : ℕ) • 𝟙 _ else if i.val = 1 then (3 : ℕ) • 𝟙 _ else 𝟙 _

/-- **All three original word maps are nonzero.** Evaluation at one in
the same actual six-element module witnesses nonzero maps 2,3,1.

Source: derived here. -/
theorem sixWord_ne_zero : sixWord 0 ≠ 0 ∧ sixWord 1 ≠ 0 ∧ sixWord 2 ≠ 0 := by
  constructor
  · intro h
    have hv := congrArg (fun f : sixModule ⟶ sixModule => f.hom (1 : ZMod 6)) h
    change (2 : ℕ) • (1 : ZMod 6) = 0 at hv
    rw [nsmul_eq_mul, mul_one] at hv
    exact (by decide : (2 : ZMod 6) ≠ 0) hv
  · constructor
    · intro h
      have hv := congrArg (fun f : sixModule ⟶ sixModule => f.hom (1 : ZMod 6)) h
      change (3 : ℕ) • (1 : ZMod 6) = 0 at hv
      rw [nsmul_eq_mul, mul_one] at hv
      exact (by decide : (3 : ZMod 6) ≠ 0) hv
    · intro h
      have hv := congrArg (fun f : sixModule ⟶ sixModule => f.hom (1 : ZMod 6)) h
      change (1 : ZMod 6) = 0 at hv
      exact one_ne_zero hv

/-- **The actual period-three zero-bond categorical kernel model.** The
left limit is proved zero. The full finite word 2,3,1 and the original chosen
middle limit are retained in the native kernel isomorphism.

Source: derived here. -/
def sixPeriodThreeKernelModel :
    limit (finiteTower sixModule sixModule (0 : sixModule ⟶ sixModule) 3 (by decide) sixWord) ≅
      kernel (finiteRelation sixModule sixModule (0 : sixModule ⟶ sixModule) 3 sixWord) :=
  finiteLimitNativeKernelIso sixModule sixModule 0 3 (by decide) sixWord
    (PeriodTwo.zeroLeftLimit_isZero sixModule)

/-- **The general model retains the actual original period-two tower.**
For the two actual word maps 2 and 3 and zero homogeneous bond, its native chosen
limit has the original period-two finite-relation kernel model.

Source: derived here. -/
def sixOriginalTwoKernelModel :
    limit (PeriodTwo.tower sixModule sixModule (0 : sixModule ⟶ sixModule)
      ((2 : ℕ) • 𝟙 _) ((3 : ℕ) • 𝟙 _)) ≅
      kernel (PeriodTwo.relation sixModule sixModule (0 : sixModule ⟶ sixModule)
        ((2 : ℕ) • 𝟙 _) ((3 : ℕ) • 𝟙 _)) :=
  originalTwoNativeKernelIso sixModule sixModule 0 ((2 : ℕ) • 𝟙 _) ((3 : ℕ) • 𝟙 _)
    (PeriodTwo.zeroLeftLimit_isZero sixModule)

end MathlibExtTest.PositivePeriodLimitModels
