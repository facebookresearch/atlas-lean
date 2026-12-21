/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MechanismDesign.GeneralizedWelfare.SerialBits
meta import CSLibExt.Algorithms.Lean.MechanismDesign.GeneralizedWelfare.SerialBits
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Data.Int.Basic

/-!
# Course exercise 9.5: decoding raw bits does not validate the weights

The decoder accepts any string that encodes tables of the declared shape with positive
denominators; it does not check that the weights are nonnegative or sum to one. On the week-9
tables with the signed weights `(-1, 2)` (they sum to one but are not a prior, since one is
negative) and threshold `5`, the arithmetic decision is `false`, yet a nonmanipulable mechanism
(constant outcome `b`, no payment) reaches weighted objective `5`. So "answer `true` iff some
nonmanipulable mechanism reaches the threshold" needs nonnegative weights.
-/

@[expose] public section

namespace CSLibExtTest.Algorithms.Lean.MechanismDesign.GeneralizedWelfare.CourseExercisesBits

open CSLibExt.Algorithms.Lean.MechanismDesign.GeneralizedWelfare
open CSLibExt.Algorithms.Lean.MechanismDesign.GeneralizedWelfare.BitCost
open CSLibExt.Algorithms.Lean.MechanismDesign.GeneralizedWelfare.SerialRead
open CSLibExt.Algorithms.Lean.MechanismDesign.GeneralizedWelfare.SerialBits

/-- Binary digits of `k`, least significant first, with `fuel` bounding the recursion. -/
def nbAux : ℕ → ℕ → Bits
  | 0, _ => []
  | f + 1, k => if k = 0 then [] else (k % 2 == 1) :: nbAux f (k / 2)

/-- Binary encoding of `a / b` in sign-magnitude form. -/
def enc (a : ℤ) (b : ℕ) : BQ :=
  ((nbAux a.toNat a.toNat, nbAux (-a).toNat (-a).toNat), nbAux b b)

/-- The instance of Exercise 9.1 as serial tables, with threshold `t`. -/
def ex91 (t : BQ) : SInstance :=
  ⟨[[enc 0 1, enc 1 1], [enc 0 1, enc 3 1]], [[enc 2 1, enc 1 1], [enc 2 1, enc 3 1]],
    [enc 1 2, enc 1 2], t⟩

theorem ex91_shape_five_halves : (ex91 (enc 5 2)).Shape 1 1 := by
  unfold SInstance.Shape ex91; decide +kernel

theorem ex91_shape_three : (ex91 (enc 3 1)).Shape 1 1 := by
  unfold SInstance.Shape ex91; decide +kernel

theorem ex91_wellFormed_five_halves : (ex91 (enc 5 2)).WellFormed := by
  unfold SInstance.WellFormed Pos ex91; decide +kernel

theorem ex91_wellFormed_three : (ex91 (enc 3 1)).WellFormed := by
  unfold SInstance.WellFormed Pos ex91; decide +kernel

/-- **Exercise 9.5(a).** On the bit code of the instance of 9.1 the procedure answers `true` at
threshold `5/2` and `false` at threshold `3`; each answer is the arithmetic decision of the
decoded instance. -/
theorem ex9_5a :
    (decideBitsT (encodeInstance (ex91 (enc 5 2)) 1 1)).ret = true ∧
      (decideBitsT (encodeInstance (ex91 (enc 3 1)) 1 1)).ret = false := by
  rw [decideBitsT_encode ex91_shape_five_halves ex91_wellFormed_five_halves,
    decideBitsT_encode ex91_shape_three ex91_wellFormed_three]
  constructor <;> decide +kernel

/-- The week-9 tables with signed weights `(-1, 2)` and threshold `5`. -/
def negPrior : GInstance ℚ 2 1 :=
  ⟨![![0, 1], ![0, 3]], ![![2, 1], ![2, 3]], ![-1, 2], 5⟩

/-- Constant outcome `b`, no payment. -/
def constB : DetMech ℚ 2 1 := ⟨fun _ => 1, fun _ => 0⟩

/-- **Exercise 9.5(b).** The objective is generalized social welfare and the weights sum to one,
the arithmetic decision is `false`, but the economic yes-condition holds. -/
theorem ex9_5c :
    IsGeneralizedWelfare negPrior.u negPrior.g ∧ (∑ θ, negPrior.prior θ = 1) ∧
      samdDecideG negPrior 0 = false ∧ negPrior.SAMDYes := by
  refine ⟨(checkGeneralizedWelfare_iff _ _ 0).mp (by decide +kernel), by decide +kernel,
    by decide +kernel, constB, ?_, ?_⟩
  · intro θ θ'
    fin_cases θ <;> fin_cases θ' <;> decide +kernel
  · decide +kernel

end CSLibExtTest.Algorithms.Lean.MechanismDesign.GeneralizedWelfare.CourseExercisesBits
