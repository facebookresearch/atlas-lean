/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Dynamics.KolmogorovSinaiKsEntropyAddCircleRotationEqZero

open MeasureTheory
open MathlibExt.Dynamics.Ergodic.KolmogorovSinaiEntropy MathlibExt.Dynamics.KolmogorovSinaiWanted

namespace MathlibExtTest.Dynamics.KolmogorovSinaiKsEntropyAddCircleRotationEqZero

local notation "𝕋" => AddCircle (1 : ℝ)

/-- A measurable set and its complement form a measurable partition. -/
private theorem isMeasurablePartition_compl {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {A : Set X} (hA : MeasurableSet A) : IsMeasurablePartition μ ![A, Aᶜ] where
  measurableSet i := by
    fin_cases i
    · exact hA
    · exact hA.compl
  aedisjoint i j hij := by
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact (disjoint_compl_right (a := A)).aedisjoint
    · exact (disjoint_compl_left (a := A)).aedisjoint
    · exact absurd rfl hij
  measure_compl_iUnion := by
    have h : (⋃ i, ![A, Aᶜ] i) = Set.univ :=
      Set.eq_univ_of_forall fun x => Set.mem_iUnion.2 <| by
        by_cases hx : x ∈ A
        · exact ⟨0, hx⟩
        · exact ⟨1, hx⟩
    rw [h, Set.compl_univ, measure_empty]

-- The rotation by the irrational number `√2` has entropy zero.
example : ksEntropy (AddCircle.haarAddCircle : Measure 𝕋) (fun x => x + ((√2 : ℝ) : 𝕋)) = 0 :=
  ksEntropy_addCircle_rotation_eq_zero (α := √2)

-- So does the inverse rotation, by `-√2`.
example : ksEntropy (AddCircle.haarAddCircle : Measure 𝕋) (fun x => x + ((-√2 : ℝ) : 𝕋)) = 0 :=
  ksEntropy_addCircle_rotation_eq_zero (α := -√2)

-- A rational rotation, by `1 / 2`, has entropy zero as well.
example : ksEntropy (AddCircle.haarAddCircle : Measure 𝕋) (fun x => x + ((1 / 2 : ℝ) : 𝕋)) = 0 :=
  ksEntropy_addCircle_rotation_eq_zero (α := 1 / 2)

-- Corollary: under the rotation by `√2`, the partition of the circle into any measurable set
-- `A` and its complement has relative entropy zero.
example (A : Set 𝕋) (hA : MeasurableSet A) :
    entropyRel AddCircle.haarAddCircle (fun x => x + ((√2 : ℝ) : 𝕋)) ![A, Aᶜ] = 0 :=
  le_antisymm ((entropyRel_le_ksEntropy _ (isMeasurablePartition_compl _ hA)).trans
    (ksEntropy_addCircle_rotation_eq_zero (α := √2)).le) bot_le

-- Corollary: every measure-preserving system isomorphic modulo null sets to the rotation by `√2`
-- has entropy zero.
example {X : Type*} [MeasurableSpace X] {ν : Measure X} [IsProbabilityMeasure ν] {S : X → X}
    (hS : MeasurePreserving S ν ν)
    (h : IsIsomorphicMod0 ν S AddCircle.haarAddCircle (fun x => x + ((√2 : ℝ) : 𝕋))) :
    ksEntropy ν S = 0 := by
  rw [ksEntropy_eq_of_isIsomorphicMod0 hS (measurePreserving_add_right _ _) h]
  exact ksEntropy_addCircle_rotation_eq_zero (α := √2)

end MathlibExtTest.Dynamics.KolmogorovSinaiKsEntropyAddCircleRotationEqZero
