/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.UnitMultiprocessorTaskJobShopReleaseWeightedUnitMultiprocessorTaskJobShopReleaseWeightedMemNP
import Mathlib.Algebra.BigOperators.Fin

namespace CSLibExtTest.Complexity.NPComplete
namespace
  UnitMultiprocessorTaskJobShopReleaseWeightedUnitMultiprocessorTaskJobShopReleaseWeightedMemNP

open MetaMathlibExt BitstringEncoding ComplexityTheory
open MetaMathlibExt.Complexity.NPComplete
open UnitMultiprocessorTaskJobShopReleaseWeighted
open UnitMultiPurposeJobShopMakespan (Operation IsMPMInstance)

/-- A job released at time two needs both processors. A later, zero-weight job needs two slots. -/
private abbrev shop (K : ℕ) : UnitMultiprocessorTaskJobShopReleaseWeightedInstance :=
  ((2, [[[1, 2]], [[2], [1]]], K), [(2, 3), (10, 0)])

private theorem shop_wellFormed : WellFormed (shop 9) := by
  unfold WellFormed UnitMultiprocessorTaskJobShopMakespan.WellFormed IsMPMInstance
  decide

private def start (t : Operation (shop 9).1) : ℕ :=
  if t.1.val = 0 then 2 else 10 + t.2.val

private theorem shop_feasible :
    UnitMultiprocessorTaskJobShopReleaseWeightedFeasible (shop 9) := by
  have hinj : ∀ t u : Operation (shop 9).1, t ≠ u → start t ≠ start u := by decide
  refine ⟨start, ⟨fun t u h _ => hinj t u h, by decide⟩, by decide,
    fun j => if j.val = 0 then 3 else 12, by decide, ?_⟩
  change ∑ j : Fin 2, _ ≤ 9
  rw [Fin.sum_univ_two]
  decide

private theorem shop_infeasible :
    ¬ UnitMultiprocessorTaskJobShopReleaseWeightedFeasible (shop 8) := by
  rintro ⟨σ, _, hr, C, hc, hb⟩
  let j : Fin (shop 8).1.2.1.length := ⟨0, by decide⟩
  let k : Fin ((shop 8).1.2.1.get j).length := ⟨0, by decide⟩
  have h1 := hr j k rfl
  have h2 := hc j k rfl
  change 2 ≤ σ ⟨j, k⟩ at h1
  change C j = σ ⟨j, k⟩ + 1 at h2
  change (∑ a : Fin 2, ((shop 8).2.getD a (0, 0)).2 * C a) ≤ 8 at hb
  rw [Fin.sum_univ_two] at hb
  change 3 * C j + 0 * C (1 : Fin 2) ≤ 8 at hb
  omega

/-- The same polynomial-time verifier accepts a certificate at budget nine and rejects all
certificates at budget eight, even with a job that cannot start until after either budget. -/
example : ∃ p : Polynomial ℕ, ∃ R : List Bool × List Bool → Bool,
    IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode (shop 9)).length ∧
      R (bitEncode (shop 9), w)) ∧
    ¬ (∃ w : List Bool, w.length ≤ p.eval (bitEncode (shop 8)).length ∧
      R (bitEncode (shop 8), w)) := by
  classical
  obtain ⟨p, R, hR, h⟩ := unitMultiprocessorTaskJobShopReleaseWeighted_mem_NP
  refine ⟨p, R, hR, (h _).mp ?_, fun hw => ?_⟩
  · simp [unitMultiprocessorTaskJobShopReleaseWeightedDec, bitDecode_bitEncode,
      shop_wellFormed, shop_feasible]
  · have hno : unitMultiprocessorTaskJobShopReleaseWeightedDec (bitEncode (shop 8)) = false := by
      simp [unitMultiprocessorTaskJobShopReleaseWeightedDec, bitDecode_bitEncode, shop_infeasible]
    simpa [hno] using (h _).mpr hw

end
  UnitMultiprocessorTaskJobShopReleaseWeightedUnitMultiprocessorTaskJobShopReleaseWeightedMemNP

end CSLibExtTest.Complexity.NPComplete
