/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.TwoProcessorUnitJobShopChainsDefs

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorUnitJobShopChains

open JobShopScheduling (taskLength taskProcessor)
open TwoProcessorUnitNoWaitJobShopChains renaming Arc → NArc
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- Two one-task jobs, a unit task on processor `1` and a unit task on processor `2`, deadline `K`,
and the arcs `arcs`. -/
private abbrev twoJobs (K : ℕ) (arcs : List (ℕ × ℕ)) :
    TwoProcessorUnitJobShopChainsInstance :=
  ((2, [[(1, 1)], [(1, 2)]], K), arcs)

/-- The decision problem accepts an encoding exactly when the instance is well formed and
feasible. -/
example (i : TwoProcessorUnitJobShopChainsInstance) :
    twoProcessorUnitJobShopChainsDec (bitEncode i) = true ↔
      WellFormed i ∧ TwoProcessorUnitJobShopChainsFeasible i := by
  simp [twoProcessorUnitJobShopChainsDec, bitDecode_bitEncode]

/-- The single arc `0 → 1` is a chain: it has no cycle. -/
private theorem twoJobs_wellFormed (K : ℕ) (hK : 0 < K) : WellFormed (twoJobs K [(0, 1)]) := by
  unfold WellFormed TwoProcessorUnitNoWaitJobShopChains.WellFormed
  refine ⟨by
      unfold JobShopScheduling.WellFormed; dsimp only
      exact ⟨by decide, by decide, by decide, by decide, hK⟩,
    rfl, by dsimp only; decide, by dsimp only; decide, by dsimp only; decide,
    by dsimp only; decide, ?_⟩
  have harc : ∀ a b, NArc (twoJobs K [(0, 1)]) a b →
      (a : ℕ) = 0 ∧ (b : ℕ) = 1 := by
    unfold TwoProcessorUnitNoWaitJobShopChains.Arc; dsimp only; decide
  have htrans : ∀ a b, Relation.TransGen (NArc (twoJobs K [(0, 1)])) a b →
      (a : ℕ) = 0 ∧ (b : ℕ) = 1 := by
    intro a b h
    induction h with
    | single h => exact harc _ _ h
    | tail _ h ih => exact ⟨ih.1, (harc _ _ h).2⟩
  intro j h
  have := htrans j j h
  omega

/-- The arc `0 → 1` makes job `1` start after job `0` completes: both finish by time `2`. -/
private theorem chain_feasible :
    TwoProcessorUnitJobShopChainsFeasible (twoJobs 2 [(0, 1)]) :=
  ⟨fun t => t.1.1, by decide, by decide, by decide, by decide,
    by unfold Arc TwoProcessorUnitNoWaitJobShopChains.Arc; decide⟩

/-- The arc forces job `1` to complete at time `2` or later: deadline `1` fails. -/
private theorem chain_infeasible :
    ¬ TwoProcessorUnitJobShopChainsFeasible (twoJobs 1 [(0, 1)]) := by
  rintro ⟨σ, -, -, -, hd, harc⟩
  have a := harc ⟨0, by decide⟩ ⟨1, by decide⟩
    (by unfold Arc TwoProcessorUnitNoWaitJobShopChains.Arc; decide)
    ⟨0, by decide⟩ ⟨0, by decide⟩ rfl rfl
  have d := hd ⟨1, by decide⟩ ⟨0, by decide⟩ rfl
  change σ _ + 1 ≤ σ _ at a
  change σ _ + 1 ≤ 1 at d
  omega

/-- Without the arc both jobs run at time `0` on their own processors. -/
example : TwoProcessorUnitJobShopChainsFeasible (twoJobs 1 []) :=
  ⟨fun _ => 0, by decide, by decide, by decide, by decide,
    by unfold Arc TwoProcessorUnitNoWaitJobShopChains.Arc; decide⟩

/-- The decision problem accepts the encoding of the chain instance with bound `2`. -/
example :
    twoProcessorUnitJobShopChainsDec (bitEncode (twoJobs 2 [(0, 1)])) = true := by
  simp [twoProcessorUnitJobShopChainsDec, bitDecode_bitEncode,
    twoJobs_wellFormed 2 (by decide), chain_feasible]

/-- It rejects the encoding of the well-formed chain instance with bound `1`. -/
example : WellFormed (twoJobs 1 [(0, 1)]) ∧
    twoProcessorUnitJobShopChainsDec (bitEncode (twoJobs 1 [(0, 1)])) = false :=
  ⟨twoJobs_wellFormed 1 (by decide), by
    simp [twoProcessorUnitJobShopChainsDec, bitDecode_bitEncode,
      chain_infeasible]⟩

/-- Malformed: the arcs `0 → 1` and `1 → 0` form a cycle. -/
example : ¬ WellFormed (twoJobs 3 [(0, 1), (1, 0)]) := by
  rintro ⟨-, -, -, -, -, -, hc⟩
  exact hc ⟨0, by decide⟩
    (.tail (b := (⟨1, by decide⟩ : Fin 2))
      (.single (by unfold TwoProcessorUnitNoWaitJobShopChains.Arc; decide))
      (by unfold TwoProcessorUnitNoWaitJobShopChains.Arc; decide))

/-- Malformed: an arc must name two jobs. -/
example : ¬ WellFormed (twoJobs 3 [(0, 2)]) := by
  rintro ⟨-, -, -, h, -⟩
  exact absurd (h (0, 2) (by decide)) (by decide)

/-- Malformed: two arcs may not share their tail. -/
example : ¬ WellFormed (((2, [[(1, 1)], [(1, 2)], [(1, 1)]], 9), [(0, 1), (0, 2)]) :
    TwoProcessorUnitJobShopChainsInstance) := by
  rintro ⟨-, -, -, -, h, -⟩
  exact absurd (h (0, 1) (by decide) (0, 2) (by decide) rfl) (by decide)

/-- Malformed: tasks must have unit length. -/
example : ¬ WellFormed (((2, [[(2, 1)]], 9), []) :
    TwoProcessorUnitJobShopChainsInstance) := by
  rintro ⟨-, -, h, -⟩
  exact absurd (h [(2, 1)] (by decide) (2, 1) (by decide)) (by decide)

/-- Malformed: three processors. -/
example : ¬ WellFormed (((3, [[(1, 3)]], 9), []) :
    TwoProcessorUnitJobShopChainsInstance) := by
  rintro ⟨-, h, -⟩
  exact absurd h (by decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : twoProcessorUnitJobShopChainsDec [true] = false := by
  have h : bitDecode (α := TwoProcessorUnitJobShopChainsInstance) [true] =
    none := rfl
  simp [twoProcessorUnitJobShopChainsDec, h]

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorUnitJobShopChains
