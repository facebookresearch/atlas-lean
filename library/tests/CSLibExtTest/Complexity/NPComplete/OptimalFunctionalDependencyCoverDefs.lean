/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.OptimalFunctionalDependencyCoverDefs

namespace MetaMathlibExt.Complexity.NPComplete.OptimalFunctionalDependencyCover

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : OptimalFunctionalDependencyCoverInstance) :
    optimalFunctionalDependencyCoverDec (bitEncode i) = true ↔
      WellFormed i ∧ OptimalFunctionalDependencyCoverFeasible i := by
  simp [optimalFunctionalDependencyCoverDec, bitDecode_bitEncode]

/-- `size` counts the attribute occurrences on both sides of every dependency. -/
example : size ({⟨{0}, {1}⟩, ⟨{0}, {0, 1}⟩} : Finset (Cslib.Databases.FD (Fin 2))) = 5 := by
  decide

/-- `0 → 1` and the redundant `0 → {0, 1}` are covered by `0 → 1` alone, of size `2`. -/
example : optimalFunctionalDependencyCoverDec (bitEncode ((2, [([0], [1]), ([0], [0, 1])], 2) :
    OptimalFunctionalDependencyCoverInstance)) = true :=
  (dec_bitEncode _).2 ⟨by unfold WellFormed; decide, {⟨{0}, {1}⟩}, by decide, by decide⟩

/-- A cover of size `0` consists of trivial dependencies, which cannot imply `0 → 1`: the two
tuples `00` and `01` satisfy every trivial dependency but not `0 → 1`. -/
private theorem size_zero_infeasible :
    ¬ OptimalFunctionalDependencyCoverFeasible ((2, [([0], [1])], 0) :
      OptimalFunctionalDependencyCoverInstance) := by
  rintro ⟨G, ⟨-, hG⟩, hsize⟩
  have hrhs : ∀ g ∈ G, g.rhs = ∅ := fun g hg => by
    have := (Finset.sum_eq_zero_iff.mp (Nat.le_zero.mp hsize)) g hg
    exact Finset.card_eq_zero.mp (by omega)
  have hder := hG ⟨{0}, {1}⟩ (by decide)
  let t : Fin 2 → ℕ := fun _ => 0
  let u : Fin 2 → ℕ := fun a => if a = 1 then 1 else 0
  have hsat : Cslib.Databases.Satisfies ({t, u} : Set (Fin 2 → ℕ)) G := by
    intro g hg _ _ _ _ _ a ha
    rw [hrhs g hg] at ha
    simp at ha
  have := Cslib.Databases.Derives.sound hsat hder t (by simp) u (by simp)
    (fun b hb => by simp at hb; subst hb; rfl) 1 (by simp)
  exact absurd this (by decide)

/-- The decision problem rejects the well-formed `0 → 1` with bound `0`. -/
example : WellFormed ((2, [([0], [1])], 0) : OptimalFunctionalDependencyCoverInstance) ∧
    optimalFunctionalDependencyCoverDec (bitEncode ((2, [([0], [1])], 0) :
      OptimalFunctionalDependencyCoverInstance)) = false :=
  ⟨by unfold WellFormed; decide,
    by simp [optimalFunctionalDependencyCoverDec, bitDecode_bitEncode, size_zero_infeasible]⟩

/-- A dependency `0 → 5` loses its right side to `deps`, leaving the trivial `0 → ∅`, which the
empty cover implies; but the instance is malformed. -/
example : OptimalFunctionalDependencyCoverFeasible ((2, [([0], [5])], 0) :
      OptimalFunctionalDependencyCoverInstance) ∧
    ¬ WellFormed ((2, [([0], [5])], 0) : OptimalFunctionalDependencyCoverInstance) :=
  ⟨⟨∅, by decide, by decide⟩, by unfold WellFormed; decide⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : optimalFunctionalDependencyCoverDec [true] = false := by
  have h : bitDecode (α := OptimalFunctionalDependencyCoverInstance) [true] = none := rfl
  simp [optimalFunctionalDependencyCoverDec, h]

end MetaMathlibExt.Complexity.NPComplete.OptimalFunctionalDependencyCover
