/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.SystemsBiology.MostPermissiveBooleanNetworks
import Mathlib.Tactic.FinCases

/-! # Most permissive Boolean networks: binarizations, a stuck network and uses of the theorems -/

namespace MostPermissiveBooleanNetworksTest

open Domains.Biology.SystemsBiology.MostPermissiveBooleanNetworks Relation
open scoped NNReal

-- With values `{0, 1, 2}`, the binarizations of `(0, 1, 2)` are exactly `(false, false, true)` and
-- `(false, true, true)`.
example : binarizations (m := 2) ![0, 1, 2] = {![false, false, true], ![false, true, true]} := by
  ext z
  simp only [mem_binarizations_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  revert z
  decide

-- With values `{0, 1, 2}`, the configuration `(zero, up, one)` is compatible with `(0, 1, 2)`, and
-- `(zero, one, one)` is not.
example : IsCompatible (m := 2) ![0, 1, 2] ![.zero, .up, .one] ∧
    ¬ IsCompatible (m := 2) ![0, 1, 2] ![.zero, .one, .one] := by
  simp only [isCompatible_iff]
  decide

-- For the one-component network `f(b) = b`, no most permissive transition leaves the configuration
-- `zero`.
example (c : Fin 1 → MPState) : ¬ MPStep (fun z => z) (fun _ => .zero) c := by
  rw [mpStep_iff]
  rintro ⟨i, s, -, h⟩
  rcases h with ⟨-, -, z, hz, hfz⟩ | ⟨-, h, -⟩ | ⟨-, h⟩ | ⟨-, h⟩
  · have hzi := ((mem_interpretations_iff.mp hz) i).1 rfl
    simp [hzi] at hfz
  · rcases h with h | h <;> cases h
  · cases h
  · cases h

-- For the one-component network `f(b) = b` and the vector field `F(u) = u`, the ODE form of the
-- theorem at the state `u = 1` gives a most permissive trajectory from `down` to `up`.
example : ReflTransGen (MPStep fun z : Fin 1 → Bool => z) ![.down] ![.up] := by
  have hF : RefinesODE (fun (x : Fin 1 → ℝ≥0) i => (x i : ℝ)) fun z => z := by
    rw [refinesODE_iff]
    intro x i
    refine ⟨fun h => ⟨fun _ => true, mem_odeBinarizations_iff.mpr fun j hj => ?_, rfl⟩,
      fun h => ?_⟩
    · have hi : i = j := Subsingleton.elim i j
      subst hi
      simp [hj] at h
    · exact absurd h (not_lt.mpr (x i).2)
  have hc : IsCompatibleODE (fun _ => (1 : ℝ≥0)) ![.down] := by
    rw [isCompatibleODE_iff]
    intro i
    fin_cases i
    simp
  have h := reflTransGen_mpStep_of_refinesODE hF hc
  have ht : (fun i => if (0 : ℝ) < ((fun _ => (1 : ℝ≥0)) i : ℝ) then MPState.up
      else if ((fun _ => (1 : ℝ≥0)) i : ℝ) < 0 ∧ 0 < (fun _ => (1 : ℝ≥0)) i then .down
      else ![MPState.down] i) = ![.up] := by
    funext i
    fin_cases i
    simp
  rwa [ht] at h

-- The refinement and its trajectory from `asynchronous_incomplete`, passed to the Boolean form of
-- completeness, give a most permissive trajectory from the all-`zero` to the all-`one`
-- configuration of the same network.
example : ReflTransGen (MPStep fun z : Fin 3 → Bool => ![!z 1, !z 0, !z 0 && z 1])
    (fun _ => .zero) (fun _ => .one) := by
  obtain ⟨hF, hpath, -⟩ := asynchronous_incomplete
  have h := reflTransGen_mpStep_of_refines_boolean (x := fun _ => false) (y := fun _ => true)
    (by norm_num) hF (by simpa using hpath)
  simpa using h

end MostPermissiveBooleanNetworksTest
