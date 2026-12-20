/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GameTheory.ContinuousUltimatum

/-! Tests for the responder's tie, off-path actions, and nonlinear utility. -/

open scoped unitInterval
open MathlibExt.GameTheory.ContinuousUltimatum

namespace MathlibExtTest.GameTheory.ContinuousUltimatum

private abbrev linear := BoundedOrderHom.id I

-- At the last subgame either action is locally optimal, for every normalized utility.
example (u v : BoundedOrderHom I I) : (payoffs u v 1 true).2 = (payoffs u v 1 false).2 := by
  simpa [payoffs] using (show v 0 = 0 from map_bot v)

-- Rejecting the whole-pie demand does not support *any* equilibrium demand.
example (x : I) (f : I → Bool) (hf : f 1 = false) :
    ¬ IsSubgamePerfect linear linear (profile x f) := by
  intro h
  have he := (isSubgamePerfect_iff linear linear strictMono_id strictMono_id _).1 h
  have h1 := congrArg (fun s : (i : Bool) → Strategy i => s true 1) he
  change f 1 = true at h1
  simp [hf] at h1

-- Rejecting only the zero demand leaves the full-demand play unchanged. This profile is
-- Nash at the root but fails subgame perfection at the unreached zero demand.
private noncomputable def rejectZero (y : I) : Bool := if y = 0 then false else true

example : (strategicForm linear linear).IsNash (profile 1 rejectZero) ∧
    ¬ IsSubgamePerfect linear linear (profile 1 rejectZero) := by
  constructor
  · apply ((strategicForm linear linear).isNash_iff_update_le _).2
    intro i t
    cases i with
    | false =>
      simp only [strategicForm, Function.update_self, Function.update_of_ne (by decide : true ≠ false),
        profile, payoffs, rejectZero, one_ne_zero, ↓reduceIte]
      split <;> simp [unitInterval.le_one]
    | true =>
      cases h : t 1 <;> simp [strategicForm, profile, payoffs, rejectZero, h]
  · intro h
    have he := (isSubgamePerfect_iff linear linear strictMono_id strictMono_id _).1 h
    have hz := congrArg (fun s : (i : Bool) → Strategy i => s true 0) he
    simp [profile, rejectZero] at hz

private theorem curved_strict : StrictMono fun x : I => unitInterval.symm
    (unitInterval.symm x * unitInterval.symm x) := by
  intro a b hab
  apply unitInterval.strictAnti_symm
  exact mul_self_lt_mul_self (unitInterval.nonneg _) (unitInterval.strictAnti_symm hab)

-- The proposer values share x at 1 - (1 - x)², not at its size x.
private def curved : BoundedOrderHom I I where
  toFun x := unitInterval.symm (unitInterval.symm x * unitInterval.symm x)
  monotone' := curved_strict.monotone
  map_top' := by change unitInterval.symm (unitInterval.symm 1 * _) = 1; simp
  map_bot' := by
    change unitInterval.symm (unitInterval.symm 0 * unitInterval.symm 0) = 0
    rw [unitInterval.symm_zero, mul_one, unitInterval.symm_one]

example : ∃! s, IsSubgamePerfect curved linear s := by
  simp only [isSubgamePerfect_iff curved linear curved_strict strictMono_id]
  exact existsUnique_eq

#print axioms MathlibExt.GameTheory.ContinuousUltimatum.isSubgamePerfect_iff

end MathlibExtTest.GameTheory.ContinuousUltimatum
