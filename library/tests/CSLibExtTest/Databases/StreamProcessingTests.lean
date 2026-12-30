/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Databases.StreamProcessing

namespace Cslib.Databases.StreamProcessing.Tests

private abbrev schema : Finset ℕ := {3}

private def row (v : ℕ) : Tuple.Over ℕ schema :=
  ⟨fun a => if a = 3 then some v else none, by
    intro a
    by_cases h : a = 3 <;> simp [schema, h]⟩

-- One tuple occurs at every time, with unbounded multiplicity.
private noncomputable def rates : TimeVaryingRelation ℕ schema :=
  fun t => Finsupp.single (row 7) (t + 2)

private noncomputable def events : Stream ℕ schema :=
  Stream.equivTimeVaryingRelation.symm rates

private theorem count (t : ℕ) : events.count (row 7, t) = t + 2 :=
  Finsupp.single_eq_same

example : events.atTime 0 (row 7) = 2 := count 0

example : events.upTo 0 (row 7, 0) = 2 := count 0

example : events.upTo 4 (row 7, 4) = 6 := count 4

example : events.upTo 4 (row 7, 5) = 0 := rfl

example : (Function.support (events.upTo 4)).Finite :=
  events.finite_support_upTo 4

example : (Function.support events.count).Infinite := by
  apply (Set.infinite_range_of_injective (f := fun t : ℕ => (row 7, t))
    (fun _ _ h => congrArg Prod.snd h)).mono
  rintro _ ⟨t, rfl⟩
  change events.count (row 7, t) ≠ 0
  rw [count]
  exact Nat.succ_ne_zero (t + 1)

example : Stream.equivTimeVaryingRelation events = rates :=
  Stream.equivTimeVaryingRelation.apply_symm_apply rates

example : Stream.equivTimeVaryingRelation.symm (Stream.equivTimeVaryingRelation events) = events :=
  Stream.equivTimeVaryingRelation.symm_apply_apply events

example : rates.upTo 4 0 (row 7) = 2 := count 0

example : (Stream.equivTimeVaryingRelation events).upTo 4 4 (row 7) =
    events.upTo 4 (row 7, 4) :=
  events.upTo_agrees 4 4 (row 7)

example : List.ofFn (rates.upTo 0) = [rates 0] := by
  rw [TimeVaryingRelation.ofFn_upTo]
  rfl

example : (Stream.equivTimeVaryingRelation.symm
    (fun _ => (0 : BagRelation ℕ schema))).count (row 9, 17) = 0 := rfl

end Cslib.Databases.StreamProcessing.Tests
