/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Databases.ViewDetermination

/-! Tests with different sources and empty types. -/

namespace Bidirectional.ViewDeterminationTest

open PartialLens

-- Each fixed source gives an injection, but changing sources can hide a different view.
example : (∀ s : Bool, Function.Injective (fun v => s ^^ v)) ∧
    ¬ ViewDetermination (fun s v : Bool => s ^^ v) := by
  refine ⟨fun _ _ _ h => Bool.xor_right_inj.mp h, ?_⟩
  exact fun hd => Bool.false_ne_true (hd false true false true rfl)

-- Replacing the first component admits a unique well-behaved getter.
private def replaceFirst (s : Bool × ℕ) (v : Bool) : Bool × ℕ := (v, s.2)

example : ∃! get : Bool × ℕ → Bool,
    (ofTotal get (Function.swap replaceFirst)).WellBehavedOn Set.univ Set.univ := by
  apply (viewDetermination_iff_existsUnique_get _ (fun s => ⟨s.1, rfl⟩)).mp
  exact fun _ _ _ _ h => congrArg Prod.fst h

-- Even without a stabilizing view at (true, 1), the put still determines its view.
private def reset (_s : Bool × ℕ) (v : Bool) : Bool × ℕ := (v, 0)

example : ViewDetermination reset ∧ ¬ ∃ v, reset (true, 1) v = (true, 1) := by
  refine ⟨fun _ _ _ _ h => congrArg Prod.fst h, ?_⟩
  rintro ⟨v, h⟩
  exact Nat.zero_ne_one (congrArg Prod.snd h)

example : Function.FactorsThrough Prod.snd (Function.uncurry reset) :=
  (viewDetermination_iff_factorsThrough reset).mp (fun _ _ _ _ h => congrArg Prod.fst h)

-- With no views the property holds, although there is no getter from Unit.
example : ViewDetermination (fun (s : Unit) (_ : Empty) => s) ∧ ¬ Nonempty (Unit → Empty) :=
  ⟨fun _ _ v => Empty.elim v, fun ⟨g⟩ => Empty.elim (g ())⟩

example : ∃! get : Empty → Bool,
    (ofTotal get (fun _ s => s)).WellBehavedOn Set.univ Set.univ := by
  apply (viewDetermination_iff_existsUnique_get (fun s (_ : Bool) => s)
    (fun s => Empty.elim s)).mp
  exact fun s => Empty.elim s

end Bidirectional.ViewDeterminationTest
