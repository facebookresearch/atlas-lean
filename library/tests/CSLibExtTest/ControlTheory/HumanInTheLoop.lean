/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.ControlTheory.HumanInTheLoop

/-!
# Tests for human-in-the-loop controllers

Check both advisory values with both activity values, the timing of the advisory and failure
label, and composition with a partial, nondeterministic human stream relation.
-/

namespace Cslib.ControlTheory.HumanInTheLoop.Tests

open Cslib.Automata

/-- A valuation of the single environmental input variable. -/
private def input (b : Bool) : InputValuation Unit := ⟨fun _ => b⟩

/-- A valuation of the single output variable. -/
private def output (b : Bool) : OutputValuation Unit := ⟨fun _ => b⟩

/-- The advisory state toggles and decides whether to invert the input bit. The automatic
machine stores `!auto` and emits `auto` inverted exactly when its old state is `true`. -/
private def controller : Controller Unit Unit Bool Bool where
  automatic := {
    start := false
    step := fun q i => (!i.auto, output (if q then !i.auto else i.auto)) }
  advisory := {
    start := false
    step := fun q i => (!q, if q then !(i.value ()) else i.value ()) }
  failure := fun q => q

/-- The human state toggles, and the output is `auto` if the old state is `true` and `!auto`
otherwise. -/
private def human : MealyMachine Bool (AdvisedInput Unit) (OutputValuation Unit) where
  start := false
  step q i := (!q, output (if q then i.auto else !i.auto))

-- On the first step the advisory is the input bit, and the automatic and human outputs differ.
-- A request need not be acted on: `auto = false`, `active = false` selects the automatic output.
example : (controller.withMealyHuman human).transduce [(input false, false)] = [output false] :=
  rfl

-- `auto = false`, `active = true` selects the human output.
example : (controller.withMealyHuman human).transduce [(input false, true)] = [output true] :=
  rfl

-- `auto = true`, `active = false` selects the automatic output.
example : (controller.withMealyHuman human).transduce [(input true, false)] = [output true] :=
  rfl

-- A human may take control with no request: `auto = true`, `active = true` selects their output.
example : (controller.withMealyHuman human).transduce [(input true, true)] = [output false] :=
  rfl

/-- A constant environmental input with its only variable set to `false`. -/
private def inputs : ℕ → InputValuation Unit := fun _ => input false

-- The advisory changes between steps even though the environment does not.
example : (controller.stepAt inputs 0).humanInput.auto = false ∧
    (controller.stepAt inputs 1).humanInput.auto = true :=
  ⟨rfl, rfl⟩

-- At time 1 the failure label still sees the state reached after step 0. The next state
-- records the `true` advisory at step 1, not the `false` advisory from step 0.
example : controller.stateAt inputs 1 = (true, true) ∧
    controller.stateAt inputs 2 = (false, false) :=
  ⟨rfl, rfl⟩

example : controller.failureAt inputs 0 = false ∧ controller.failureAt inputs 1 = true ∧
    controller.failureAt inputs 2 = false :=
  ⟨rfl, rfl, rfl⟩

-- The human advances during the inactive step and receives the new advisory on the active step.
-- Feeding the prior advisory or skipping the inactive human transition would emit `false`
-- instead of `true` on the second step. All three states advance even during the override.
example : (controller.withMealyHuman human).runFrom (controller.withMealyHuman human).start
    [(input false, false), (input false, true)] =
      (((false, false), false), [output false, output true]) :=
  rfl

/-- Allow either first output, but accept only if the second advisory is `true` and the second
human output echoes the first advisory. All subsequent outputs are unconstrained. -/
private def historyChoice : HumanBehavior Unit Unit :=
  fun xs ys => (xs 1).auto = true ∧ (ys 1).value () = (xs 0).auto

/-- A stream with first bit `b` and all later bits `false`. -/
private def firstOnly (b : Bool) : ℕ → OutputValuation Unit
  | 0 => output b
  | _ + 1 => output false

-- The same inputs and activity admit both first outputs, including activity on the second,
-- no-request step.
example (b : Bool) : controller.Realizes historyChoice inputs (fun _ => true) (firstOnly b) := by
  unfold Controller.Realizes historyChoice
  exact ⟨firstOnly b, ⟨rfl, rfl⟩, fun _ => rfl⟩

example : firstOnly false ≠ firstOnly true := by
  intro h
  have hbit : false = true :=
    congrArg (fun ys : ℕ → OutputValuation Unit => (ys 0).value ()) h
  cases hbit

-- With the opposite constant input, the second advisory is `false`. The proposed output
-- is exactly the automatic trace, but the human relation admits no response to these inputs.
example : ¬ controller.Realizes historyChoice (fun _ => input true) (fun _ => false)
    (fun n => (controller.stepAt (fun _ => input true) n).automaticOutput) := by
  unfold Controller.Realizes historyChoice
  rintro ⟨_, ⟨h, _⟩, _⟩
  change false = true at h
  cases h

end Cslib.ControlTheory.HumanInTheLoop.Tests
