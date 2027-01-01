/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Automata.SampleTrieStateIdentifications
public meta import CSLibExt.Computability.Automata.SampleTrieStateIdentifications

open TrieFit
private def P : Finset (List Bool) := {[],[true],[false]}
example : ¬Compatible P {[true]} {[false]} (fun _ => ()) := by
  intro h; exact h.2 [true] (by simp) [false] (by simp) rfl
example : Compatible P {[true]} {[false]} (fun w => w.head?.getD false) := by
  constructor
  · intro u um v vm a ua va eq; simp [P] at um vm ua va; grind
  · simp
private def unaryP : Finset (List Unit) := {[],[()],[(),()]}
private def late (w : List Unit) := decide (2≤w.length)
example : ¬Compatible unaryP ∅ ∅ late := by
  intro h; have eq := h.1 [] (by decide) [()] (by decide) () (by decide) (by decide) rfl
  exact (by decide : late [()]≠late [(),()]) eq
