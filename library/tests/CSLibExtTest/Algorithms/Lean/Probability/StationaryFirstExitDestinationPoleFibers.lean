/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.Probability.StationaryFirstExitDestinationPoleFibers
public meta import CSLibExt.Algorithms.Lean.Probability.StationaryFirstExitDestinationPoleFibers

import Mathlib.Tactic

open ExitDeck

example : intensity (fun i : Fin 2 => (i.val : ℚ) / 2) (fun _ (_ : Unit) => 2) () 1 = 1 :=
  by norm_num [intensity,Fin.sum_univ_two]
example : ¬ realizes (fun _ : Unit => ()) (fun _ => ()) (fun _ => ()) := by
  intro fit
  obtain ⟨f, changes⟩ := fit ()
  exact changes ⟨(), rfl⟩ rfl
