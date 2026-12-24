/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Automata.PermutationLetterSubstockRectangleBarriers
public meta import CSLibExt.Computability.Automata.PermutationLetterSubstockRectangleBarriers

import Mathlib.Tactic

open Finset LetterStock

example : Layers (fun e : Fin 2 => e) (fun e => e) univ 1 :=
  .step id (Equiv.refl _) (fun _ => mem_univ _) (fun _ => rfl) (fun _ => rfl) (.zero _)
example : ¬ Layers (fun e : Fin 2 => e) (fun _ => (0 : Fin 2)) univ 1 := by
  intro l
  cases l with
  | step f p _ _ dest _ =>
    obtain ⟨i,hi⟩ := p.surjective 1
    have v := dest i
    rw [hi] at v
    contradiction
