/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.PegInflation

/-! # Signed entries and dots in a peg inflation -/

open ReversalPattern

private def increasingPair (s : SignType) : Peg := ⟨2, Equiv.refl _, fun _ => s⟩
private def positive : Peg := ⟨1, Equiv.refl _, fun _ => 1⟩

-- Dots may inflate a positive block. Negative entries in the same positions cannot.
private theorem dotPairGrid : PegGrid positive (increasingPair 0) (fun _ => (0 : Fin 1)) := by
  unfold PegGrid positive increasingPair
  decide

example : ¬ PegGrid positive (increasingPair (-1)) (fun _ => (0 : Fin 1)) := by
  unfold PegGrid positive increasingPair
  decide

-- Cutting between the dots sends the first to the left copy and the second to the right copy.
example : PegGrid (PegInflation.splitPeg positive (0 : Fin 1)) (increasingPair 0) id := by
  let j := (0 : Fin 1)
  let f (i : Fin 2) := (if 1 ≤ i.val then j.castSucc else j.succ).succAbove 0
  have hf : f = id := by dsimp only [f, j]; decide
  have hg : PegGrid (PegInflation.splitPeg positive j) (increasingPair 0) f :=
    (PegInflation.split_grid dotPairGrid (by decide) (by decide) 1 (by decide)).1
  exact hf ▸ hg
