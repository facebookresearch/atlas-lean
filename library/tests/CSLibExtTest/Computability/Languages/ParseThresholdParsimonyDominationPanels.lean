/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Languages.ParseThresholdParsimonyDominationPanels
public meta import CSLibExt.Computability.Languages.ParseThresholdParsimonyDominationPanels

import Mathlib.Tactic
open ParsePanels Finset

private def leaves : Fin 3 → Option (Fin 3) := some
private def hub (_ : Fin 3) : Option (Fin 3) := none
example : load hub leaves (fun _ => 1) ({some 0} : Finset (Option (Fin 3))) = 1 := by
  norm_num [load,hub,leaves,Fin.sum_univ_succ]
example : load hub leaves (fun _ => 1) ({none,some 0} : Finset (Option (Fin 3))) = 2 := by
  norm_num [load,hub,leaves,Fin.sum_univ_succ]

-- Branch loads of the star: the center placed at the root, or at the leaf `0`.
private def atRoot : Option (Fin 3) → Finset (Fin 3)
  | none => univ
  | some i => {i}
private def atLeaf : Option (Fin 3) → Finset (Fin 3)
  | none => {0}
  | some i => {i}
#guard branch hub leaves (fun _ => (1 : ℚ)) atRoot {0} == 1
#guard branch hub leaves (fun _ => (1 : ℚ)) atLeaf {0} == 2
