/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Languages.CensoredParseForkCollisionAssemblies
public meta import CSLibExt.Computability.Languages.CensoredParseForkCollisionAssemblies

import Mathlib.Tactic
open ForkCohort

example : mass (Parse.fork true (Parse.leaf (1/5)) (Parse.leaf (3/10))) = 1/2 := by
  norm_num [mass]
example : assembly () (fun _ => 1/3) (fun _ => 2/3) := by
  refine ⟨.leaf (1/3),.leaf (2/3),?_,?_,?_,?_⟩ <;> norm_num [mass,valid,names]

private def leaf (q : ℚ) : Parse (Fin 4) := .leaf q
private def cherry : Parse (Fin 4) := .fork 3 (leaf (1/8)) (leaf (1/8))
private def side (j : Fin 4) (x : Parse (Fin 4)) := Parse.fork j x (leaf (1/4))
private def parts (i : Fin 4) : ℚ := if i=0 then 1/2 else if i=3 then 1/8 else 1/4

example : valid parts parts (.fork 0 (side 1 cherry) (side 2 (leaf (1/4)))) := by
  norm_num [valid,parts,side,cherry,leaf,mass]
example : valid parts parts (.fork 0 (side 1 (leaf (1/4))) (side 2 cherry)) := by
  norm_num [valid,parts,side,cherry,leaf,mass]
example : splitMass 2 (1/5) (3/10) / (splitMass 2 (1/5) (3/10) + splitMass 2 (1/2) (1/2)) =
    6/31 := by norm_num [splitMass]
