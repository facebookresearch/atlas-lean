/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.PortCycleLift
public meta import MathlibExt.GraphTheory.PortCycleLift

open PortCycle Relation
private def degree (v : Bool) := if v then 0 else 2
private def link (x y : Port degree) := x = ⟨false,2⟩ ∧ y = ⟨true,0⟩
example : ReflTransGen (Step link) ⟨false,0⟩ ⟨true,0⟩ := by
  apply (reach_iff link _ _).2
  exact ReflTransGen.single ⟨2,0,rfl,rfl⟩
example : ReflTransGen (Step link) ⟨false,1⟩ ⟨false,0⟩ := (reach_iff link _ _).2 .refl
#guard (finRotate 3 (2 : Fin 3)).val == 0
