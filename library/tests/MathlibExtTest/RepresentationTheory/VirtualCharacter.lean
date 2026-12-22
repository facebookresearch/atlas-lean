/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RepresentationTheory.VirtualCharacter

/-!
# Tests for virtual characters
-/

open BurnsidePaqb WantedExt.RepresentationTheory.VirtualRepresentationWanted

variable (G : Type) [Group G] [Fintype G]

example (a : Irr G → ℤ) (g h : G) :
    (virtualCharacter G a).val (h * g * h⁻¹) = (virtualCharacter G a).val g :=
  (virtualCharacter G a).property.1 g h

example (g : G) : (virtualCharacter G 0).val g = 0 := by
  rw [(virtualCharacter G 0).property.2]
  simp

-- The negative of the trivial representation has constant character -1.
open scoped Classical in
example (g : G) :
    (virtualCharacter G (fun c => if c = Irr.triv G then -1 else 0)).val g = -1 := by
  rw [(virtualCharacter G _).property.2]
  simp [Irr.charFun_triv]

#print axioms WantedExt.RepresentationTheory.VirtualRepresentationWanted.virtualCharacter
