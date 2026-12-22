/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.Modal.SuccessorPathFrames
import Mathlib.Tactic

namespace SuccessorPathFramesTest

open Cslib.Modal

/-- The model on a single world with no edges. -/
private def singleton : KripkeModel Unit Unit := ⟨⟨()⟩, fun _ _ => False, fun _ _ => True⟩

/-- The three-world path `0 → 1 → 2`. -/
private def path3 : KripkeModel (Fin 3) Unit :=
  ⟨⟨0⟩, fun i j => i.val + 1 = j.val, fun _ _ => True⟩

/-- The model on a single reflexive world. -/
private def loop : KripkeModel Unit Unit := ⟨⟨()⟩, fun _ _ => True, fun _ _ => True⟩

-- `k = 0`: the singleton frame is in the class.
example : singleton ∈ successorPathFrames Unit Unit :=
  ⟨0, ⟨{ toFun := fun _ => 0
         invFun := fun _ => ()
         left_inv := fun _ => rfl
         right_inv := fun _ => Subsingleton.elim (α := Fin 1) _ _
         map_rel_iff' := by intro a b; simp [singleton] }⟩⟩

-- `k = 2`: the three-world path is in the class.
example : path3 ∈ successorPathFrames (Fin 3) Unit := ⟨2, ⟨RelIso.refl _⟩⟩

-- A reflexive world is not: immediate successor has no loops.
example : loop ∉ successorPathFrames Unit Unit := by
  rintro ⟨k, ⟨f⟩⟩
  have h : (f ()).val + 1 = (f ()).val := (f.map_rel_iff (a := ()) (b := ())).mpr trivial
  omega

end SuccessorPathFramesTest
