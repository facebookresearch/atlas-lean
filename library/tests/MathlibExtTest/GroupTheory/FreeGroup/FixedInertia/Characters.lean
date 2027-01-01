/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.FreeGroup.FixedInertia.Characters

namespace FreeGroup.FixedInertia.Tests

-- A pair of generators admits arbitrary character values in characteristic two.
example : SmallDefect (FreeGroup.of : Bool → FreeGroup Bool) := by
  let a := FreeGroupBasis.ofFreeGroup Bool
  apply smallDefect_of_characters (p := 2) a
  intro v
  exact exists_crossed a (Representation.trivial (ZMod 2) _ (ZMod 2)) v

-- The determinant argument also applies to the empty family.
example : SmallDefect (fun x : Empty => (x.elim : FreeGroup Unit)) := by
  apply smallDefect_of_characters (p := 3) (.ofFreeGroup Unit)
  intro v
  exact ⟨0, by simp, fun i => i.elim⟩

end FreeGroup.FixedInertia.Tests
