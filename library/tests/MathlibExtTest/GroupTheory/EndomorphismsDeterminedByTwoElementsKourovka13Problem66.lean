/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Group.PUnit
import MathlibExt.GroupTheory.EndomorphismsDeterminedByTwoElementsKourovka13Problem66

namespace MathlibExt.GroupTheory.EndomorphismsDeterminedByTwoElementsKourovka13Problem66Wanted

/-- The refutation rules out two elements determining the endomorphisms with non-cyclic
images at every finite rank. -/
example (hall : ∀ n : ℕ, DeterminedByTwoElements (FreeMetabelianGroup n)) : False :=
  freeMetabelianEndomorphismsDeterminedByTwoElements_refuted hall

/-- The refutation says that some finite rank fails to have two determining elements. -/
example : ∃ n : ℕ, ¬ DeterminedByTwoElements (FreeMetabelianGroup n) :=
  not_forall.mp freeMetabelianEndomorphismsDeterminedByTwoElements_refuted

/-- In the trivial group any two endomorphisms are equal, so any two elements determine the
endomorphisms with non-cyclic images. -/
example : DeterminedByTwoElements Unit :=
  ⟨1, 1, fun _ _ _ _ _ _ => MonoidHom.ext fun _ => Subsingleton.elim _ _⟩

end MathlibExt.GroupTheory.EndomorphismsDeterminedByTwoElementsKourovka13Problem66Wanted
