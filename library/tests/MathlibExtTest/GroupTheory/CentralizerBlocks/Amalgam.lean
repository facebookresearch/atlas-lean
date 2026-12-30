/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.CentralizerBlocks.Amalgam

/-!
# Tests for amalgamation
-/

namespace MathlibExt.GroupTheory.CentralizerBlocks.Amalgam

variable {L R : Type} [Group L] [Group R]

-- The case of a trivial base gives the free product.
example (s : System L) (t : System R) :
    System (Product (1 : Unit →* L) (1 : Unit →* R)) :=
  system (fun _ _ _ ↦ Subsingleton.elim _ _) (fun _ _ _ ↦ Subsingleton.elim _ _)
    (by rw [MonoidHom.range_one]; exact malnormal_bot) s t

-- The right image need not be assumed malnormal in its factor.
example (f : L →* R) (h : Function.Injective f) :
    Malnormal (right (MonoidHom.id L) f).range :=
  right_mal (fun _ _ e ↦ e) h (fun g _ _ _ _ ↦ ⟨g, rfl⟩)

example (f : L →* R) (x : L) :
    left (MonoidHom.id L) f x = right (MonoidHom.id L) f (f x) :=
  glue (MonoidHom.id L) f x

end MathlibExt.GroupTheory.CentralizerBlocks.Amalgam
