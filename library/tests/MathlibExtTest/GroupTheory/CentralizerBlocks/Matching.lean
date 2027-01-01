/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.CentralizerBlocks.Matching

/-!
# Tests for matched generators
-/

namespace MathlibExt.GroupTheory.CentralizerBlocks.Matching

variable {H : Type} [Group H] (A : Subgroup H) (x y : H)

-- The second coordinate determines the first even for coincident marked elements.
example {u v : H} {k : Target A} (hu : (u, k) ∈ paired A x x)
    (hv : (v, k) ∈ paired A x x) : u = v := by
  have h := snd_inj A x x (a₁ := ⟨_, hu⟩) (a₂ := ⟨_, hv⟩) rfl
  exact congrArg (fun a ↦ a.val.1) h

example : (paired A x y).map (MonoidHom.fst _ _) = words A.subtype x y :=
  map_words (MonoidHom.fst H (Target A)) (A.subtype.prod (embed A))
    (x, b A) (y, t A * b A * (t A)⁻¹)

end MathlibExt.GroupTheory.CentralizerBlocks.Matching
