/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.BraidGroupFourAutFreeGroupTwo

open MathlibExt.GroupTheory.BraidGroupFourAutFreeGroupTwoKourovka17Problem14Wanted

-- Every action by automorphisms has a nonidentity braid fixing both free generators.
example (f : BraidGroupFour →* MulAut (FreeGroup (Fin 2))) :
    ∃ w : BraidGroupFour, w ≠ 1 ∧ ∀ i : Fin 2, f w (FreeGroup.of i) = FreeGroup.of i := by
  have hk : f.ker ≠ ⊥ := fun e =>
    braidGroupFourEmbedsInAutFreeGroupTwo_refuted ⟨f, (MonoidHom.ker_eq_bot_iff f).mp e⟩
  obtain ⟨w, hw⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hk
  refine ⟨w, fun h => hw (Subtype.ext h), fun i => ?_⟩
  rw [MonoidHom.mem_ker.mp w.property]
  rfl
