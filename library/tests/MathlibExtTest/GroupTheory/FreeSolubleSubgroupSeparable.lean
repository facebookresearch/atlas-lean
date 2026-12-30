/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.FreeSolubleSubgroupSeparable

/-!
# The counterexample to Kourovka 2.19 in finite images

No homomorphism to a finite group separates the witness from the finitely generated subgroup:
the preimage of its image is a finite-index overgroup.
-/

open MathlibExt.GroupTheory.FreeSolubleNormalClosureConjugacyKourovka1Problem89Wanted
  (FreeSolubleGroup)
open MathlibExt.GroupTheory.FreeSolubleSubgroupSeparableKourovka2Problem19Wanted

example : ∃ r l : ℕ, ∃ H : Subgroup (FreeSolubleGroup r l), H.FG ∧ ∃ g ∉ H,
    ∀ (Q : Type) [Group Q] [Finite Q] (f : FreeSolubleGroup r l →* Q), f g ∈ H.map f := by
  classical
  have h := freeSolubleFGSubgroupsSeparable_refuted
  unfold freeSolubleFGSubgroupsSeparable IsFinitelySeparable at h
  push Not at h
  obtain ⟨r, l, H, hH, g, hg, hK⟩ := h
  refine ⟨r, l, H, hH, g, hg, ?_⟩
  intro Q _ _ f
  exact hK ((H.map f).comap f) (Subgroup.le_comap_map _ _) inferInstance
