/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.FreeGroup.FixedInertia.StableImage
import Mathlib.GroupTheory.FreeGroup.Reduce

namespace FreeGroup.FixedInertia.Tests

-- The identity forces the whole group, including in rank zero.
example : SmallDefect (fun i : Empty => FreeGroup.of i) := by
  let a := FreeGroupBasis.ofFreeGroup Empty
  obtain ⟨H, _, h, _, hs⟩ := stable_image a (MonoidHom.id _)
  have he : H = ⊤ := top_unique fun x _ => h x rfl
  subst H
  exact hs (a.map Subgroup.topEquiv.symm) (Function.Embedding.refl Empty)

-- A projection fixes the first generator and kills the second. The automorphism
-- clause excludes the latter from the subgroup on which the defect bound holds.
example : ∃ H : Subgroup (FreeGroup Bool), FreeGroup.of true ∈ H ∧ FreeGroup.of false ∉ H ∧
    ∀ {K : Type} (b : FreeGroupBasis K H) (j : K),
      SmallDefect (fun _ : Unit => (b j).val) := by
  let f := FreeGroup.lift fun i : Bool => if i then FreeGroup.of true else 1
  obtain ⟨H, σ, h, hσ, hs⟩ := stable_image (FreeGroupBasis.ofFreeGroup Bool) f
  refine ⟨H, h _ (by simp [f]), ?_, fun b j => hs b
    ⟨fun _ => j, fun _ _ _ => Subsingleton.elim _ _⟩⟩
  intro hx
  let x : H := ⟨FreeGroup.of false, hx⟩
  have he : σ x = σ 1 := by
    apply Subtype.ext
    rw [hσ, hσ]
    simp [x, f]
  exact FreeGroup.of_ne_one false (congrArg Subtype.val (σ.injective he))

end FreeGroup.FixedInertia.Tests
