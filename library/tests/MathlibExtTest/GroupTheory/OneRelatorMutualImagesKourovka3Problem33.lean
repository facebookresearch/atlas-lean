/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.OneRelatorMutualImagesKourovka3Problem33

open MathlibExt.GroupTheory.OneRelatorMutualImagesKourovka3Problem33Wanted

-- The refutation gives two presentations with surjections in both directions and no isomorphism.
example : ∃ (m n : ℕ) (r : FreeGroup (Fin m)) (s : FreeGroup (Fin n)),
    (∃ f : PresentedGroup {r} →* PresentedGroup {s}, Function.Surjective f) ∧
    (∃ g : PresentedGroup {s} →* PresentedGroup {r}, Function.Surjective g) ∧
    IsEmpty (PresentedGroup {r} ≃* PresentedGroup {s}) := by
  by_contra! h
  exact oneRelatorMutualImagesIsomorphic_refuted fun m n r s hf hg ↦ h m n r s hf hg

-- Corollary: some one-relator group is not Hopfian.
example : ∃ (n : ℕ) (r : FreeGroup (Fin n)) (f : PresentedGroup {r} →* PresentedGroup {r}),
    Function.Surjective f ∧ ¬ Function.Injective f := by
  by_contra! h
  refine oneRelatorMutualImagesIsomorphic_refuted fun m _ r _ ⟨f, hf⟩ ⟨g, hg⟩ ↦ ?_
  have hi : Function.Injective (g.comp f) := h m r (g.comp f) (hg.comp hf)
  exact ⟨MulEquiv.ofBijective f ⟨Function.Injective.of_comp hi, hf⟩⟩
