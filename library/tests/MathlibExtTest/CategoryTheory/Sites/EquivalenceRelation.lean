/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.CategoryTheory.Sites.EquivalenceRelation

open CategoryTheory CategoryTheory.Limits

universe w

variable {C : Type*} [Category* C] (J : GrothendieckTopology C) [HasSheafify J (Type w)]
  {R X : Sheaf J (Type w)} (f g : R ⟶ X) (e : EquivalenceRelation f g)

-- No extra monicity instance on the map to the product is needed.
example : IsKernelPair (coequalizer.π f g) f g := Sheaf.isKernelPair_coequalizer_π J f g e

-- The kernel pair recovers a unique arrow to the original relation, with the specified legs.
example {T : Sheaf J (Type w)} (a b : T ⟶ X)
    (hab : a ≫ coequalizer.π f g = b ≫ coequalizer.π f g) :
    ∃! t : T ⟶ R, t ≫ f = a ∧ t ≫ g = b := by
  let h := Sheaf.isKernelPair_coequalizer_π J f g e
  refine ⟨h.lift a b hab, ⟨h.lift_fst a b hab, h.lift_snd a b hab⟩, ?_⟩
  rintro t ⟨ht₁, ht₂⟩
  exact e.right_cancellation _ _ (ht₁.trans (h.lift_fst a b hab).symm)
    (ht₂.trans (h.lift_snd a b hab).symm)
