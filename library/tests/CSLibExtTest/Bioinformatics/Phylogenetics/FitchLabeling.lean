/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Bioinformatics.Phylogenetics.FitchLabeling
meta import CSLibExt.Bioinformatics.Phylogenetics.FitchLabeling

/-!
# Tests for Fitch's top-down labeling
-/

namespace CSLibExtTest.Bioinformatics.Phylogenetics.FitchLabeling

open Cslib.Bioinformatics.Phylogenetics FelsensteinPruning Tree Parsimony

private def preferFalse :
    {choose : Finset Bool → Bool // ∀ A : Finset Bool, A.Nonempty → choose A ∈ A} :=
  ⟨fun A => if false ∈ A then false else true, by
    intro A hA
    by_cases hf : false ∈ A
    · simp [hf]
    · obtain ⟨b, hb⟩ := hA
      cases b
      · exact (hf hb).elim
      · simpa [hf] using hb⟩

private def edge : Bool → Bool → Unit := fun _ _ => ()

private def tree : Tree Bool Bool Unit :=
  node edge (node edge (leaf false) edge (leaf true)) edge (leaf true)

example : fitchLabeling id preferFalse (leaf true : Tree Bool Bool Unit) false = PUnit.unit := rfl

-- The root set is `{true}`. The left child inherits `true` despite the tie-breaker's preference.
#guard (fitchLabeling id preferFalse tree).1.1 = true
#guard (fitchLabeling id preferFalse tree).1.2.1.1 = false

-- With a supplied root state of `false`, only the left child inherits it.
#guard (fitchLabeling id preferFalse tree false).1.1 = false
#guard (fitchLabeling id preferFalse tree false).2.1 = true
#guard (fitchLabeling id preferFalse tree false).1.2.2.1 = true

end CSLibExtTest.Bioinformatics.Phylogenetics.FitchLabeling
