/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.FreeGroupEndomorphismsDeterminedByTwoElementsKourovka13Problem66

namespace MathlibExt.GroupTheory.EndomorphismsDeterminedByTwoElementsKourovka13Problem66Wanted

-- The same pair works for all eligible endomorphisms, not just automorphisms.
example (n : ℕ) : ∃ g h : FreeGroup (Fin n), ∀ φ ψ : FreeGroup (Fin n) →* FreeGroup (Fin n),
    ¬ IsCyclic φ.range → ¬ IsCyclic ψ.range → φ g = ψ g → φ h = ψ h → φ = ψ :=
  freeGroupEndomorphismsDeterminedByTwoElements_holds n

-- The statement includes the trivial free group.
example : DeterminedByTwoElements (FreeGroup (Fin 0)) :=
  freeGroupEndomorphismsDeterminedByTwoElements_holds 0

end MathlibExt.GroupTheory.EndomorphismsDeterminedByTwoElementsKourovka13Problem66Wanted
