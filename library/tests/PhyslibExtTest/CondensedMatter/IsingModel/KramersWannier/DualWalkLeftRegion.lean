/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib
public import PhyslibExt.CondensedMatter.IsingModel.KramersWannier.DualWalkLeftRegion

/-!
# Tests for `PhyslibExt.CondensedMatter.IsingModel.KramersWannier.DualWalkLeftRegion`

* `dualWalkBoundsRegion_iff_closedDualWalkParity` on the one-vertex graph `Fin 1`.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.KramersWannier.DualWalkLeftRegion

open _root_.StatMech _root_.StatMech.Ising

-- Region boundary ↔ cycle parity on the one-vertex graph.
example : DualWalkBoundsRegion (⊥ : SimpleGraph (Fin 1)) ⊥ (Equiv.refl _) ↔
    ClosedDualWalkParity (⊥ : SimpleGraph (Fin 1)) ⊥ (Equiv.refl _) :=
  dualWalkBoundsRegion_iff_closedDualWalkParity
    (fun u v => by rw [Subsingleton.elim u v]) (Equiv.refl _) (by simp)

end PhyslibExtTest.CondensedMatter.IsingModel.KramersWannier.DualWalkLeftRegion
