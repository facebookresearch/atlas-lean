/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.Fintype.Card
import MathlibExt.Order.SemimodularAndIdealLattices

/-!
# Tests for semimodularity and order ideals

The finite case needs no explicit chain conditions. For the infinite chain of natural numbers,
the distributive law applies to all ideals, including the nonprincipal ideal of the whole chain.
-/

open Order

example (L : Type*) [Lattice L] [Finite L] [IsUpperModularLattice L]
    [IsLowerModularLattice L] : IsModularLattice (Ideal L) :=
  (Ideal.distributive_and_modular_iff L).2.mpr
    ((isModularLattice_iff_upper_and_lower L).mpr ⟨inferInstance, inferInstance⟩)

example (I J K : Ideal ℕ) : I ⊓ (J ⊔ K) = I ⊓ J ⊔ I ⊓ K :=
  (Ideal.distributive_and_modular_iff ℕ).1.mpr inf_sup_left I J K
