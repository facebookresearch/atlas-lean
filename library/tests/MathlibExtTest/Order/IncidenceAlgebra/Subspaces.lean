/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Order.IncidenceAlgebra.Subspaces
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.SetLike.Fintype
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.RingTheory.Finiteness.Cardinality

open IncidenceAlgebra MathlibExt.Order.IncidenceAlgebra.Subspaces Module
open scoped Classical

namespace MathlibExtTest.Order.IncidenceAlgebra.Subspaces

-- The order data can be supplied from just the field and dimension hypotheses.
noncomputable local instance subspaceOrder {F V : Type*} [Field F] [Finite F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] : LocallyFiniteOrder (Submodule F V) := by
  have : Finite V := Module.finite_of_finite F
  exact LocallyFiniteOrder.ofFiniteIcc fun _ _ ↦ Set.toFinite _

example {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (U : Submodule F V) : mu ℤ U U = 1 := by
  rw [mu_submodule le_rfl]
  simp

-- The whole binary three-space and the interval above any of its lines.
example : mu ℤ (⊥ : Submodule (ZMod 2) (Fin 3 → ZMod 2)) ⊤ = -8 := by
  rw [mu_submodule bot_le]
  simp [finrank_fintype_fun_eq_card]

example (U : Submodule (ZMod 2) (Fin 3 → ZMod 2)) (h : finrank (ZMod 2) U = 1) :
    mu ℤ U ⊤ = 2 := by
  rw [mu_submodule le_top]
  simp [h, finrank_fintype_fun_eq_card]

end MathlibExtTest.Order.IncidenceAlgebra.Subspaces
