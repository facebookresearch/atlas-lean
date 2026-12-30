/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.McKayGraph

/-! # The McKay graph has a vertex for the trivial representation -/

open WantedExt.GroupTheory.McKayGraphWanted
open MathlibExt.GroupTheory.UniqueIrreducibleRepresentationsSU2Kourovka16Problem58Wanted
  (IsIrreducibleRep)

-- The trivial homomorphism into `GL_1(ℂ)` is irreducible: every subspace of `ℂ¹` is `0` or `ℂ¹`.
private theorem trivial_isIrreducibleRep (G : Type*) [Group G] :
    IsIrreducibleRep (1 : G →* Matrix.GeneralLinearGroup (Fin 1) ℂ) := by
  have h : IsSimpleOrder (Submodule ℂ (Fin 1 → ℂ)) :=
    is_simple_module_of_finrank_eq_one (Module.finrank_fin_fun ℂ)
  exact ⟨by decide, fun W _ => h.eq_bot_or_eq_top W⟩

-- Non-vacuity: for every finite group and every representation, the McKay graph has a vertex,
-- the class of the trivial representation.
example (G : Type*) [Group G] [Fintype G] (W : Type*) [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] (ρV : Representation ℂ G W) :
    Nonempty (mckayGraph G W ρV).1.quiver.Vertex := by
  obtain ⟨v, -⟩ := (mckayGraph G W ρV).2.2.2.2.1 1 1 (trivial_isIrreducibleRep G)
  exact ⟨v⟩

-- The number of arrows of McKay data counts the arrows of its quiver from `u` to `w`.
example (G : Type*) [Group G] [Fintype G] (W : Type*) [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] {ρV : Representation ℂ G W} (D : McKayData G W ρV)
    (u w : D.quiver.Vertex) :
    arrowCount D u w =
      Fintype.card {a : D.quiver.Arrow // D.quiver.source a = u ∧ D.quiver.target a = w} :=
  rfl
