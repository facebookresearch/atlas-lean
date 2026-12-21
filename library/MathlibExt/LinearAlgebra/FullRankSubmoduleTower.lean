/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Dimension.Basic
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.RingTheory.Ideal.Span
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FreeModule.PID

/-! # Full rank in a tower of submodules over a PID -/

public section

namespace Submodule

/-- Over a principal ideal domain `R`, let `P ≤ N` be submodules of `M`. If `M` and `P`
are both free of rank `n`, then `N` is linearly isomorphic to `R^n`. -/
theorem nonempty_linearEquiv_fin_fun_of_le_of_rank_eq
    {R M : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    [AddCommGroup M] [Module R M] {P N : Submodule R M} [Module.Free R M] [Module.Free R P]
    {n : ℕ} (hPN : P ≤ N) (hM : Module.rank R M = n) (hP : Module.rank R P = n) :
    Nonempty (N ≃ₗ[R] (Fin n → R)) := by
  have : Module.Finite R M := Module.rank_lt_aleph0_iff.mp (by simp [hM])
  have : Module.Finite R P := Module.rank_lt_aleph0_iff.mp (by simp [hP])
  let bM := Module.finBasisOfFinrankEq R M (n := n) (by simp [Module.finrank, hM])
  let bP := Module.finBasisOfFinrankEq R P (n := n) (by simp [Module.finrank, hP])
  obtain ⟨k, ⟨bN⟩⟩ := N.nonempty_basis_of_pid bM
  have hkn : k ≤ n := by simpa using bM.card_le_card_of_submodule N bN
  have hnk : n ≤ k := by simpa using bN.card_le_card_of_le hPN bP
  obtain rfl := le_antisymm hkn hnk
  exact ⟨bN.equivFun⟩

end Submodule
