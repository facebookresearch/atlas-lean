/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Eigenspace.LocallyFinite
import Mathlib.Algebra.Polynomial.Derivative

open Module Submodule

namespace MathlibExtTest.LinearAlgebra.Eigenspace.LocallyFinite

variable {K V : Type*} [Field K] [IsAlgClosed K] [AddCommGroup V] [Module K V]

-- The pointwise form does not require the whole space, or an entire eigenspace, to be finite.
example (T : End K V) (x : V) : FiniteDimensional K (span K (Set.range fun n : ℕ ↦ (T ^ n) x)) ↔
    x ∈ ⨆ a : K, T.maxGenEigenspace a := by
  rw [← T.mem_locallyFiniteSubmodule, T.locallyFiniteSubmodule_eq_iSup_maxGenEigenspace]

-- Axler's exercise: without eigenvalues there is no nonzero finite-dimensional invariant space.
example (T : End K V) (h : ∀ a, ¬ T.HasEigenvalue a) (U : Submodule K V)
    (hU : U ∈ T.invtSubmodule) [FiniteDimensional K U] : U = ⊥ := by
  have hbot : T.locallyFiniteSubmodule = ⊥ := by
    rw [T.locallyFiniteSubmodule_eq_iSup_maxGenEigenspace, iSup_eq_bot]
    intro a
    by_contra hn
    exact h a ((show T.HasUnifEigenvalue a ⊤ from hn).lt zero_lt_one)
  apply le_antisymm _ bot_le
  intro x hx
  rw [← hbot, T.mem_locallyFiniteSubmodule]
  apply finiteDimensional_of_le (S₂ := U)
  apply span_le.mpr
  rintro _ ⟨n, rfl⟩
  change (T ^ n) x ∈ U
  induction n with
  | zero => simpa using hx
  | succ n ih => rw [pow_succ', mul_apply_eq_comp]; exact hU ih

-- Differentiation is locally finite on the entire polynomial ring, even though the ring is
-- infinite-dimensional: the order of derivative needed to kill p can depend on p.
example : End.locallyFiniteSubmodule (Polynomial.derivative (R := K)) = ⊤ := by
  let D : End K (Polynomial K) := Polynomial.derivative
  rw [End.locallyFiniteSubmodule_eq_iSup_maxGenEigenspace]
  apply eq_top_iff'.mpr
  intro p
  apply (le_iSup D.maxGenEigenspace 0 : _ ≤ _)
  apply (D.mem_maxGenEigenspace 0 p).mpr
  refine ⟨p.natDegree + 1, ?_⟩
  simp only [zero_smul, sub_zero, pow_apply_eq_iterate]
  exact Polynomial.iterate_derivative_eq_zero (Nat.lt_succ_self _)

end MathlibExtTest.LinearAlgebra.Eigenspace.LocallyFinite
