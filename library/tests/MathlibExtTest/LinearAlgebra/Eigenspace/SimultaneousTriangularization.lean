/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.Complex.Polynomial.Basic
import MathlibExt.LinearAlgebra.Eigenspace.SimultaneousTriangularization

open Module

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

-- A set of commuting operators, with no finiteness assumption on the set.
example (s : Set (End ℂ V)) (hs : s.Pairwise Commute) :
    ∃ b : Basis (Fin (finrank ℂ V)) ℂ V,
      ∀ T ∈ s, (LinearMap.toMatrix b b T).IsUpperTriangular := by
  have hc (S T : s) : Commute S.val T.val := by
    by_cases h : S.val = T.val
    · rw [h]
    · exact hs S.property T.property h
  obtain ⟨b, hb⟩ := End.exists_basis_forall_isUpperTriangular_of_commute Subtype.val hc
  exact ⟨b, fun T hT ↦ hb ⟨T, hT⟩⟩

-- Read an entry below the diagonal in both matrices in the *same* basis.
example {S T : End ℂ V} (h : Commute S T) :
    ∃ b : Basis (Fin (finrank ℂ V)) ℂ V, ∀ i j, j < i →
      LinearMap.toMatrix b b S i j = 0 ∧ LinearMap.toMatrix b b T i j = 0 := by
  obtain ⟨b, hS, hT⟩ := h.exists_basis_isUpperTriangular
  exact ⟨b, fun _ _ hij ↦ ⟨hS hij, hT hij⟩⟩

-- Dimension zero gives the empty ordered basis, even for an infinite family.
example (T : ℕ → End ℂ (Fin 0 → ℂ)) (hT : ∀ i j, Commute (T i) (T j)) :
    ∃ b : Basis (Fin 0) ℂ (Fin 0 → ℂ), ∀ i, (LinearMap.toMatrix b b (T i)).IsUpperTriangular := by
  let P (n : ℕ) := ∃ b : Basis (Fin n) ℂ (Fin 0 → ℂ),
    ∀ i, (LinearMap.toMatrix b b (T i)).IsUpperTriangular
  have h : P (finrank ℂ (Fin 0 → ℂ)) := End.exists_basis_forall_isUpperTriangular_of_commute T hT
  exact (congrArg P (Module.finrank_fin_fun ℂ (n := 0))).mp h
