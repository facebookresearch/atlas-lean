/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.MatrixCodeRankMoments
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.FinCases

namespace Matrix.RankMomentTests

open Finset Submodule MathlibExt

private abbrev K := ZMod 2
private theorem field_card : Nat.card K = 2 := by simp

private abbrev M := Matrix (Fin 2) (Fin 2) K
private abbrev line : Submodule K M := K ∙ (1 : M)

private noncomputable def e : K ≃ₗ[K] line := LinearEquiv.toSpanNonzeroSingleton K M 1 one_ne_zero

-- The binary scalar line has weights 0 and 2. Its first moment is 3, not its cardinality 2.
open scoped Classical in
private theorem line_moment : ∑ A : line, gaussBinom 2 (2 - A.val.rank) 1 = 3 := by
  classical
  rw [← Equiv.sum_comp e.toEquiv]
  have hu : (univ : Finset K) = {0, 1} := by decide
  rw [hu, sum_insert (by decide : (0 : K) ∉ ({1} : Finset K)), sum_singleton]
  simp [e, LinearEquiv.toSpanNonzeroSingleton_apply, gaussBinom]

-- The dual line constraint is trace zero; the theorem recovers its distinct moment 6.
open scoped Classical in
example : ∑ B : rankCodeDual line, gaussBinom 2 (2 - B.val.rank) 1 = 6 := by
  classical
  have hm := rankCode_binomialMoment_duality line 1 (by decide)
  have hc : Nat.card line = 2 := (Nat.card_congr e.symm.toEquiv).trans (by simp)
  simp only [field_card, hc, Nat.reduceSub, line_moment] at hm; omega

-- At k=0 the dual sum detects just the zero matrix.
open scoped Classical in
example : ∑ B : rankCodeDual line, gaussBinom 2 (2 - B.val.rank) 2 = 1 := by
  classical
  have h := rankCode_binomialMoment_duality line 0 (by decide)
  have hc : Nat.card line = 2 := (Nat.card_congr e.symm.toEquiv).trans (by simp)
  simp only [field_card, Nat.mul_zero, pow_zero, one_mul, gaussBinom_zero_right, sum_const,
    card_univ, smul_eq_mul, mul_one, ← Nat.card_eq_fintype_card, hc, Nat.sub_zero] at h
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h.symm

private theorem dual_full (B : M) (h : B ∈ rankCodeDual (⊤ : Submodule K M)) : B = 0 := by
  ext i j
  have ht := (mem_rankCodeDual_iff _ B).mp h (Matrix.single i j 1) trivial
  simpa [Matrix.single, ite_mul, ite_and] using ht

-- The full binary 2×2 space has 16 elements; its first Gaussian moment is 12.
open scoped Classical in
example : ∑ A : (⊤ : Submodule K M), gaussBinom 2 (2 - A.val.rank) 1 = 12 := by
  classical
  have h := rankCode_binomialMoment_of_dual_rank_gt (⊤ : Submodule K M) 1 (by decide)
    (fun B hB hn => False.elim (hn (dual_full B hB)))
  have hc : Nat.card (⊤ : Submodule K M) = 16 := by
    rw [Nat.card_congr (Submodule.topEquiv (R := K) (M := M)).toEquiv]
    change Nat.card (Fin 2 → Fin 2 → K) = 16; simp
  have hg : gaussBinom (2 : ℕ) 2 1 = 3 := by decide
  simp only [field_card, hc, hg, Nat.reducePow, Nat.reduceMul] at h
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4) h

-- At k=n only zero in the kernel-counting sum contributes, including for the zero code.
open scoped Classical in
example : Nat.card (rankCodeDual (⊥ : Submodule K M)) = 16 := by
  classical
  have h := rankCode_binomialMoment_duality (⊥ : Submodule K M) 2 (by decide)
  have hz (A : (⊥ : Submodule K M)) : A.val = 0 := A.property
  simp [hz] at h; simpa using h.symm

end Matrix.RankMomentTests
