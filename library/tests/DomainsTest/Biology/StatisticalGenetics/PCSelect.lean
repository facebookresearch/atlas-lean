/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.StatisticalGenetics.PCSelect

/-! # Tests for PC-Select -/

-- With no components the identity is an error contrast of the empty design; a PC-Select fit has
-- the relationship matrix of the selected SNPs; and the fitted variance components also maximize
-- the restricted log-likelihood of the genotypes and phenotypes projected off the components.

namespace DomainsTest.Biology.StatisticalGenetics.PCSelect

open Matrix WithLp
open Domains.Biology.StatisticalGenetics.PCSelect
open MathlibExt.Biology.StatisticalGenetics
open MathlibExt.Biology.StatisticalGenetics.Eigenstrat (axes normalizedGenotype topAxesSpan)
open MathlibExt.Biology.StatisticalGenetics.GREMLREML (gremlCov)
open MathlibExt.Probability.Statistics.LinearModel (IsErrorContrast remlLogLik)

variable {N M s : ℕ}

/-- With no components the design has no columns, and the identity is an error contrast. -/
example (C : Matrix (Fin N) (Fin M) ℝ) :
    IsErrorContrast (Matrix.of fun a (i : {i : Fin N // i.val < 0}) => axes C i.1 a)
      (1 : Matrix (Fin N) (Fin N) ℝ) where
  mul_eq_zero := by
    ext a i
    exact absurd i.2 (Nat.not_lt_zero _)
  isUnit_mul_transpose := by simp
  card_add_card := by simp

/-- A PC-Select fit uses the relationship matrix of the selected SNPs. -/
example (C : Matrix (Fin N) (Fin M) ℝ) (k : ℕ) (sel : Fin s → Fin M)
    (B : Matrix (Fin N) (Fin N) ℝ) (y : Fin N → ℝ) (L : BOLTLMM.Model N)
    (h : IsPCSelectFit C k sel B y L) :
    L.K = Matrix.of (GREML.grm ((normalizedGenotype C).submatrix id sel)) :=
  ((isPCSelectFit_iff C k sel B y L).mp h).1

/-- The fitted variance components also maximize the restricted log-likelihood of the projected
phenotypes under the relationship matrix of the projected genotypes. -/
example (C : Matrix (Fin N) (Fin M) ℝ) (k : ℕ) (sel : Fin s → Fin M)
    (B : Matrix (Fin N) (Fin N) ℝ) (y : Fin N → ℝ) (L : BOLTLMM.Model N)
    (h : IsPCSelectFit C k sel B y L) :
    IsMaxOn (fun θ => remlLogLik B (gremlCov (Matrix.of (GREML.grm
        (Matrix.of fun a j => (topAxesSpan C k)ᗮ.starProjection
          (toLp 2 fun b => (normalizedGenotype C).submatrix id sel b j) a))) θ)
        (ofLp ((topAxesSpan C k)ᗮ.starProjection (toLp 2 y))))
      {θ | 0 ≤ θ.1 ∧ 0 < θ.2} (L.σg2, L.σe2) := by
  obtain ⟨hK, hB, hmax⟩ := (isPCSelectFit_iff C k sel B y L).mp h
  have heq : ∀ θ, remlLogLik B (gremlCov L.K θ) y = remlLogLik B (gremlCov (Matrix.of (GREML.grm
      (Matrix.of fun a j => (topAxesSpan C k)ᗮ.starProjection
        (toLp 2 fun b => (normalizedGenotype C).submatrix id sel b j) a))) θ)
      (ofLp ((topAxesSpan C k)ᗮ.starProjection (toLp 2 y))) := fun θ => by
    rw [hK]
    exact (reml_starProjection_orthogonal C k sel hB.mul_eq_zero θ y).1
  intro θ hθ
  simpa only [Set.mem_ofPred_eq, heq] using hmax hθ

end DomainsTest.Biology.StatisticalGenetics.PCSelect
