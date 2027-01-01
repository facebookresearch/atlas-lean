/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.FunctionFieldMultiplicityOmegaMultNoNormalOrderHFree
import Mathlib.Algebra.Field.ZMod

/-! # Tests for the absence of normal order on h-free polynomials -/

open MetaMathlibExt Polynomial

section

variable {F : Type*} [Field F]

-- The degree-zero slice consists of the unit, which is h-free even at h = 1.
example [Fintype F] [DecidableEq F] : ∀ f ∈ fixedDegreeMonic F 0, f ∈ hFree F 1 := by
  simp [fixedDegreeMonic_zero, one_mem_hFree F 1 zero_lt_one]

-- X² belongs to the degree-two slice, but its repeated prime excludes it from S₂.
example [Fintype F] [DecidableEq F] :
    (X : F[X]) ^ 2 ∈ fixedDegreeMonic F 2 ∧ (X : F[X]) ^ 2 ∉ hFree F 2 := by
  constructor
  · exact (mem_fixedDegreeMonic_iff F 2 _).mpr ⟨fun _ => 0, by simp⟩
  · exact fun hf => hf.2 X ⟨monic_X, irreducible_X⟩ dvd_rfl

-- The same prime is counted once at multiplicity two and not at multiplicity one.
example : omegaMult F 2 (X ^ 2) = 1 ∧ omegaMult F 1 (X ^ 2) = 0 := by
  classical
  simp [omegaMult, X_ne_zero, irreducible_X.normalizedFactors_pow, Multiset.replicate_succ,
    Finset.filter_singleton]

end

-- Smallest field and smallest admissible h and k, including the zero candidate.
example : ¬HasNormalOrder (ZMod 2) (hFree (ZMod 2) 3)
    (fun f => (omegaMult (ZMod 2) 2 f : ℝ)) (fun _ => 0) :=
  omegaMult_no_normalOrder_hFree _ 3 2 (by decide) (by decide) (by decide) _
    (fun _ _ => le_rfl) (isDegreeNondecreasing_const _ _ 0)

-- Degree itself is a nonconstant candidate, at the upper endpoint k = h - 1.
example (F : Type*) [Field F] [Fintype F] [DecidableEq F] (k : ℕ) (hk : 1 < k) :
    ¬HasNormalOrder F (hFree F (k + 1)) (fun f => (omegaMult F k f : ℝ))
      (fun f => (f.natDegree : ℝ)) := by
  apply omegaMult_no_normalOrder_hFree F (k + 1) k (by omega) hk (Nat.lt_succ_self _)
  · exact fun f _ => Nat.cast_nonneg _
  · intro f g _ _ hgf
    exact Nat.cast_le.mpr hgf
