/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Field.ZMod
import MathlibExt.NumberTheory.FunctionField.HFullHFreeCount

/-! # Tests of the count of power-full, power-free polynomials -/

open MetaMathlibExt Polynomial

variable (F : Type*) [Field F]

example : (X ^ 3 : F[X]) ∈ hFull F 2 := by
  refine ⟨monic_X_pow 3, fun P hP hdvd => ?_⟩
  exact (pow_dvd_pow_of_dvd (hP.2.prime.dvd_of_dvd_pow hdvd) 2).trans (pow_dvd_pow X (by decide))

example : (X : F[X]) ∉ hFull F 2 := fun h => by
  have := natDegree_le_of_dvd (h.2 X ⟨monic_X, irreducible_X⟩ dvd_rfl) X_ne_zero
  simp at this

-- Every local factor is `1` at `u = 0`.
example [Fintype F] (h ℓ : ℕ) (hh : 0 < h) (hℓ : h < ℓ) : hFullFreeEulerH F h ℓ 0 = 1 := by
  have key (P : monicIrreducible F) : (0 : ℂ) ^ P.1.natDegree = 0 :=
    zero_pow P.2.2.natDegree_pos.ne'
  simp [hFullFreeEulerH, key, hh.ne', (hh.trans hℓ).ne']

-- For `h = 1` the only root is `q`, and every monic polynomial is `1`-full.
open scoped Classical in
example [Fintype F] [DecidableEq F] : ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n →
    ‖(((fixedDegreeMonic F n).filter fun f => f ∈ hFree F 2).card : ℂ) -
      (Fintype.card F : ℂ) ^ n * hFullFreeEulerH F 1 2 (Fintype.card F : ℂ)⁻¹‖ ≤
        C * (Fintype.card F : ℝ) ^ ((3 / 4 : ℝ) * n) := by
  obtain ⟨C, hC⟩ := card_hFull_hFree_asymptotic F 1 2 one_pos one_lt_two 1 IsPrimitiveRoot.one
    (1 / 4) (by norm_num)
  refine ⟨C, fun n hn => ?_⟩
  have h1 : ((fixedDegreeMonic F n).filter fun f => f ∈ hFull F 1 ∧ f ∈ hFree F 2) =
      (fixedDegreeMonic F n).filter fun f => f ∈ hFree F 2 :=
    Finset.filter_congr fun f hf => and_iff_right
      ⟨(mem_fixedDegreeMonic.mp hf).1, fun P _ hdvd => by rwa [pow_one]⟩
  have e := hC n hn
  rw [h1] at e
  simpa [hFullRoot, show (n : ℝ) / (1 + 1) + 4⁻¹ * n = 3 / 4 * n by ring] using e

-- For `h = 2` both square roots of `q` contribute, with opposite signs in odd degree.
open scoped Classical in
example : ∃ C : ℝ, ∀ n : ℕ, 3 ≤ n →
    ‖(((fixedDegreeMonic (ZMod 2) n).filter fun f =>
        f ∈ hFull (ZMod 2) 2 ∧ f ∈ hFree (ZMod 2) 3).card : ℂ) -
      (((2 : ℝ) ^ ((n : ℝ) / 2) / 2 : ℝ) : ℂ) *
        (hFullFreeEulerH (ZMod 2) 2 3 (hFullRoot (ZMod 2) 2 (-1) 0)⁻¹ +
          (-1) ^ n * hFullFreeEulerH (ZMod 2) 2 3 (hFullRoot (ZMod 2) 2 (-1) 1)⁻¹)‖ ≤
        C * (2 : ℝ) ^ ((n : ℝ) / 3 + 1 / 12 * n) := by
  obtain ⟨C, hC⟩ := card_hFull_hFree_asymptotic (ZMod 2) 2 3 two_pos (by decide) (-1)
    (IsPrimitiveRoot.neg_one 0 (by decide)) (1 / 12) (by norm_num)
  refine ⟨C, fun n hn => ?_⟩
  have e := hC n hn
  norm_num [Finset.sum_range_succ, ZMod.card] at e ⊢
  exact e
