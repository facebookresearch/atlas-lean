/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.GeneralizedMotzkinZeroDensity
import MathlibExt.Combinatorics.Enumerative.GeneralizedMotzkinCentralTrinomial
import Mathlib.Tactic.NormNum

/-! # An exact density for weights 2 and 3 modulo 13 -/

open MetaMathlibExt

-- Keep two consecutive integer coefficients so that the finite digit checks need no
-- reduction of Laurent-polynomial constant terms. The integer division is exact.
private def consecutive : ℕ → ℤ × ℤ
  | 0 => (1, 3)
  | n + 1 =>
    let (x, y) := consecutive n
    (y, (3 * (2 * n + 3 : ℤ) * y + 7 * (n + 1 : ℤ) * x) / (n + 2 : ℤ))

private lemma consecutive_spec (n : ℕ) :
    consecutive n = (centralTrinomial 2 3 n, centralTrinomial 2 3 (n + 1)) := by
  induction n with
  | zero => simp [consecutive, centralTrinomial_zero, centralTrinomial_one]
  | succ n ih =>
    rw [consecutive, ih]
    refine Prod.ext ?_ ?_
    · rfl
    · dsimp only
      apply Int.ediv_eq_of_eq_mul_right (by omega)
      have h := (centralTrinomial_recurrence 2 3 n).symm
      norm_num at h; simpa using h

private def mot (n : ℕ) : ℤ :=
  (7 * (consecutive n).1 + 6 * (consecutive n).2 - (consecutive (n + 1)).2) / 8

private lemma mot_spec (n : ℕ) : mot n = generalizedMotzkin 2 3 n := by
  rw [mot, consecutive_spec, consecutive_spec]
  apply Int.ediv_eq_of_eq_mul_right (by decide)
  have h := generalizedMotzkin_centralTrinomial_relation 2 3 n
  norm_num at h
  exact h.symm

-- Both boundary digit counts contribute, and their values (two and three) are different.
example : ({n | generalizedMotzkin 2 3 n ≡ 0 [ZMOD 13]} : Set ℕ).HasDensity (197 / 1092) := by
  have nz : ∀ r : Fin 13, ¬((consecutive r).1 ≡ 0 [ZMOD 13]) := by decide
  have hn (r : ℕ) (hr : r < 13) : ¬(centralTrinomial 2 3 r ≡ 0 [ZMOD 13]) := by
    simpa only [consecutive_spec] using nz ⟨r, hr⟩
  have dens := generalizedMotzkin_zero_density_formula 2 3 13 (by decide) (by decide) (by decide) hn
  dsimp only at dens
  have A : ((Finset.range 11).filter (fun r ↦ mot r ≡ 0 [ZMOD 13])).card = 2 := by decide
  have B : ((Finset.range 12).filter (fun r ↦ 3 * (consecutive r).1 ≡
      (consecutive 12).1 * (consecutive r).2 [ZMOD 13])).card = 2 := by decide
  have C : ((Finset.range 12).filter (fun r ↦ 3 * (consecutive r).1 ≡
      (consecutive r).2 [ZMOD 13])).card = 3 := by decide
  simp only [mot_spec] at A
  simp only [consecutive_spec] at B C
  norm_num [A, B, C] at dens ⊢
  exact dens
