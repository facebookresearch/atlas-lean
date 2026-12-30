/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.RothAuxiliary
import Mathlib.RingTheory.Algebraic.Integral

@[expose] public section

namespace MathlibExtTest.NumberTheory.RothAuxiliary

open MathlibExt.NumberTheory.RothAuxiliary

-- The shared theorem handles a positive numerator-divisibility weight at the prime `2`.
example : Set.Finite {q : ℚ |
    |Real.sqrt 2 - (q : ℝ)| <
        1 / Real.rpow (q.den : ℝ) (9 / 4 : ℝ) ∧
      ∃ a : ℕ,
        ((2 ^ a : ℕ) : ℤ) ∣ q.num ∧
          Real.rpow (q.den : ℝ) (1 / 4 : ℝ) ≤ (2 : ℝ) ^ a} := by
  have hsqrt : IsAlgebraic ℚ (Real.sqrt 2) := by
    apply IsIntegral.isAlgebraic
    refine ⟨Polynomial.X ^ 2 - Polynomial.C (2 : ℚ),
      Polynomial.monic_X_pow_sub_C _ (by norm_num), ?_⟩
    simp [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hcore := finite_of_divisible_approximations
    (Real.sqrt 2) hsqrt
    (1 / 2 : ℝ) (by norm_num) (by norm_num)
    (Finset.univ : Finset (Fin 1)) (fun _ ↦ 2)
    (fun _ ↦ (1 / 4 : ℝ)) (fun _ ↦ 0)
    (by simp) (by simp) (by norm_num)
  refine hcore.subset ?_
  intro q hq
  rcases hq with ⟨happrox, a, hdiv, hlarge⟩
  refine ⟨?_, (fun _ ↦ a), (fun _ ↦ 0), ?_⟩
  · norm_num at happrox ⊢
    exact happrox
  · refine ⟨?_, by simp, ?_⟩
    · simpa using hdiv
    · intro l hl
      refine ⟨?_, by norm_num⟩
      simpa using hlarge

-- Two equations per low index still leave at least half the columns free.
example {m : ℕ} (r : Fin m → ℕ) (hr : ∀ i, 0 < r i) (hm : 16 ≤ m) :
    2 * ((Finset.univ.filter (fun j : ∀ i, Fin (r i + 1) ↦
      (∑ i, ((j i : ℕ) : ℝ) / r i) < (m : ℝ) * (1 / 2 - 1 / 4))).card * 2) ≤
      2 ^ (∑ i, r i) := by
  obtain ⟨h, h'⟩ := low_index_card_bounds (d := 2) hr (by omega)
    (by norm_num : (0 : ℝ) < 1 / 4) (by
      push_cast
      linarith [show (16 : ℝ) ≤ m by exact_mod_cast hm])
  exact h.trans h'

-- A sequence of just one denominator needs no separation assumptions.
example (R : ℕ) : ∃ r : Fin 1 → ℕ, R ≤ r 0 := by
  obtain ⟨r, hr, _⟩ := exists_balanced_degrees (m := 0) (fun _ ↦ 2) 2 R 1 1 1
    (fun _ ↦ le_rfl) monotone_const (fun i ↦ Fin.elim0 i)
    zero_lt_one le_rfl zero_lt_one (by norm_num) (by norm_num)
  exact ⟨r, hr 0⟩

-- Extract the index and nonzero evaluation at weight less than one.
example (n : ℕ) :
    ∃ (δ : ℝ) (Q R : ℕ), ∀ (r : Fin (n + 1) → ℕ) (q : Fin (n + 1) → ℚ)
      (c : (∀ h, Fin (r h + 1)) → ℤ), c ≠ 0 → (∀ h, R ≤ r h) → Q ≤ (q 0).den →
      Monotone (fun h ↦ (q h).den) → Antitone r →
      (∀ i : Fin n, (r i.succ : ℝ) ≤ δ * r i.castSucc) →
      (∀ h, (q 0).den ^ r 0 ≤ (q h).den ^ r h) →
      (((∑ j, (c j).natAbs : ℕ) : ℝ) ≤ Real.rpow (q 0).den (δ * r 0)) →
      ∃ i : Fin (n + 1) → ℕ, (∑ h, (i h : ℝ) / r h) < 1 ∧
        (∑ j, (c j : ℚ) * ∏ h, (Nat.choose (j h) (i h) : ℚ) * q h ^ (j h - i h)) ≠ 0 := by
  obtain ⟨δ, Q, R, _, _, _, _, h⟩ := coefficient_avoidance n 1 zero_lt_one le_rfl
  exact ⟨δ, Q, R, h⟩

end MathlibExtTest.NumberTheory.RothAuxiliary
