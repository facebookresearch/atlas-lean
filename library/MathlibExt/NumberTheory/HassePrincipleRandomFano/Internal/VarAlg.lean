/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr
public import Mathlib.Basic.Real.Basic

/-!
# Algebraic inequalities for the squared-discrepancy bound
-/

@[expose] public section

namespace MathlibExt.NumberTheory.HassePrincipleRandomFanoWanted.HassePrincipleRandomFano.FanoVarAlg

/-- Diagonal bound for `2 ≤ d ≤ n`, `A,B > 0`, `F,f ≥ 0` and `X ≤ (3B)^(n+1)`. -/
lemma alg_diag {d n r : ℕ} (hd : 2 ≤ d) (h₁ : d ≤ n) {A B F f X : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hF : 0 ≤ F) (hf : 0 ≤ f) (hX : X ≤ (3 * B) ^ (n + 1)) :
    X * (2 * (2 * (F * (2 * 9 ^ r * f) / (A * (B / 2) ^ d)))) ≤
      F * (8 * 9 ^ r * f * 3 ^ (n + 1) * 2 ^ d) * (B ^ (n + 1 - d) / A) := by
  obtain ⟨c, rfl⟩ : ∃ c, d = c + 2 := ⟨d - 2, by omega⟩
  obtain ⟨e, rfl⟩ : ∃ e, n = c + 2 + e := ⟨n - (c + 2), by omega⟩
  rw [show c + 2 + e + 1 - (c + 2) = e + 1 by omega]
  have h0 : 0 ≤ 2 * (2 * (F * (2 * 9 ^ r * f) / (A * (B / 2) ^ (c + 2)))) := by positivity
  calc X * (2 * (2 * (F * (2 * 9 ^ r * f) / (A * (B / 2) ^ (c + 2))))) ≤
      (3 * B) ^ (c + 2 + e + 1) * (2 * (2 * (F * (2 * 9 ^ r * f) / (A * (B / 2) ^ (c + 2))))) :=
        mul_le_mul_of_nonneg_right hX h0
    _ = _ := by simp only [div_pow, mul_pow]; field_simp; ring

/-- Small-angle and bad-modulus bound for `2 ≤ d ≤ n`, `A,B,θ > 0`, `F,wq,K ≥ 0`, `K^n = Q^n B` and
`X ≤ (3B)^(n+1)`. -/
lemma alg_small {d n r : ℕ} (hd : 2 ≤ d) (h₁ : d ≤ n) {A B K Q θ F f X wq : ℝ} (hA : 0 < A)
    (hB : 0 < B) (hθ : 0 < θ) (hF : 0 ≤ F) (hwq : 0 ≤ wq) (hK : 0 ≤ K)
    (hKn : K ^ n = Q ^ n * B) (hX : X ≤ (3 * B) ^ (n + 1)) :
    X * (64 * 9 ^ r * F * f ^ 2 / ((B ^ 2 / 4) ^ (d - 2) * A ^ 2) *
      (2 * (8 * (5 * 3 ^ n) * (θ * B * K) ^ n / (θ * B) ^ 2 * (4 / B ^ 2)) * (1 : ℝ) ^ 2 /
          (1 : ℝ) ^ n +
        wq * (2 * (8 * (5 * 3 ^ n) * (1 * B * K) ^ n / (1 * B) ^ 2 * (4 / B ^ 2))))) ≤
      F * ((3 ^ (n + 1) * 64 * 9 ^ r * f ^ 2 * 4 ^ (d - 2) * 80 * 3 ^ n * 4) * Q ^ n *
        (θ ^ (n - 2) + wq)) * (B ^ (n + 1 - d) / A) ^ 2 := by
  obtain ⟨c, rfl⟩ : ∃ c, d = c + 2 := ⟨d - 2, by omega⟩
  obtain ⟨e, rfl⟩ : ∃ e, n = c + 2 + e := ⟨n - (c + 2), by omega⟩
  rw [show c + 2 + e + 1 - (c + 2) = e + 1 by omega, show c + 2 - 2 = c by omega,
    show c + 2 + e - 2 = c + e by omega]
  have h0 : 0 ≤ 64 * 9 ^ r * F * f ^ 2 / ((B ^ 2 / 4) ^ c * A ^ 2) *
      (2 * (8 * (5 * 3 ^ (c + 2 + e)) * (θ * B * K) ^ (c + 2 + e) / (θ * B) ^ 2 * (4 / B ^ 2)) *
          (1 : ℝ) ^ 2 / (1 : ℝ) ^ (c + 2 + e) +
        wq * (2 * (8 * (5 * 3 ^ (c + 2 + e)) * (1 * B * K) ^ (c + 2 + e) / (1 * B) ^ 2 *
          (4 / B ^ 2)))) := by positivity
  refine (mul_le_mul_of_nonneg_right hX h0).trans (le_of_eq ?_)
  simp only [mul_pow, one_pow, one_mul, div_one, hKn, div_pow]
  field_simp
  ring

/-- Good-pair bound for `2 ≤ d ≤ n`, `A,B,θ > 0`, `F,f,ρ,τ ≥ 0` and `0 ≤ X ≤ (3B)^(n+1)`. -/
lemma alg_good {d n r : ℕ} (hd : 2 ≤ d) (h₁ : d ≤ n) {A B θ τ F f X M ρ : ℝ} (hA : 0 < A)
    (hB : 0 < B) (hθ : 0 < θ) (hF : 0 ≤ F) (hf : 0 ≤ f) (hρ : 0 ≤ ρ) (hτ : 0 ≤ τ)
    (hX0 : 0 ≤ X) (hX : X ≤ (3 * B) ^ (n + 1)) (r' : ℕ) :
    X * (X * (512 * r' * 5 ^ (r - 1) * F * (f / ((B / 2) ^ d * θ)) ^ 2 * M ^ 2 *
      (ρ + τ * A * B ^ d * (2 * (f / ((B / 2) ^ d * θ)))) / A ^ 3)) ≤
      F * ((3 ^ (2 * (n + 1)) * 512 * r' * 5 ^ (r - 1) * (f * 2 ^ d) ^ 2) * M ^ 2 / θ ^ 2 *
        (ρ / A + 2 * τ * (f * 2 ^ d) / θ)) * (B ^ (n + 1 - d) / A) ^ 2 := by
  obtain ⟨c, rfl⟩ : ∃ c, d = c + 2 := ⟨d - 2, by omega⟩
  obtain ⟨e, rfl⟩ : ∃ e, n = c + 2 + e := ⟨n - (c + 2), by omega⟩
  rw [show c + 2 + e + 1 - (c + 2) = e + 1 by omega]
  have h0 : 0 ≤ 512 * (r' : ℝ) * 5 ^ (r - 1) * F * (f / ((B / 2) ^ (c + 2) * θ)) ^ 2 * M ^ 2 *
      (ρ + τ * A * B ^ (c + 2) * (2 * (f / ((B / 2) ^ (c + 2) * θ)))) / A ^ 3 := by positivity
  have hXX : X * X ≤ (3 * B) ^ (c + 2 + e + 1) * (3 * B) ^ (c + 2 + e + 1) :=
    mul_le_mul hX hX hX0 (by positivity)
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right hXX h0).trans (le_of_eq ?_)
  simp only [div_pow, mul_pow]
  field_simp
  ring

end MathlibExt.NumberTheory.HassePrincipleRandomFanoWanted.HassePrincipleRandomFano.FanoVarAlg
