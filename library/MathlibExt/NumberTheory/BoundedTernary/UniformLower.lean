/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.BoundedTernary.SignBox
import MathlibExt.NumberTheory.LSeries.Burgess.ShortInterval
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith

/-!
# A uniform lower bound at one

For `0 < u < 1`, set `a = 1 - u/1000`. Either every primitive sign character has
nonnegative L-value at `a`, or some fixed primitive sign character has a real zero
in `[a,1)`. In the latter case use that zero for every other primitive sign character
and positivity at one for the exception. For all sufficiently large natural numbers
`n`, every primitive sign character of level at most `4n` satisfies `L(1) ≥ n^(-u)`.
-/

namespace MathlibExt.NumberTheory.BoundedTernary

open Filter Real

/-- For any positive real `r`, all sufficiently large natural numbers `n` satisfy
`1 + 40 log n ≤ n^r`. -/
public theorem eventually_log_bound {r : ℝ} (hr : 0 < r) :
    ∀ᶠ n : ℕ in atTop, 1 + 40 * log n ≤ (n : ℝ) ^ r := by
  have h := (tendsto_pow_atTop (α := ℕ) (by decide : (40 : ℕ) ≠ 0)).eventually
    (eventually_one_add_log_natCast_le_rpow (show 0 < r / 40 by positivity))
  filter_upwards [h] with n hn
  rw [Nat.cast_pow, log_pow, ← rpow_natCast_mul (Nat.cast_nonneg n)] at hn
  push_cast at hn
  rwa [show 40 * (r / 40) = r by ring] at hn

namespace SignCharacter

variable {u s : ℝ}

private lemma box_size (hu : 0 < u) (hs : 1 - u / 1000 ≤ s) :
    ∀ᶠ n : ℕ in atTop,
      (((n ^ 10) ^ 4 : ℕ) : ℝ) ^ (1 - s) * (1 + log (↑((n ^ 10) ^ 4 : ℕ))) ≤
        (n : ℝ) ^ (u / 6) := by
  filter_upwards [eventually_ge_atTop 1, eventually_log_bound (by positivity : 0 < u / 12)]
    with n hn h
  have h₁ : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have h₀ : 0 < (n : ℝ) := by linarith
  push_cast
  rw [← pow_mul, log_pow, ← rpow_natCast_mul h₀.le,
    show u / 6 = u / 12 + u / 12 by ring, rpow_add h₀]
  push_cast
  exact mul_le_mul (rpow_le_rpow_of_exponent_le h₁ (by linarith)) (by linarith)
    (by nlinarith [log_nonneg h₁]) (by positivity)

private lemma bound_at (hu : 0 < u) (hu' : u < 1) (hs : 1 - u / 1000 ≤ s) (hs' : s < 1) :
    ∀ᶠ n : ℕ in atTop, ∀ ψ : SignCharacter, (ψ.q : ℝ) ≤ (n : ℝ) ^ 2 →
      (0 ≤ ψ.L s ∨ ∃ φ θ : SignCharacter,
        (φ.q : ℝ) ≤ (n : ℝ) ^ 2 ∧ (θ.q : ℝ) ≤ (n : ℝ) ^ 2 ∧
        φ.L s = 0 ∧ ∀ m, θ.value m = ψ.value m * φ.value m) →
      (n : ℝ) ^ (-u) ≤ ψ.L 1 := by
  have h₀ := ((tendsto_rpow_neg_atTop (show 0 < u/2 by positivity)).comp
    tendsto_natCast_atTop_atTop).eventually_lt_const (show 0 < (1-s)/12 by linarith)
  filter_upwards [eventually_ge_atTop 1, h₀, box_size hu hs] with n hn hl hb
  intro ψ hq ha
  have h₁ : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hn₀ : 0 < (n : ℝ) := by linarith
  have h := finite_lower (one_le_pow₀ h₁) hq (by linarith : 0 < s) hs'
    (by positivity : 0 < n ^ 10) le_rfl hb ha
  change (n : ℝ) ^ (-(u/2)) < (1-s)/12 at hl
  have ht : (n : ℝ) ^ 2 * ((n ^ 10 : ℕ) : ℝ) ^ (-s) ≤ (n : ℝ) ^ (-u) := by
    rw [Nat.cast_pow, ← rpow_natCast_mul hn₀.le, ← rpow_natCast (n : ℝ) 2,
      ← rpow_add hn₀]
    exact rpow_le_rpow_of_exponent_le h₁ (by push_cast; linarith)
  by_contra! he
  have hh : (ψ.L 1 + 11 * (n : ℝ) ^ 2 * ((n ^ 10 : ℕ) : ℝ) ^ (-s)) ≤ 12 * (n : ℝ) ^ (-u) :=
    by linarith
  have h' := h.trans (mul_le_mul_of_nonneg_left hh (by positivity))
  rw [mul_left_comm _ (12 : ℝ), ← rpow_mul_natCast hn₀.le, ← rpow_add hn₀,
    show u / 6 * (↑(3 : ℕ) : ℝ) + -u = -(u/2) by push_cast; ring] at h'
  linarith

/-- For every `0 < u < 1` and all sufficiently large natural numbers `n`, every
primitive sign character of level at most `4n` satisfies `L(1) ≥ n^(-u)`. -/
public theorem eventually_lower (hu : 0 < u) (hu' : u < 1) :
    ∀ᶠ n : ℕ in atTop, ∀ ψ : SignCharacter, ψ.χ.IsPrimitive → ψ.q ≤ 4 * n →
      (n : ℝ) ^ (-u) ≤ ψ.L 1 := by
  let a := 1 - u / 1000
  have ha : a < 1 := by unfold a; linarith
  by_cases h : ∀ φ : SignCharacter, φ.χ.IsPrimitive → 0 ≤ φ.L a
  · filter_upwards [eventually_ge_atTop 4, bound_at hu hu' le_rfl ha] with n hn hb
    intro ψ hp hq
    exact hb _ (by exact_mod_cast (show ψ.q ≤ n ^ 2 by nlinarith)) (Or.inl (h ψ hp))
  push Not at h
  obtain ⟨φ, hp, hφ⟩ := h
  obtain ⟨s, ⟨hs, hs'⟩, hz⟩ := intermediate_value_Icc ha.le φ.continuous_L.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (φ.L a) (φ.L 1) from ⟨hφ.le, φ.L_one_pos.le⟩)
  have hs₁ : s < 1 := hs'.lt_of_ne (by rintro rfl; exact φ.L_one_ne hz)
  have he := ((tendsto_rpow_neg_atTop hu).comp
    tendsto_natCast_atTop_atTop).eventually_lt_const φ.L_one_pos
  filter_upwards [eventually_ge_atTop (4 * φ.q), bound_at hu hu' hs hs₁, he] with n hn hb he
  intro ψ hp' hq
  by_cases heq : ψ = φ
  · subst ψ
    exact le_of_lt he
  obtain ⟨θ, ht, hv⟩ := ψ.exists_product φ hp' hp heq
  have hn₀ := φ.pos
  have h₁ : ψ.q ≤ n ^ 2 := by nlinarith
  have h₂ : φ.q ≤ n ^ 2 := by nlinarith
  have h₃ : θ.q ≤ n ^ 2 := by
    rw [ht]
    nlinarith [Nat.mul_le_mul_right φ.q hq, Nat.mul_le_mul_left n hn]
  exact hb ψ (by exact_mod_cast h₁)
    (Or.inr ⟨φ, θ, by exact_mod_cast h₂, by exact_mod_cast h₃, hz, hv⟩)

end SignCharacter
end MathlibExt.NumberTheory.BoundedTernary
