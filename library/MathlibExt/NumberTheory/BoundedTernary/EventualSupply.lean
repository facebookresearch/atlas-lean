/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.BoundedTernary.RootSupply
import MathlibExt.NumberTheory.BoundedTernary.UniformLower
import MathlibExt.NumberTheory.BoundedTernary.DivisorGrowth
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith

/-!
# Supplying the band with roots

For `0 < u < 1` and sufficiently large natural numbers `n`, take `P = n^(u/20)`,
the twentieth root of the band parameter. The index lower bound absorbs both
the multiplicity from small square parts and the cost of discarding square
divisors with root larger than `P⁵`.
-/

namespace MathlibExt.NumberTheory.BoundedTernary

open Real Filter

private lemma enough_moduli {n H : ℕ} {P t : ℝ} (hn : 0 < n) (hp : 10 ≤ P)
    (ht : 1 ≤ t) (hH : H = ⌊t * P ^ 20⌋₊)
    (hd : ((2 * n).divisors.card : ℝ) ≤ P) (hi : t * P ^ 16 ≤ (indices n H).card) :
    2 * t ≤ (moduli n H).card := by
  let J := ⌊P ^ 5⌋₊
  have hp' : 1 ≤ P := by linarith
  have h₁ := one_le_pow₀ hp' (n := 5)
  have hj : 0 < J := Nat.le_floor (by simpa using h₁ : ((1 : ℕ) : ℝ) ≤ P ^ 5)
  have hj' : J ≤ H := by
    rw [hH]
    apply Nat.floor_mono
    exact (pow_le_pow_right₀ hp' (by decide : 5 ≤ 20)).trans
      (le_mul_of_one_le_left (by positivity) ht)
  have h₂ : (J : ℝ) ≤ P ^ 5 := Nat.floor_le (by positivity)
  have h₃ : P ^ 5 ≤ 2 * J := le_two_floor h₁
  have h₄ : (H : ℝ) ≤ t * P ^ 20 := by rw [hH]; exact Nat.floor_le (by positivity)
  have h₅ : (H : ℝ) / J ≤ 2 * t * P ^ 15 := by
    rw [div_le_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ t * P ^ 15)]
  by_contra! h
  have h₆ : J * ((2 * n).divisors.card : ℝ) * (moduli n H).card ≤ 2 * t * P ^ 15 :=
    calc
      _ ≤ P ^ 5 * P * (2 * t) := by gcongr
      _ = 2 * t * P ^ 6 := by ring
      _ ≤ _ := by gcongr; norm_num
  have h₇ := hi.trans (indices_le_moduli hn hj hj')
  have ht' : 0 < t * P ^ 15 := by positivity
  linarith [mul_le_mul_of_nonneg_right hp ht'.le]

private lemma upper {n : ℕ} {u : ℝ} (hn : 1 ≤ n) (hu : u ≤ 1) :
    ⌊√n * (n : ℝ) ^ u⌋₊ ≤ n ^ 3 := by
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have ht : √n ≤ (n : ℝ) := by rw [sqrt_le_iff]; exact ⟨by positivity, by nlinarith⟩
  have h₁ : (n : ℝ) ^ u ≤ n := (rpow_le_rpow_of_exponent_le hn' hu).trans_eq (rpow_one _)
  apply Nat.floor_le_of_le
  rw [Nat.cast_pow]
  exact (mul_le_mul ht h₁ (by positivity) (by positivity)).trans
    (by rw [← sq]; exact pow_le_pow_right₀ hn' (by decide))

/-- For every `0 < u < 1`, all sufficiently large natural numbers admit a finite
family of root data with distinct moduli in the band at `√n` and `n^u`, of size
at least `√n / n^u`. -/
public theorem eventually_manyRoots {u : ℝ} (hu : 0 < u) (hu' : u < 1) :
    ∀ᶠ n : ℕ in atTop, ManyRoots n ((n : ℝ) ^ u) := by
  have hp : 0 < u / 20 := by positivity
  filter_upwards [eventually_ge_atTop 4, eventually_divisor_bound hp, eventually_log_bound hp,
    SignCharacter.eventually_lower hp (by linarith),
    ((tendsto_rpow_atTop hp).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop 10)] with n hn hd hl hL hP
  let t := √n
  let P := (n : ℝ) ^ (u / 20)
  let H := ⌊t * P ^ 20⌋₊
  have ht : 1 ≤ t := one_le_sqrt.mpr (by exact_mod_cast (by omega : 1 ≤ n))
  change 10 ≤ P at hP
  have he : P ^ 20 = (n : ℝ) ^ u := by
    unfold P
    rw [← rpow_mul_natCast (by positivity)]
    congr 1
    push_cast
    ring
  have hh : H ≤ n ^ 3 := by unfold H; rw [he]; exact upper (by omega) hu'.le
  have hdiv : ((2 * n).divisors.card : ℝ) ≤ P := by
    apply hd
    exact (by nlinarith : 2 * n ≤ n ^ 2).trans (Nat.pow_le_pow_right (by omega) (by decide))
  have hi := many_indices hn (show t = √n from rfl) hP hl (show H = ⌊t * P ^ 20⌋₊ from rfl)
    (fun m hm => hd m (hm.trans hh)) (fun ψ hψ hq => by
      simpa [P, rpow_neg (Nat.cast_nonneg n)] using hL ψ hψ hq)
  have hn' : 0 < n := by omega
  have hm := enough_moduli hn' hP ht rfl hdiv hi
  rw [← he]
  exact manyRoots_of_moduli (one_le_pow₀ (by linarith : 1 ≤ P))
    (Nat.floor_le (by positivity)) hm hn'

end MathlibExt.NumberTheory.BoundedTernary
