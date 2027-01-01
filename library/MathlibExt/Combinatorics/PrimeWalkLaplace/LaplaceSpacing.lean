/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.PrimeWalkLaplace.LaplaceEnergy
import Mathlib.Tactic

/-!
# Spacing of powers on the minor arcs

Fix `X ≥ 2`, a unit complex number on the minor arcs and a center on the circle.
Indices whose powers are at distance strictly less than `exp(-X)/2` from the center
are separated by more than `⌊X^256⌋`. Dividing by this parameter preserves distinctness
after rounding down. This bounds the contribution from close pairs in a weighted row
of geometric sums.
-/

open Finset Real Filter
open scoped ComplexConjugate

namespace MathlibExt.Combinatorics.PrimeWalk
noncomputable section

/-- The splitting parameter for the two factors of the convolution. -/
@[expose] public def splitAtScale (X : ℝ) : ℕ := ⌊X ^ 256⌋₊

/-- The absolute value of the weighted geometric sum for a pair of frequencies on a
finite set of indices. -/
@[expose] public def pairSum (s : ℝ) (I : Finset ℕ) (u v : ℂ) : ℝ :=
  ‖∑ m ∈ I, (rho s m : ℂ) * (u * conj v) ^ m‖

variable {X s : ℝ} {z : ℂ}

/-- For `X ≥ 2`, the splitting parameter is at least `X^250` and at most `X^256`. -/
public lemma split_bounds (hx : 2 ≤ X) :
    X ^ 250 ≤ (splitAtScale X : ℝ) ∧ (splitAtScale X : ℝ) ≤ X ^ 256 := by
  have h1 : 1 ≤ X := by linarith
  refine ⟨?_, Nat.floor_le (by positivity)⟩
  have h : X ^ 256 < (splitAtScale X : ℝ) + 1 := Nat.lt_floor_add_one _
  have h' : X ^ 250 * X ≤ X ^ 256 := by
    rw [← pow_succ]; exact pow_le_pow_right₀ h1 (by decide)
  nlinarith [one_le_pow₀ (n := 250) h1]

/-- Interchanging the two frequencies leaves the absolute value unchanged. -/
public lemma pairSum_comm (s : ℝ) (I : Finset ℕ) (u v : ℂ) :
    pairSum s I u v = pairSum s I v u := by
  unfold pairSum
  rw [← Complex.norm_conj]
  simp [mul_comm]

private lemma separated (hx : 2 ≤ X) (hz : ‖z‖ = 1) (h : Minor X z) (w : ℂ)
    {m n : ℕ} (hm : ‖z ^ m - w‖ < exp (-X) / 2) (hn : ‖z ^ n - w‖ < exp (-X) / 2)
    (hmn : m < n) : m / splitAtScale X ≠ n / splitAtScale X := by
  intro he
  have hp : 0 < (splitAtScale X : ℝ) :=
    lt_of_lt_of_le (by have : 0 < X := (by linarith); positivity) (split_bounds hx).1
  have hd : n - m ≤ splitAtScale X := by
    have hh := (Nat.div_lt_iff_lt_mul (show 0 < splitAtScale X by exact_mod_cast hp)).mp
      (Nat.lt_succ_self (n / splitAtScale X))
    rw [Nat.succ_mul, ← he] at hh
    have := Nat.div_mul_le_self m (splitAtScale X)
    omega
  have hd' : (↑(n - m) : ℝ) ≤ X ^ 512 :=
    (show (↑(n - m) : ℝ) ≤ splitAtScale X by exact_mod_cast hd).trans
      ((split_bounds hx).2.trans (pow_le_pow_right₀ (by linarith) (by decide)))
  have h₁ := h _ (by omega) hd'
  have e : ‖z ^ n - z ^ m‖ = ‖z ^ (n - m) - 1‖ := by
    rw [show z ^ n - z ^ m = (z ^ (n - m) - 1) * z ^ m by
      rw [sub_mul, ← pow_add, Nat.sub_add_cancel hmn.le, one_mul], norm_mul, norm_pow, hz,
      one_pow, mul_one]
  rw [← e, ← sub_sub_sub_cancel_right (z ^ n) (z ^ m) w] at h₁
  linarith [norm_sub_le (z ^ n - w) (z ^ m - w)]

private lemma close_bound (hx : 2 ≤ X) (hz : ‖z‖ = 1) (h : Minor X z) (w : ℂ)
    (hs : 1 ≤ s) (hr : ∀ S : Finset ℕ, ∑ n ∈ S, rho s n ≤ 2 * X ^ 16)
    (S : Finset ℕ) (hl : ∀ n ∈ S, splitAtScale X < n)
    (hc : ∀ n ∈ S, ‖z ^ n - w‖ < exp (-X) / 2) :
    ∑ n ∈ S, rho s n ≤ 2 * X ^ 16 / X ^ 250 := by
  have hx' : 0 < X := by linarith
  let U := splitAtScale X
  have hu : 0 < (U : ℝ) := lt_of_lt_of_le (by positivity) (split_bounds hx).1
  have hu' : 0 < U := by exact_mod_cast hu
  have hi : Set.InjOn (fun n => n / U) (S : Set ℕ) := by
    intro m hm n hn he
    rcases lt_trichotomy m n with ht | ht | ht
    · exact (separated hx hz h w (hc m hm) (hc n hn) ht he).elim
    · exact ht
    exact (separated hx hz h w (hc n hn) (hc m hm) ht he.symm).elim
  refine le_trans ?_ (div_le_div₀ (by positivity) (hr (S.image (fun n => n / U)))
    (by positivity) (split_bounds hx).1)
  rw [sum_image hi, sum_div]
  refine sum_le_sum fun n hn => ?_
  have hn' : U ≤ n := (hl n hn).le
  have hn0 := hu'.trans_le hn'
  have hq := Nat.div_pos hn' hu'
  rw [rho, rho, div_div]
  apply one_div_le_one_div_of_le (by positivity)
  calc
    _ ≤ ((n / U : ℕ) : ℝ) ^ s * (U : ℝ) ^ s :=
      mul_le_mul_of_nonneg_left (Real.self_le_rpow_of_one_le (by exact_mod_cast hu') hs)
        (by positivity)
    _ ≤ _ := by
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      exact rpow_le_rpow (by positivity) (by exact_mod_cast Nat.div_mul_le_self n U) (by linarith)


private lemma pairSum_le {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (I : Finset ℕ)
    (s : ℝ) : pairSum s I u v ≤ ∑ n ∈ I, rho s n := by
  apply norm_sum_le_of_le
  intro n _
  simp [norm_pow, hu, hv, abs_of_nonneg (rho_nonneg ..)]

/-- For all sufficiently large scales, if a unit complex number satisfies the minor arc
condition and `s ≥ 1 + step X`, the sum of `rho s n` times `pairSum` for the frequencies
`z^n` and `w` on the long interval is at most `1/X^180`. Here `w` is any unit complex
number and the sum is over any finite set of indices above the splitting parameter. -/
public theorem row_bound :
    ∀ᶠ X : ℝ in atTop, ∀ {z : ℂ}, ‖z‖ = 1 → Minor X z →
      ∀ {s : ℝ}, 1 + step X ≤ s → ∀ b : ℕ, ∀ S : Finset ℕ,
        (∀ n ∈ S, splitAtScale X < n) → ∀ w : ℂ, ‖w‖ = 1 →
          ∑ n ∈ S, rho s n * pairSum s (Ico (cutoff X) b) (z ^ n) w ≤ (X ^ 180)⁻¹ := by
  filter_upwards [eventually_ge_atTop (6 : ℝ), rho_sum_bound, long_kernel] with X hx hr hk
  intro z hz h s hs b S hl w hw
  have hp : 0 < X := by linarith
  have hs' : 1 ≤ s := (le_add_of_nonneg_right (step_pos hp).le).trans hs
  let I := Ico (cutoff X) b
  let p (n : ℕ) := ‖z ^ n - w‖ < exp (-X) / 2
  have hc := close_bound (by linarith) hz h w hs' (hr hs) (S.filter p)
    (fun n hn => hl n (mem_filter.mp hn).1) fun _ hn => (mem_filter.mp hn).2
  have hu (n : ℕ) : ‖z ^ n‖ = 1 := by rw [norm_pow, hz, one_pow]
  rw [← sum_filter_add_sum_filter_not S p]
  calc
    _ ≤ (∑ n ∈ S.filter p, rho s n) * (2 * X ^ 16) +
        (∑ n ∈ S.filter (fun n => ¬p n), rho s n) * (X ^ 400)⁻¹ := by
      rw [sum_mul, sum_mul]
      apply add_le_add
      · exact sum_le_sum fun n _ => mul_le_mul_of_nonneg_left
          ((pairSum_le (hu n) hw I s).trans (hr hs I)) (rho_nonneg ..)
      apply sum_le_sum
      intro n hn
      refine mul_le_mul_of_nonneg_left ?_ (rho_nonneg ..)
      have hw' : ‖z ^ n * conj w‖ = 1 := by rw [norm_mul, hu, Complex.norm_conj, hw, one_mul]
      have hf : exp (-X) / 2 ≤ ‖z ^ n * conj w - 1‖ := by
        have he : z ^ n * conj w - 1 = (z ^ n - w) * conj w := by
          rw [sub_mul, Complex.mul_conj', hw]; norm_num
        rw [he, norm_mul, Complex.norm_conj, hw, mul_one]
        exact le_of_not_gt (mem_filter.mp hn).2
      simpa [pairSum] using hk hw' hf hs' 0 (by decide) b
    _ ≤ 2 * X ^ 16 / X ^ 250 * (2 * X ^ 16) + 2 * X ^ 16 * (X ^ 400)⁻¹ := by
      exact add_le_add (mul_le_mul_of_nonneg_right hc (by positivity))
        (mul_le_mul_of_nonneg_right (hr hs _) (by positivity))
    _ ≤ (X ^ 180)⁻¹ := by
      rw [← one_div, ← one_div, ← mul_div_assoc, mul_one, div_mul_eq_mul_div]
      have h1 : 1 ≤ X := by linarith
      refine le_trans (add_le_add (le_refl _) (div_le_div_of_nonneg_left (by positivity)
        (by positivity) (pow_le_pow_right₀ h1 (show 250 ≤ 400 by decide)))) ?_
      rw [← add_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      calc
        _ = 4 * X ^ 212 + 2 * X ^ 196 := by ring
        _ ≤ 4 * X ^ 212 + 2 * X ^ 212 := by gcongr; norm_num
        _ = X ^ 212 * 6 := by ring
        _ ≤ X ^ 212 * X := by gcongr
        _ ≤ _ := by rw [← pow_succ]; exact pow_le_pow_right₀ h1 (by decide)

end
end MathlibExt.Combinatorics.PrimeWalk
