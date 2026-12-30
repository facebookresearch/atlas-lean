/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Induction on adjacent pairs of fractions
-/

namespace MathlibExt.NumberTheory.Internal

private theorem mediant_aux (P : ℕ → ℕ → Prop)
    (step : ∀ a b c d, P a c → P b d → a * d = b * c + 1 → P (a + b) (c + d))
    (r : ℕ) (x y a b c d : ℕ) (h : a * d = b * c + 1) (hl : P a c) (hr : P b d)
    (he : x + y = r) (hc : x.gcd y = 1) : P (x * a + y * b) (x * c + y * d) := by
  induction r using Nat.strong_induction_on generalizing x y a b c d with
  | ind r ih =>
    rcases Nat.eq_zero_or_pos x with rfl | hx
    · simp only [Nat.gcd_zero_left] at hc
      simpa [hc] using hr
    rcases Nat.eq_zero_or_pos y with rfl | hy
    · simp only [Nat.gcd_zero_right] at hc
      simpa [hc] using hl
    have hm := step a b c d hl hr h
    rcases le_total y x with hxy | hyx
    · have hx' : x = x - y + y := (Nat.sub_add_cancel hxy).symm
      have hg : (x - y).gcd y = 1 := by rw [← hc]; exact Nat.gcd_sub_self_left hxy
      have h1 := ih x (by omega) (x - y) y a (a + b) c (c + d) (by nlinarith) hl hm
        (by omega) hg
      rw [show (x - y) * a + y * (a + b) = x * a + y * b by nlinarith [congrArg (· * a) hx'],
        show (x - y) * c + y * (c + d) = x * c + y * d by nlinarith [congrArg (· * c) hx']] at h1
      exact h1
    · have hy' : y = y - x + x := (Nat.sub_add_cancel hyx).symm
      have hg : x.gcd (y - x) = 1 := by rw [← hc]; exact Nat.gcd_sub_self_right hyx
      have h1 := ih y (by omega) x (y - x) (a + b) b (c + d) d (by nlinarith) hm hr
        (by omega) hg
      rw [show x * (a + b) + (y - x) * b = x * a + y * b by nlinarith [congrArg (· * b) hy'],
        show x * (c + d) + (y - x) * d = x * c + y * d by nlinarith [congrArg (· * d) hy']] at h1
      exact h1

-- A property of two consecutive integer fractions, closed under mediants of adjacent
-- fractions, holds for every reduced fraction between them.
theorem mediant_induction (P : ℕ → ℕ → Prop) (m : ℕ) (h₀ : P 1 m) (h₁ : P 1 (m + 1))
    (step : ∀ a b c d, P a c → P b d → a * d = b * c + 1 → P (a + b) (c + d))
    {r s : ℕ} (hs : s ≤ r) (hc : r.gcd s = 1) : P r (m * r + s) := by
  have hg : (r - s).gcd s = 1 := by rw [← hc]; exact Nat.gcd_sub_self_left hs
  have h := mediant_aux P step r (r - s) s 1 1 m (m + 1) (by ring) h₀ h₁ (by omega) hg
  rw [mul_one, mul_one, Nat.sub_add_cancel hs,
    show (r - s) * m + s * (m + 1) =
      m * r + s by nlinarith [congrArg (· * m) (Nat.sub_add_cancel hs)]] at h
  exact h

end MathlibExt.NumberTheory.Internal
