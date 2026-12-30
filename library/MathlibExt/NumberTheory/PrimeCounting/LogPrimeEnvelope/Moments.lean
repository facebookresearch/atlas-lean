/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.PrimeCounting.LogPrimeEnvelope.Mass
public import MathlibExt.NumberTheory.PrimeCounting.LogPrimeEnvelope.LogSeries
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Logarithmic moment of the signed divisor lists

Substitute the integer bounds for each logarithm. Rounding the resulting
quotients down costs at most one unit per occurrence on the positive side.
-/

namespace MetaMathlibExt.LogPrimeEnvelope

open Real

/-- The sum of `log d / d` over the entries of a divisor list. -/
@[expose] public noncomputable def logWeight (l : List ℕ) : ℝ :=
  (l.map fun d : ℕ => log d / d).sum

private def rounded (l : List ℕ) (c : ℕ) :=
  (l.map fun d => (upper d - c) / d).sum

set_option maxRecDepth 30000 in
private theorem moment_check :
    99978000000000 + 1429 + rounded pos 0 ≤ rounded neg 10000000 := by
  decide +kernel

private theorem rounded_bounds (l : List ℕ) (hl : ∀ d ∈ l, 1 ≤ d ∧ d ≤ 5738) :
    (rounded l 10000000 : ℝ) ≤ 100000000000000 * logWeight l ∧
    100000000000000 * logWeight l ≤ rounded l 0 + (l.length : ℝ) := by
  induction l with
  | nil => simp [logWeight, rounded]
  | cons d l ih =>
    obtain ⟨h₁, h₂⟩ := ih fun e he => hl e (List.mem_cons_of_mem _ he)
    obtain ⟨hd, hd'⟩ := hl d List.mem_cons_self
    obtain ⟨h₃, h₄⟩ := log_bounds (d := d) hd (by omega)
    have hd₀ : 0 < (d : ℝ) := by exact_mod_cast hd
    have h₅ : (((upper d - 10000000) / d : ℕ) : ℝ) ≤ 100000000000000 * (log d / d) := by
      rw [← mul_div_assoc]
      exact Nat.cast_div_le.trans (div_le_div_of_nonneg_right h₃ hd₀.le)
    have h₆ : 100000000000000 * (log d / d) ≤ ((upper d / d : ℕ) : ℝ) + 1 := by
      rw [← mul_div_assoc]
      refine (div_le_div_of_nonneg_right h₄ hd₀.le).trans ?_
      rw [div_le_iff₀ hd₀, add_mul, one_mul]
      exact_mod_cast (Nat.lt_div_mul_add (a := upper d) hd).le
    simp only [rounded, logWeight, List.map_cons, List.sum_cons, List.length_cons,
      Nat.cast_add, Nat.cast_one, Nat.sub_zero, mul_add] at h₁ h₂ ⊢
    constructor <;> linarith

/-- The logarithmic moment over the negative divisors exceeds the one
over the positive divisors by at least 0.99978. -/
public theorem logWeight_bound : 0.99978 ≤ logWeight neg - logWeight pos := by
  have h₁ := (rounded_bounds pos pos_bounds).2
  have h₂ := (rounded_bounds neg neg_bounds).1
  rw [lengths.1] at h₁
  have h₃ := Nat.cast_le (α := ℝ) |>.mpr moment_check
  push_cast at h₁ h₃
  linarith

end MetaMathlibExt.LogPrimeEnvelope
