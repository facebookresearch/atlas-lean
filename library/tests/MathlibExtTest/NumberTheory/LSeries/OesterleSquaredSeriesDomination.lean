/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LSeries.OesterleSquaredSeriesDomination

/-!
# The squared series dominates `Ψ(s + 1/2) G(U*, s + 1/2)`: API checks
-/

@[expose] public section

open MetaMathlibExt
open scoped LSeries.notation

/-- With `g = 1` and `b = 1` (the coefficients of `ζ`, which satisfy `|g_n| ≤ (b ⍟ b)_n` only for
`n ≥ 1`), `ψ = z = 1` and `b₀ = 0`, the bound applies at every `n`. -/
example (U : ℝ) (n : ℕ) :
    ‖((fun _ => (1 : ℂ)) ⍟ fun m => if m ∈ Nat.smoothNumbers ⌈U⌉₊ then 0 else (1 : ℂ)) n‖ ≤
      ((fun _ => (1 : ℝ)) ⍟ fun m => ((fun _ => (1 : ℝ)) ⍟ fun _ => 1) m -
        if (m : ℝ) < U then ((fun _ => (0 : ℝ)) ⍟ fun _ => 0) m else 0) n := by
  refine norm_convolution_tail_le_convolution_squared_sub_deleted U (fun _ _ => le_rfl)
    (fun _ _ => zero_le_one) (fun _ _ => by simp) (fun m hm => ?_) n
  rw [LSeries.convolution_def]
  simp only [norm_one, mul_one, Finset.sum_const, nsmul_eq_mul]
  exact_mod_cast Nat.one_le_iff_ne_zero.2
    (Finset.card_ne_zero.2 ⟨(1, m), Nat.mem_divisorsAntidiagonal.2 ⟨one_mul m, hm⟩⟩)

/-- `5` is not `5`-smooth, so it is a coefficient index of `G(U*, ·)` for `U = 5`. -/
example : 5 ∉ Nat.smoothNumbers ⌈(5 : ℝ)⌉₊ := by
  rw [Nat.ceil_ofNat, Nat.mem_smoothNumbers']
  push Not
  exact ⟨5, Nat.prime_five, dvd_rfl, le_rfl⟩

#check @norm_convolution_tail_le_convolution_squared_sub_deleted
