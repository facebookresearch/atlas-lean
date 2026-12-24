/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.NumberTheory.ArithmeticCancellationFactor

/-!
# Tests for the arithmetic cancellation factor
-/

@[expose] public section

namespace MathlibExtTest.NumberTheory.ArithmeticCancellationFactor

open MathlibExt.NumberTheory.ArithmeticCancellationFactorWanted

/-- The zero exponent function satisfies the hypotheses, with the subdivision `0 < 1`. -/
theorem zeroExponent_step : ∃ k : ℕ, ∃ a : Fin (k + 1) → ℝ,
    StrictMono a ∧ a 0 = 0 ∧ a (Fin.last k) = 1 ∧
      ∀ i : Fin k, ∀ x ∈ Set.Ico (a i.castSucc) (a i.succ),
        (fun _ : ℝ => (0 : ℕ)) x = (fun _ : ℝ => (0 : ℕ)) (a i.castSucc) :=
  ⟨1, fun i => (i : ℝ), fun a b h => show ((a : ℕ) : ℝ) < ((b : ℕ) : ℝ) by exact_mod_cast h,
    by simp, by simp, fun _ _ _ => rfl⟩

/-- With the zero exponent every prime contributes `p ^ 0`, so the factor is `1`. -/
example (n : ℕ) (hn : 0 < n) :
    (arithmeticCancellationFactor 1 1 (fun _ => 0) n one_pos le_rfl hn (fun _ => rfl)
      (fun _ => continuousWithinAt_const) zeroExponent_step
      ⟨1, one_pos, fun _ _ => rfl⟩).1 = 1 := by
  rw [(arithmeticCancellationFactor 1 1 (fun _ => 0) n one_pos le_rfl hn (fun _ => rfl)
      (fun _ => continuousWithinAt_const) zeroExponent_step ⟨1, one_pos, fun _ _ => rfl⟩).2.2]
  simp

/-- The factor is a positive integer. -/
example (n : ℕ) (hn : 0 < n) :
    0 < (arithmeticCancellationFactor 1 1 (fun _ => 0) n one_pos le_rfl hn (fun _ => rfl)
      (fun _ => continuousWithinAt_const) zeroExponent_step ⟨1, one_pos, fun _ _ => rfl⟩).1 :=
  (arithmeticCancellationFactor 1 1 (fun _ => 0) n one_pos le_rfl hn (fun _ => rfl)
    (fun _ => continuousWithinAt_const) zeroExponent_step ⟨1, one_pos, fun _ _ => rfl⟩).2.1

end MathlibExtTest.NumberTheory.ArithmeticCancellationFactor
