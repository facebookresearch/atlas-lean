/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Recurrences.SylvesterSequence
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Ring

/-!
# Alternating divisibility for Sylvester numbers

Modulo `Sₖ² + 1`, the recurrence carries `Sₖ` to `-Sₖ` and back: the square
of either residue is `-1`, so the quadratic and constant terms cancel.

## References

* Abderrahim Makki Naciri, *A Note on Sylvester's Sequence*, INTEGERS 24
  (2024), Article A117, Proposition 2, divisibility (8).
  <https://math.colgate.edu/~integers/y117/y117.pdf>
-/

namespace MathlibExt.NumberTheory.Recurrences.SylvesterSequenceWanted

/-- **Alternating divisibility for Sylvester numbers.** Let $(S_n)_{n \ge 0}$ be the Sylvester
sequence, $S_0 = 2$ and $S_{n+1} = S_n^2 - S_n + 1$. For all natural numbers $k$ and $n$ with
$k \le n$, the integer $S_k^2 + 1$ divides the integer $S_n - (-1)^{n-k} S_k$.

Source: Abderrahim Makki Naciri, "A Note on Sylvester's Sequence", Proposition 2, divisibility
(8).
The source assumes $1 \le k$; the case $k = 0$ (where $S_0 = 2$ and $5 \mid S_n - (-1)^n \cdot 2$)
is derived here. -/
public theorem sylvester_sq_add_one_dvd_sub
    (k n : ℕ) (hn : k ≤ n) :
    (sylvesterNumber k : ℤ) ^ 2 + 1 ∣
      (sylvesterNumber n : ℤ) -
        (-1 : ℤ) ^ (n - k) * (sylvesterNumber k : ℤ) := by
  let a : ℤ := sylvesterNumber k
  suffices h : ∀ t : ℕ,
      (sylvesterNumber (k + t) : ℤ) ≡ (-1 : ℤ) ^ t * a [ZMOD a ^ 2 + 1] by
    have hn' := h (n - k)
    rw [Nat.add_sub_of_le hn] at hn'
    exact hn'.symm.dvd
  intro t
  induction t with
  | zero => simp [a]
  | succ t ih =>
    have hstep : (sylvesterNumber (k + t + 1) : ℤ) =
        (sylvesterNumber (k + t) : ℤ) ^ 2 - (sylvesterNumber (k + t) : ℤ) + 1 := by
      rw [show sylvesterNumber (k + t + 1) =
          sylvesterNumber (k + t) ^ 2 - sylvesterNumber (k + t) + 1 from
        Nat.generalizedSylvester_succ 1 (k + t), Nat.cast_add,
        Int.ofNat_sub (Nat.le_self_pow two_ne_zero _), Nat.cast_pow, Nat.cast_one]
    have hsign : ((-1 : ℤ) ^ t) ^ 2 = 1 := by
      rw [← pow_mul, Nat.mul_comm t 2, pow_mul, show (-1 : ℤ) ^ 2 = 1 by decide, one_pow]
    have hreduce : ((-1 : ℤ) ^ t * a) ^ 2 - (-1 : ℤ) ^ t * a + 1 =
        (-1 : ℤ) ^ (t + 1) * a + (a ^ 2 + 1) := by
      rw [mul_pow, hsign, one_mul, pow_succ]
      ring
    rw [← Nat.add_assoc, hstep]
    calc
      _ ≡ ((-1 : ℤ) ^ t * a) ^ 2 - (-1 : ℤ) ^ t * a + 1 [ZMOD a ^ 2 + 1] :=
        ((ih.pow 2).sub ih).add_right 1
      _ ≡ (-1 : ℤ) ^ (t + 1) * a [ZMOD a ^ 2 + 1] := by
        rw [hreduce]
        exact Int.add_modEq_left_iff.mpr (dvd_refl _)

end MathlibExt.NumberTheory.Recurrences.SylvesterSequenceWanted
