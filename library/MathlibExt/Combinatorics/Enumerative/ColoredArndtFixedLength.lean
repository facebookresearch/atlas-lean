/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.ColoredArndt

/-!
# The generating function for colored Arndt compositions of fixed length

The two-step recurrence obtained by removing the initial descending pair gives the
fixed-length formula by induction.
-/

namespace MetaMathlibExt

open PowerSeries

/-- **Generating function of colored Arndt compositions with $k$ parts.** For every $k \ge 0$,
let $C_k(x) = \sum_{n \ge 0} c(n, k)\, x^n$ in $\mathbb{Z}[[x]]$, where $c(n, k)$ is the number of
colored Arndt compositions of $n$ with $k$ parts. Then
$C_k(x)\, (1 - x)^{2k} (1 + x)^{3\lfloor k/2 \rfloor} =
x^{k + \lfloor k/2 \rfloor} (x^2 + x + 2)^{\lfloor k/2 \rfloor}$.

Equivalently, since $(1 - x)^{2k} (1 + x)^{3\lfloor k/2 \rfloor}$ has constant term $1$,
$C_k(x) = \frac{x^{k + \lfloor k/2 \rfloor} (x^2 + x + 2)^{\lfloor k/2 \rfloor}}
{(1 - x)^{2k} (1 + x)^{3\lfloor k/2 \rfloor}}$.

Source: Mohammed L. Nadji, Moussa Ahmia, Daniel F. Checa, and José L. Ramírez, *Arndt
Compositions with Restricted Parts, Palindromes, and Colored Variants*, Journal of Integer
Sequences 28 (2025), Article 25.3.6, Theorem 19 (`jis-2025-25.3.6-thm-19`). -/
public theorem coloredArndt_parts_mul (k : ℕ) :
    (PowerSeries.mk fun n => (coloredArndtCount n k : ℤ)) *
        ((1 - PowerSeries.X) ^ (2 * k) * (1 + PowerSeries.X) ^ (3 * (k / 2))) =
      PowerSeries.X ^ (k + k / 2) * (PowerSeries.X ^ 2 + PowerSeries.X + 2) ^ (k / 2) := by
  obtain ⟨hzero, hone, hstep⟩ := coloredArndt_parts_recurrence
  let C (j : ℕ) : PowerSeries ℤ := mk fun n ↦ (coloredArndtCount n j : ℤ)
  change C k * _ = _
  induction k using Nat.twoStepInduction with
  | zero => simpa [C] using hzero
  | one => simpa [C] using hone
  | more k ih _ =>
    rw [show (k + 2) / 2 = k / 2 + 1 by omega,
      show 2 * (k + 2) = 2 * k + 4 by omega,
      show 3 * (k / 2 + 1) = 3 * (k / 2) + 3 by omega,
      show k + 2 + (k / 2 + 1) = k + k / 2 + 3 by omega,
      pow_add (1 - X) (2 * k) 4, pow_add (1 + X) (3 * (k / 2)) 3,
      pow_add X (k + k / 2) 3, pow_succ (X ^ 2 + X + 2) (k / 2)]
    have hk : C (k + 2) * ((1 - X) ^ 4 * (1 + X) ^ 3) =
        X ^ 3 * (X ^ 2 + X + 2) * C k := hstep k
    calc
      _ = (C (k + 2) * ((1 - X) ^ 4 * (1 + X) ^ 3)) *
          ((1 - X) ^ (2 * k) * (1 + X) ^ (3 * (k / 2))) := by ac_rfl
      _ = _ := by rw [hk, mul_assoc, ih]; ac_rfl

end MetaMathlibExt
