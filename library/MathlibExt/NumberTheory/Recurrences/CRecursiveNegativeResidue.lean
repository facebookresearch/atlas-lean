/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Group.Unbundled.Int
import Mathlib.Data.Int.ModEq

/-!
# Iterated remainders for a negative residue

This module proves `emod_emod_eq_abs_mul_ediv_emod_of_neg`: under the stated divisibility,
congruence and size conditions, $(A \bmod B) \bmod C = |a| \cdot ((A / B) \bmod C)$ for
Euclidean integer division `A / B` and remainder `A % B` (which equal $\lfloor A/B \rfloor$ and
the remainder in $\{0, \dots, B - 1\}$ when $B > 0$).
-/

namespace MetaMathlibExt

/--
**Remainder of a remainder, negative residue case.** Let $a$, $A$, $B$ and $C$ be integers with
$C \ge 2$ such that $C$ divides $A$, $a < 0$, and $B \equiv a \pmod C$. Using Euclidean integer
division `A / B` and remainder `A % B` (which equal $\lfloor A/B \rfloor$ and the remainder in
$\{0, \dots, B - 1\}$ when $B > 0$; for $B = 0$, Lean's totalized division gives `A / 0 = 0` and
`A % 0 = A`, where both sides are `0` since $C \mid A$), if
$|a| \cdot ((A / B) \bmod C) < C$, then $(A \bmod B) \bmod C = |a| \cdot ((A / B) \bmod C)$.

Source: derived here for arbitrary integers $A$ and $B$; the case $A > 0$, $B > 0$, $B \nmid A$ is
M. Prunescu and J. M. Shunia, *On Modular Representations of C-Recursive Integer Sequences*,
Journal of Integer Sequences 28 (2025), Article 25.5.3, Lemma 7(i).
-/
public theorem emod_emod_eq_abs_mul_ediv_emod_of_neg
    (a A B C : ℤ)
    (hC : 2 ≤ C)
    (hCA : C ∣ A)
    (hcongr : B % C = a % C) (ha : a < 0)
    (hbound : |a| * ((A / B) % C) < C) :
    (A % B) % C = |a| * ((A / B) % C) := by
  have hBa : B ≡ a [ZMOD C] := hcongr
  have hrem : A % B ≡ |a| * ((A / B) % C) [ZMOD C] := by
    rw [Int.emod_def, abs_of_neg ha, Int.neg_mul, ← zero_sub]
    exact hCA.modEq_zero_int.sub (hBa.mul (Int.mod_modEq _ _).symm)
  have hq := Int.emod_nonneg (A / B) (show C ≠ 0 by omega)
  exact hrem.eq.trans (Int.emod_eq_of_lt (Int.mul_nonneg (abs_nonneg a) hq) hbound)

end MetaMathlibExt
