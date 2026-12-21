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
congruence and size conditions, $(A \bmod B) \bmod C = |a| \cdot (\lfloor A/B \rfloor \bmod C)$.
-/

namespace MetaMathlibExt

-- Keep `hA`, `hB` and `hBA` as stated. The Euclidean division identity used below needs
-- neither positivity nor a nonzero remainder, and for positive `B` the quotient is the floor.
set_option linter.unusedVariables false in
/--
**Remainder of a remainder, negative residue case.** Let $a$, $A$, $B$ and $C$ be integers with
$A > 0$, $B > 0$ and $C \ge 2$ such that $C$ divides $A$, $B$ does not divide $A$, $a < 0$ and
$B \equiv a \pmod C$. Write $\lfloor A/B \rfloor$ for the floor of $A/B$ and $X \bmod M$ for the
remainder of $X$ modulo $M$ in $\{0, 1, \dots, M - 1\}$. If
$|a| \cdot (\lfloor A/B \rfloor \bmod C) < C$, then
$(A \bmod B) \bmod C = |a| \cdot (\lfloor A/B \rfloor \bmod C)$.

Source: M. Prunescu and J. M. Shunia, *On Modular Representations of C-Recursive Integer Sequences*,
Journal of Integer Sequences 28 (2025), Article 25.5.3, Lemma 7(i).
-/
public theorem emod_emod_eq_abs_mul_ediv_emod_of_neg
    (a A B C : ℤ)
    (hA : 0 < A) (hB : 0 < B) (hC : 2 ≤ C)
    (hCA : C ∣ A) (hBA : ¬ B ∣ A)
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
