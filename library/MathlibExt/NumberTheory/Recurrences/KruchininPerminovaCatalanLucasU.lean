/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import MathlibExt.NumberTheory.LucasSequence
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.RingTheory.PowerSeries.Catalan
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import MathlibExt.NumberTheory.Recurrences.LucasBinetFormula

/-!
# The Catalan–Lucas $U$ Hadamard product

For integers $P$ and $Q \ne 0$, this module proves the squared generating-function identity for
$C_n U_n(P,Q)$ over $\mathbb{Q}$, given a square root $S$ of $1-4PX+16QX^2$ with constant
coefficient $1$. The squared identity includes the zero-discriminant case: both sides vanish.

The proof uses Binet's formula over $\mathbb{C}$ and Mathlib's quadratic equation
`PowerSeries.catalanSeries_sq_mul_X_add_one` for the Catalan series.

## References

* Vladimir V. Kruchinin and Maria Y. Perminova, *Identities and Hadamard Product of the Generalized
  Fibonacci, Lucas, Catalan, and Harmonic Numbers*, Journal of Integer Sequences 28 (2025),
  Article 25.8.8, pp. 1–17, Corollary 5, equation (16), p. 14.
  <https://cs.uwaterloo.ca/journals/JIS/VOL28/Perminova/perm3.html>
* `MetaMathlibExt.lucas_binet_formulas_of_field` in
  `MathlibExt.NumberTheory.Recurrences.LucasBinetFormula` supplies the coefficient formula.
-/

set_option autoImplicit false

open PowerSeries

namespace MathlibExt.NumberTheory.Recurrences.KruchininPerminovaHadamardWanted

/-- **Squared generating function for the Catalan–Lucas $U$ product.** Let $P, Q$ be integers
with $Q \ne 0$. Write $C_n$ for the $n$-th Catalan number and $U_n$ for the Lucas sequence
with parameters $P,Q$ and initial values $U_0=0$, $U_1=1$. Set
$F = \sum_{n \ge 0} C_n U_n X^n$ in the rational formal power series ring. If a series $S$ in
this ring satisfies $S(0)=1$ and $S^2 = 1 - 4PX + 16QX^2$, then

$$(P^2 - 4Q)(1 + 2QXF)^2 = -2QS - 4PQX + (P^2 - 2Q).$$

This squared identity includes the repeated-root case $P^2 = 4Q$, when both sides vanish.

Source: Vladimir V. Kruchinin and Maria Y. Perminova, *Identities and Hadamard Product of the
Generalized Fibonacci, Lucas, Catalan, and Harmonic Numbers*, Journal of Integer Sequences 28
(2025), Article 25.8.8, Corollary 5, equation (16) (p. 14) (`jis-2025-25.8.8-cor-5`). The
identity is the squared, denominator-cleared form of their formula with $a=P$ and $b=-Q$. -/
public theorem catalan_mul_lucasU_powerSeries
    (params : MetaMathlibExt.LucasSequenceParams) (S : PowerSeries ℚ)
    (hS0 : PowerSeries.constantCoeff S = 1)
    (hS : S ^ 2 = 1 - PowerSeries.C (4 * (params.p : ℚ)) * PowerSeries.X +
      PowerSeries.C (16 * (params.q : ℚ)) * PowerSeries.X ^ 2) :
    PowerSeries.C ((params.p : ℚ) ^ 2 - 4 * params.q) *
        (1 + PowerSeries.C (2 * (params.q : ℚ)) * PowerSeries.X *
          PowerSeries.mk (fun n => ((catalan n : ℚ) * (MetaMathlibExt.lucasU params n : ℚ)))) ^ 2 =
      PowerSeries.C (-2 * (params.q : ℚ)) * S -
        PowerSeries.C (4 * (params.p : ℚ) * params.q) * PowerSeries.X +
        PowerSeries.C ((params.p : ℚ) ^ 2 - 2 * params.q) := by
  let d : ℂ := ((params.p : ℂ) ^ 2 - 4 * params.q) ^ (2 : ℂ)⁻¹
  have hd : d ^ 2 = (params.p : ℂ) ^ 2 - 4 * params.q :=
    Complex.cpow_nat_inv_pow _ (n := 2) two_ne_zero
  let r : ℂ := ((params.p : ℂ) + d) / 2
  let s : ℂ := ((params.p : ℂ) - d) / 2
  have hsum : r + s = (params.p : ℂ) := by
    dsimp [r, s]
    ring
  have hprod : r * s = (params.q : ℂ) := calc
    r * s = ((params.p : ℂ) ^ 2 - d ^ 2) / 4 := by dsimp [r, s]; ring
    _ = (params.q : ℂ) := by rw [hd]; ring
  let A (t : ℂ) : PowerSeries ℂ := rescale t (map (Nat.castRingHom ℂ) catalanSeries)
  let B (t : ℂ) : PowerSeries ℂ := 1 - 2 * C t * X * A t
  have hB (t : ℂ) : B t ^ 2 = 1 - 4 * C t * X := by
    have hA : A t ^ 2 * (C t * X) + 1 = A t := by
      simpa only [RingHom.comp_apply, map_add, map_mul, map_pow, map_one, map_X, rescale_X]
        using congrArg ((rescale t).comp (map (Nat.castRingHom ℂ))) catalanSeries_sq_mul_X_add_one
    dsimp only [B]
    linear_combination 4 * C t * X * hA
  let F := map (Rat.castHom ℂ)
    (PowerSeries.mk (fun n => (catalan n : ℚ) * (MetaMathlibExt.lucasU params n : ℚ)))
  have hFA : (C r - C s) * F = A r - A s := by
    by_cases hrs : r = s
    · simp [hrs]
    ext n
    have hUn := (eq_div_iff (sub_ne_zero.mpr hrs)).mp
      ((MetaMathlibExt.lucas_binet_formulas_of_field params r s hsum hprod).1 hrs n).1
    simp only [F, A, sub_mul, map_sub, coeff_C_mul, coeff_map, coeff_mk, coeff_rescale,
      catalanSeries_coeff, map_mul, Rat.coe_castHom, Rat.cast_natCast, Rat.cast_intCast,
      Nat.coe_castRingHom]
    linear_combination (catalan n : ℂ) * hUn
  -- The normalized product of the two Catalan radicals is the prescribed inner square root.
  have hSsq : (B r * B s) ^ 2 = (map (Rat.castHom ℂ) S) ^ 2 := by
    rw [mul_pow, hB r, hB s, ← map_pow, hS]
    simp only [map_add, map_sub, map_mul, map_pow, map_one, map_C, map_X, Rat.coe_castHom,
      Rat.cast_intCast, ← hsum, ← hprod, map_ofNat]
    ring
  have hBS : B r * B s = map (Rat.castHom ℂ) S := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hSsq with h | h
    · exact h
    · have hmap0 : constantCoeff (map (Rat.castHom ℂ) S) = 1 := by
        rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply,
          hS0, map_one]
      have h0 := congrArg constantCoeff h
      norm_num [B, hmap0, constantCoeff_X] at h0
  have hlinear : (C r - C s) * (1 + 2 * (C r * C s) * X * F) = C r * B s - C s * B r := calc
    _ = C r - C s + 2 * (C r * C s) * X * ((C r - C s) * F) := by ring
    _ = _ := by rw [hFA]; dsimp only [B]; ring
  apply map_injective (Rat.castHom ℂ) Rat.cast_injective
  simp only [map_add, map_sub, map_mul, map_pow, map_one, map_neg, map_C, map_X, Rat.coe_castHom,
    Rat.cast_intCast, ← hsum, ← hprod, map_ofNat]
  calc
    _ = ((C r - C s) * (1 + 2 * (C r * C s) * X * F)) ^ 2 := by ring
    _ = (C r * B s - C s * B r) ^ 2 := by rw [hlinear]
    _ = C r ^ 2 * B s ^ 2 + C s ^ 2 * B r ^ 2 - 2 * (C r * C s) * (B r * B s) := by ring
    _ = _ := by rw [hB r, hB s, hBS]; ring

end MathlibExt.NumberTheory.Recurrences.KruchininPerminovaHadamardWanted
