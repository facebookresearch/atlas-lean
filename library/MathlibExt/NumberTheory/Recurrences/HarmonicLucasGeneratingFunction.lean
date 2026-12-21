/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.Harmonic.Defs
public import MathlibExt.NumberTheory.LucasSequence
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import MathlibExt.NumberTheory.Recurrences.LucasBinetFormula
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Generating function for harmonic numbers times a Lucas sequence

For integral Lucas parameters `P, Q` with `Q ≠ 0` and `P² - 4Q > 0`, the series
`∑ₙ Hₙ Uₙ(P, Q) xⁿ` converges near zero to the negative of the closed form `U₅` displayed in
Theorem 3 of Kruchinin and Perminova, with `a = P` and `b = -Q` (`hasSum_harmonic_mul_lucasU`).
The proof multiplies the logarithmic and geometric series to get
`∑ₙ Hₙ tⁿ = -log(1 - t) / (1 - t)` for `|t| < 1`, then applies Binet's formula at the two real
roots of `z² - P z + Q`.

## References

* V. V. Kruchinin and M. Y. Perminova, *Identities and Hadamard Product of the Generalized
  Fibonacci, Lucas, Catalan, and Harmonic Numbers*, Journal of Integer Sequences 28 (2025),
  Article 25.8.8, Theorem 3.
-/

namespace MathlibExt.NumberTheory.Recurrences.KruchininPerminovaHadamardWanted

open Finset

private theorem hasSum_log_series {t : ℝ} (ht : |t| < 1) :
    HasSum (fun n : ℕ ↦ t ^ n / n) (-Real.log (1 - t)) := by
  rw [← hasSum_nat_add_iff' 1]
  simpa using Real.hasSum_pow_div_log_of_abs_lt_one ht

private theorem harmonic_cauchy_coefficient (t : ℝ) (n : ℕ) :
    ∑ k ∈ range (n + 1), t ^ k / (k : ℝ) * t ^ (n - k) = (harmonic n : ℝ) * t ^ n := by
  calc
    _ = ∑ k ∈ range (n + 1), (k : ℝ)⁻¹ * t ^ n := by
      apply sum_congr rfl
      intro k hk
      rw [div_eq_mul_inv, mul_right_comm, ← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp
        (mem_range.mp hk)), mul_comm]
    _ = _ := by
      rw [← sum_mul, sum_range_succ']
      simp [harmonic]

private theorem hasSum_harmonic_pow {t : ℝ} (ht : |t| < 1) :
    HasSum (fun n : ℕ ↦ (harmonic n : ℝ) * t ^ n) (-Real.log (1 - t) / (1 - t)) := by
  have hlog := hasSum_log_series ht
  have hgeom := hasSum_geometric_of_abs_lt_one ht
  have hnorm : Summable (fun n : ℕ ↦ ‖t ^ n / (n : ℝ)‖) := by
    simpa [Real.norm_eq_abs, abs_div, abs_pow] using
      (hasSum_log_series (show |(|t|)| < 1 by simpa using ht)).summable
  have hg : Summable (fun n : ℕ ↦ ‖t ^ n‖) := by
    simpa [Real.norm_eq_abs, abs_pow] using summable_geometric_of_lt_one (abs_nonneg t) ht
  have h := hasSum_sum_range_mul_of_summable_norm hnorm hg
  rw [div_eq_mul_inv]
  simpa only [harmonic_cauchy_coefficient, hlog.tsum_eq, hgeom.tsum_eq] using h

private theorem root_log_identity (a b x : ℝ) (hab : a ≠ b)
    (ha : 0 < 1 - a * x) (hb : 0 < 1 - b * x) :
    (-Real.log (1 - a * x) / (1 - a * x) - -Real.log (1 - b * x) / (1 - b * x)) / (a - b) =
      -(((2 - (a + b) * x) / (a - b) *
          Real.log ((2 - (a - b) * x - (a + b) * x) / (2 + (a - b) * x - (a + b) * x)) +
        x * Real.log (1 - (a + b) * x + (a * b) * x ^ 2)) /
        (2 * (1 - (a + b) * x + (a * b) * x ^ 2))) := by
  have hq : 1 - (a + b) * x + a * b * x ^ 2 = (1 - a * x) * (1 - b * x) := by ring
  have hr : (2 - (a - b) * x - (a + b) * x) / (2 + (a - b) * x - (a + b) * x) =
      (1 - a * x) / (1 - b * x) := by
    rw [show 2 - (a - b) * x - (a + b) * x = 2 * (1 - a * x) by ring,
      show 2 + (a - b) * x - (a + b) * x = 2 * (1 - b * x) by ring]
    exact mul_div_mul_left _ _ (by norm_num)
  rw [hr, hq, Real.log_div ha.ne' hb.ne', Real.log_mul ha.ne' hb.ne']
  field_simp [sub_ne_zero.mpr hab, ha.ne', hb.ne']
  field_simp [show 1 - x * b ≠ 0 by simpa [mul_comm] using hb.ne']
  ring

private theorem hasSum_at_roots (params : MetaMathlibExt.LucasSequenceParams) (a b x : ℝ)
    (hs : a + b = params.p) (hp : a * b = params.q) (hab : a ≠ b)
    (ha : |a * x| < 1) (hb : |b * x| < 1) :
    HasSum (fun n : ℕ ↦ (harmonic n : ℝ) * (MetaMathlibExt.lucasU params n : ℝ) * x ^ n)
      ((-Real.log (1 - a * x) / (1 - a * x) - -Real.log (1 - b * x) / (1 - b * x)) /
        (a - b)) := by
  apply (((hasSum_harmonic_pow ha).sub (hasSum_harmonic_pow hb)).div_const (a - b)).congr_fun
  intro n
  rw [((MetaMathlibExt.lucas_binet_formulas_of_field params a b hs hp).1 hab n).1,
    mul_pow, mul_pow]
  ring

private theorem root_arg_lt_one {c M x : ℝ} (h : |c| ≤ M) (hx : |x| < 1 / (1 + M)) :
    |c * x| < 1 := by
  have hM : 0 ≤ M := (abs_nonneg c).trans h
  rw [abs_mul, mul_comm]
  exact (mul_le_mul_of_nonneg_left (by linarith : |c| ≤ 1 + M) (abs_nonneg x)).trans_lt
    ((lt_div_iff₀ (by positivity : 0 < 1 + M)).mp hx)

/-- **Theorem 3** (integer specialization, sign corrected):
with `a = P`, `b = -Q` (`Q ≠ 0`, as `LucasSequenceParams`
requires) and `a ^ 2 + 4 b > 0`, near `0`,
`∑_n H_n F_n x ^ n = -U₅(x)`, where
`U₅(x) = ((2 - a x) / √(a² + 4b) · log((2 - √(a² + 4b) x - a x) /
(2 + √(a² + 4b) x - a x)) + x log(1 - a x - b x²)) /
(2 (1 - a x - b x²))`.

Source: Vladimir V. Kruchinin and Maria Y. Perminova,
"Identities and Hadamard Product of the Generalized
Fibonacci, Lucas, Catalan, and Harmonic Numbers",
Journal of Integer Sequences 28 (2025), Article 25.8.8, Theorem 3 (`jis-2025-25.8.8-thm-3`). As
printed the
left factor is `log(x - 1) / (1 - x)`; read as
`log(1 - x) / (1 - x) = -H(x)` the printed identity is
`F(x) * (-H(x)) = U₅(x)`, which is stated here. The paper's
proof claims `∑ H_n F_n x ^ n = U₅(x)`, which is off by the
sign (for `a = b = 1`, `x = 0.1`: series `0.11943`,
`U₅ = -0.11943`); the paper's own evaluation
`∑ H_n F_n / 2 ^ n = 6 log(1 + φ) / √5 + 2 log 2` equals
`-U₅(1/2)`. The radius `r` is left existential; `a² + 4b > 0`
keeps the square root real. The coefficient of `x` in the series is `H₁ U₁ = 1`, whereas
the printed expression has coefficient `-1`. -/
public theorem hasSum_harmonic_mul_lucasU
    (params : MetaMathlibExt.LucasSequenceParams)
    (hdisc : 0 < params.p ^ 2 - 4 * params.q) :
    ∃ r > 0, ∀ x : ℝ, |x| < r →
      HasSum (fun n : ℕ => (harmonic n : ℝ) * (MetaMathlibExt.lucasU params n : ℝ) * x ^ n)
        (-(((2 - (params.p : ℝ) * x) / Real.sqrt ((params.p : ℝ) ^ 2 - 4 * params.q) *
              Real.log ((2 - Real.sqrt ((params.p : ℝ) ^ 2 - 4 * params.q) * x -
                  (params.p : ℝ) * x) /
                (2 + Real.sqrt ((params.p : ℝ) ^ 2 - 4 * params.q) * x -
                  (params.p : ℝ) * x)) +
            x * Real.log (1 - (params.p : ℝ) * x + (params.q : ℝ) * x ^ 2)) /
          (2 * (1 - (params.p : ℝ) * x + (params.q : ℝ) * x ^ 2)))) := by
  let d := Real.sqrt ((params.p : ℝ) ^ 2 - 4 * params.q)
  let a := ((params.p : ℝ) + d) / 2
  let b := ((params.p : ℝ) - d) / 2
  have hD : 0 < (params.p : ℝ) ^ 2 - 4 * params.q := by exact_mod_cast hdisc
  have hd : 0 < d := Real.sqrt_pos.mpr hD
  have hs : a + b = params.p := by dsimp [a, b]; ring
  have hp : a * b = params.q := by
    dsimp only [a, b]
    nlinarith [show d ^ 2 = (params.p : ℝ) ^ 2 - 4 * params.q from Real.sq_sqrt hD.le]
  have hdiff : a - b = d := by dsimp only [a, b]; ring
  have hab : a ≠ b := fun h ↦ hd.ne' (by simpa [h] using hdiff.symm)
  refine ⟨1 / (1 + max |a| |b|), by positivity, fun x hx ↦ ?_⟩
  have ha := root_arg_lt_one (le_max_left |a| |b|) hx
  have hb := root_arg_lt_one (le_max_right |a| |b|) hx
  have h := hasSum_at_roots params a b x hs hp hab ha hb
  rw [root_log_identity a b x hab (sub_pos.mpr ((le_abs_self _).trans_lt ha))
    (sub_pos.mpr ((le_abs_self _).trans_lt hb)), hs, hp, hdiff] at h
  exact h

end MathlibExt.NumberTheory.Recurrences.KruchininPerminovaHadamardWanted
