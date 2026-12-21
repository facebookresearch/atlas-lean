/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Biophysics.Karma.Field
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Zero-current folds in the Karma voltage equation

With the gate frozen, zero current, positive integer exponent and nonnegative gate, we
classify the zeros of the dimensionless fast field on `0 ≤ E < 4` and determine the sign
of its voltage derivative. These are layer equilibria, not equilibria or orbits of the
coupled slow–fast system. Source: Gonzalez Herrero, Kuehn and Tsaneva-Atanasova (2021),
Theorem 3, equations (3.4)–(3.6), <https://doi.org/10.1007/s11538-021-00898-0>.
-/

namespace Domains.Biology.Biophysics.Karma

private theorem root_iff (M : ℕ) (n E : ℝ) :
    fastField M 0 n E = 0 ↔ E = 0 ∨ (3 - 2 * n ^ M) * (E * (1 - E / 4)) = 1 := by
  rw [show fastField M 0 n E = E * ((3 - 2 * n ^ M) * (E * (1 - E / 4)) - 1) by
    unfold fastField
    ring, mul_eq_zero, sub_eq_zero]

/-- For a natural exponent `M`, a real frozen gate `n` and a real voltage `0 ≤ E < 4`,
`fastField M 0 n E = 0` if and only if `E = 0`, or `0 < E` and
`n^M = 3/2 - 1/(2 * E * (1 - E/4))`. Equation (3.4) of Gonzalez Herrero et al. (2021)
writes the nonzero branch using an `M`-th root. This power relation does not require
`n ≥ 0` or `M > 0`, unlike the physical branch classification. -/
public theorem zeroCurrent_eq_zero_iff {M : ℕ} {n E : ℝ} (hE : 0 ≤ E) (h4 : E < 4) :
    fastField M 0 n E = 0 ↔ E = 0 ∨ 0 < E ∧ n ^ M = 3 / 2 - 1 / (2 * E * (1 - E / 4)) := by
  rw [root_iff]
  by_cases h : E = 0
  · simp [h]
  · have hpos : 0 < E := lt_of_le_of_ne hE (Ne.symm h)
    have hd : 0 < 2 * E * (1 - E / 4) := mul_pos (by linarith) (by linarith)
    simp only [h, false_or, hpos, true_and]
    constructor
    · intro hr
      have hr' : 1 / (2 * E * (1 - E / 4)) = 3 / 2 - n ^ M :=
        (div_eq_iff hd.ne').2 (by linear_combination -hr)
      linarith
    · intro hr
      have hr' : 1 = (3 / 2 - n ^ M) * (2 * E * (1 - E / 4)) :=
        (div_eq_iff hd.ne').1 (by linarith)
      linear_combination -hr'

/-- At zero current, for a positive integer exponent and `0 ≤ n < 1`, exactly two nonzero
voltages solve the frozen-gate equation: one lies strictly between 0 and 2 and the other
strictly between 2 and 4. Together with zero they exhaust even the real voltage line. -/
public theorem roots_of_gate_lt_one {M : ℕ} (hM : 0 < M) {n : ℝ} (hn : 0 ≤ n) (hn1 : n < 1) :
    ∃ L U : ℝ, 0 < L ∧ L < 2 ∧ 2 < U ∧ U < 4 ∧
      ∀ E : ℝ, fastField M 0 n E = 0 ↔ E = 0 ∨ E = L ∨ E = U := by
  let a := 3 - 2 * n ^ M
  have ha : 1 < a := by dsimp [a]; linarith [pow_lt_one₀ hn hn1 hM.ne']
  have ha0 : 0 < a := lt_trans zero_lt_one ha
  have hd : 0 < 4 - 4 / a := sub_pos.mpr ((div_lt_iff₀ ha0).2 (by linarith))
  let d := Real.sqrt (4 - 4 / a)
  have dp : 0 < d := Real.sqrt_pos.2 hd
  have dsq : d ^ 2 = 4 - 4 / a := Real.sq_sqrt hd.le
  have du : d < 2 := by nlinarith [div_pos (by norm_num : (0 : ℝ) < 4) ha0]
  refine ⟨2 - d, 2 + d, by linarith, by linarith, by linarith, by linarith, ?_⟩
  intro E
  rw [root_iff]
  apply or_congr_right
  change a * (E * (1 - E / 4)) = 1 ↔ _
  rw [← sub_eq_zero (a := E) (b := 2 - d), ← sub_eq_zero (a := E) (b := 2 + d), ← mul_eq_zero]
  have hquot := (div_mul_cancel₀ (4 : ℝ) ha0.ne')
  have hfac : a * ((E - (2 - d)) * (E - (2 + d))) = 4 - 4 * (a * (E * (1 - E / 4))) := by
    linear_combination -a * dsq + hquot
  constructor
  · intro h
    exact (mul_eq_zero.mp (show a * ((E - (2 - d)) * (E - (2 + d))) = 0 by
      rw [hfac, h]; norm_num)).resolve_left ha0.ne'
  · intro h
    rw [h, mul_zero] at hfac
    linarith

/-- At current `I = 0` and frozen gate `n = 1`, for every natural exponent `M` and real
voltage `E`, the field factors as `fastField M 0 1 E = -(E/4) * (E - 2)^2`. -/
public theorem fastField_gate_one (M : ℕ) (E : ℝ) : fastField M 0 1 E = -E / 4 * (E - 2) ^ 2 := by
  simp only [fastField, one_pow]
  ring

/-- At gate one and zero current, the resting branch and the double root are the entire
real zero set of the frozen-gate voltage equation. -/
public theorem roots_at_gate_one (M : ℕ) (E : ℝ) :
    fastField M 0 1 E = 0 ↔ E = 0 ∨ E = 2 := by
  rw [fastField_gate_one]
  simp [sub_eq_zero]

/-- Above gate one at zero current, with positive integer exponent, the only frozen-gate
root on `0 ≤ E < 4` is zero voltage. The upper bound on voltage matters. -/
public theorem roots_of_one_lt_gate {M : ℕ} (hM : 0 < M) {n E : ℝ} (hn : 1 < n)
    (hE : 0 ≤ E) (h4 : E < 4) : fastField M 0 n E = 0 ↔ E = 0 := by
  rw [root_iff]
  have hp := one_lt_pow₀ hn hM.ne'
  have hb : E * (1 - E / 4) ≤ 1 := by nlinarith [sq_nonneg (E - 2)]
  refine ⟨fun h => h.elim id (fun hr => ?_), Or.inl⟩
  by_contra hzero
  have hqpos : 0 < E * (1 - E / 4) := mul_pos (lt_of_le_of_ne hE (Ne.symm hzero)) (by linarith)
  have := mul_lt_mul_of_pos_right (show 3 - 2 * n ^ M < 1 by linarith) hqpos
  linarith

/-- Zero voltage is an attracting branch in the linear sign sense: at zero current its
fast voltage derivative is `-1` for every frozen gate and natural exponent. -/
public theorem deriv_at_zero (M : ℕ) (n : ℝ) : deriv (fastField M 0 n) 0 = -1 := by
  rw [(hasDerivAt_fastField_voltage ..).deriv]
  ring

/-- Fix any natural exponent `M` and real gate `n` at zero current. If the real voltage `E`
satisfies `0 < E < 4` and `fastField M 0 n E = 0`, then the voltage derivative at that root
is `deriv (fastField M 0 n) E = (1 - E/2)/(1 - E/4)`. -/
public theorem deriv_at_nonzero_root {M : ℕ} {n E : ℝ} (hE : 0 < E) (h4 : E < 4)
    (hr : fastField M 0 n E = 0) : deriv (fastField M 0 n) E = (1 - E / 2) / (1 - E / 4) := by
  have h := ((root_iff ..).1 hr).resolve_left hE.ne'
  rw [(hasDerivAt_fastField_voltage ..).deriv]
  apply (eq_div_iff (by linarith : 1 - E / 4 ≠ 0)).2
  linear_combination (2 - 3 * E / 4) * h

/-- At a zero-current frozen-gate root with `0 < E < 4`, the fast voltage derivative is
positive below two (repelling), zero at two, and negative above two (attracting). -/
public theorem deriv_signs_at_nonzero_root {M : ℕ} {n E : ℝ} (hE : 0 < E) (h4 : E < 4)
    (hr : fastField M 0 n E = 0) :
    (0 < deriv (fastField M 0 n) E ↔ E < 2) ∧ (deriv (fastField M 0 n) E = 0 ↔ E = 2) ∧
      (deriv (fastField M 0 n) E < 0 ↔ 2 < E) := by
  rw [deriv_at_nonzero_root hE h4 hr]
  have hd : 0 < 1 - E / 4 := by linarith
  rw [lt_div_iff₀ hd, div_eq_iff hd.ne', div_lt_iff₀ hd]
  simp only [zero_mul]
  constructor <;> [skip; constructor] <;> constructor <;> intro h <;> linarith

/-- At zero current, with positive integer exponent, voltage two and gate one are a
nondegenerate scalar-layer fold: the field and its voltage derivative vanish, the second
voltage derivative is `-1`, and the gate derivative is `-4M`, strictly negative. -/
public theorem fold_at_two_one {M : ℕ} (hM : 0 < M) :
    fastField M 0 1 2 = 0 ∧ deriv (fastField M 0 1) 2 = 0 ∧
      deriv (deriv (fastField M 0 1)) 2 = -1 ∧
      deriv (fun n => fastField M 0 n 2) 1 = -4 * (M : ℝ) ∧ -4 * (M : ℝ) < 0 := by
  have hv : deriv (fastField M 0 1) = fun E => -1 + (2 * E - 3 / 4 * E ^ 2) := by
    funext E
    rw [(hasDerivAt_fastField_voltage ..).deriv, one_pow]
    ring
  have hD := HasDerivAt.const_add (-1 : ℝ) ((HasDerivAt.const_mul 2 (hasDerivAt_id (2 : ℝ))).sub
    (HasDerivAt.const_mul (3 / 4 : ℝ) (hasDerivAt_pow 2 (2 : ℝ))))
  have hg : (fun n => fastField M 0 n 2) = fun n : ℝ => 4 - 4 * n ^ M := by
    funext n
    unfold fastField
    ring
  have hN := (hasDerivAt_const (1 : ℝ) (4 : ℝ)).sub
    (HasDerivAt.const_mul (4 : ℝ) (hasDerivAt_pow M (1 : ℝ)))
  rw [fastField_gate_one, hv, hg]
  refine ⟨by norm_num, by norm_num, ?_, ?_, ?_⟩
  · convert hD.deriv using 1 <;> norm_num
  · convert hN.deriv using 1
    simp
  · exact mul_neg_of_neg_of_pos (by norm_num) (by exact_mod_cast hM)

end Domains.Biology.Biophysics.Karma
