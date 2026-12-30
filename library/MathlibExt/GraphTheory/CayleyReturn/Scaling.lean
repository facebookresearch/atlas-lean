/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.CayleyReturn.Parameters
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Scale comparisons for the smoothing argument

The initial normalization and displacement estimates assume `Dimensions d p h` and
`Margins d p h q t l`. The comparison of the determinant bound with the mesh size additionally
assumes `t = 2^m`.
-/

public section

namespace MathlibExt.GraphTheory.CayleyReturn

variable {d p h q t l : ℕ}

/-- **Initial normalization.** Under `Margins d p h q t l` and `Dimensions d p h`, the initial
input bound `allowance q h 0` is at most `t^65`. -/
theorem Margins.allowance_le (hm : Margins d p h q t l) (D : Dimensions d p h) :
    allowance q h 0 ≤ (t : ℝ) ^ 65 := by
  have hq : 1 ≤ (q : ℝ) := by exact_mod_cast (show 1 ≤ q by have := hm.base; omega)
  have hc : (4:ℝ) ^ h ≤ t := by exact_mod_cast hm.mass.trans (hm.le D)
  have hp : (q : ℝ) ^ (2 ^ h : ℕ) = (t : ℝ) ^ 64 := by
    rw [D.depth, pow_mul, hm.size, Nat.cast_pow]
  unfold allowance
  rw [Nat.sub_zero]
  exact (mul_le_mul hc (pow_le_pow_right₀ hq (Nat.sub_le _ _)) (by positivity)
    (by positivity)).trans_eq (by rw [hp, ← pow_succ'])

/-- **Minor estimate at a dyadic scale.** Assume `Margins d p h q t l`, `Dimensions d p h`, and
`t = 2^m`. Then `d! * (2 * allowance q h 0)^d` divided by `((2^80)^d)^m` is strictly less than
`(1 / q^4)^d`. -/
theorem Margins.minor (hm : Margins d p h q t l) (D : Dimensions d p h)
    {m : ℕ} (ht : t = 2 ^ m) :
    d.factorial * (2 * allowance q h 0) ^ d / (((2:ℝ) ^ 80) ^ d) ^ m <
      (1 / ((q ^ 4 : ℕ) : ℝ)) ^ d := by
  have hq := hm.base
  have hqt := hm.le D
  have ht2 : (2:ℝ) ≤ t := by exact_mod_cast (show 2 ≤ t by omega)
  have ht1 : (1:ℝ) ≤ t := by linarith
  have hq' : (q:ℝ) ≤ t := by exact_mod_cast hqt
  have hfac : (d.factorial : ℝ) < (t : ℝ) ^ d :=
    lt_of_lt_of_le (by exact_mod_cast hm.det.trans_le hqt : (d.factorial : ℝ) < (t:ℝ))
      (le_self_pow₀ ht1 D.pos.ne')
  have he : (((2:ℝ) ^ 80) ^ d) ^ m = ((t:ℝ) ^ 80) ^ d := by
    rw [ht, Nat.cast_pow, Nat.cast_ofNat, pow_right_comm _ d m, pow_right_comm _ 80 m]
  rw [he, one_div_pow, div_lt_div_iff₀ (by positivity) (by positivity), one_mul,
    mul_assoc, ← mul_pow, Nat.cast_pow]
  have hle : 2 * allowance q h 0 * (q:ℝ) ^ 4 ≤ (t:ℝ) ^ 70 := by
    calc
      _ ≤ (t:ℝ) * (t:ℝ) ^ 65 * (t:ℝ) ^ 4 := by
        have ha : 0 ≤ allowance q h 0 := by unfold allowance; positivity
        gcongr
        exact hm.allowance_le D
      _ = _ := by ring
  have ha : 0 ≤ allowance q h 0 := by unfold allowance; positivity
  calc
    _ ≤ d.factorial * ((t:ℝ) ^ 70) ^ d := by gcongr
    _ < (t:ℝ)^d * ((t:ℝ) ^ 70) ^ d := by gcongr
    _ = ((t:ℝ) ^ 71)^d := by rw [← mul_pow, ← pow_succ']
    _ ≤ _ := pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ ht1 (by decide)) _

/-- **Final displacement estimate.** Under `Margins d p h q t l` and `Dimensions d p h`, the
displacement bound `1 / (2 * q^(2^h))` multiplied by the square of `t^30` is strictly less than
one. -/
theorem Margins.displacement (hm : Margins d p h q t l) (D : Dimensions d p h) :
    ((t ^ 30 : ℕ) : ℝ) * ((t ^ 30 : ℕ) * (1 / (2 * (q:ℝ) ^ (2 ^ h : ℕ)))) < 1 := by
  have ht : 1 < t := by have := hm.le D; have := hm.base; omega
  have ht' : 1 < (t:ℝ) := by exact_mod_cast ht
  have he : (q:ℝ) ^ (2 ^ h : ℕ) = (t:ℝ) ^ 64 := by
    rw [D.depth, pow_mul, hm.size, Nat.cast_pow]
  rw [he, ← mul_assoc, ← mul_div_assoc, mul_one, div_lt_one (by positivity), Nat.cast_pow,
    ← pow_add]
  linarith [pow_lt_pow_right₀ ht' (show 30 + 30 < 64 by decide),
    show 0 < (t:ℝ) ^ 64 by positivity]

end MathlibExt.GraphTheory.CayleyReturn
