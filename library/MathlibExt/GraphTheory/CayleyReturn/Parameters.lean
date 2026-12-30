/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.CayleyReturn.Chain
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Parameters for the one-scale estimate

There exist natural numbers `d, p, h` satisfying `Dimensions d p h`, independently of the group
and scale. For any such choice there is a threshold beyond which `q = 2^n`, `t = 2^(n*p)`, and
`l = 31 * (n*p)` satisfy `Margins d p h q t l`.
-/

public section

open Filter

namespace MathlibExt.GraphTheory.CayleyReturn

/-- The natural parameters satisfy `d > 0`, `((2^80)^d)^2 ≤ d!`, `6 * d * d < p`, and
`2^h = 64 * p`. -/
structure Dimensions (d p h : ℕ) : Prop where
  pos : 0 < d
  factorial : ((2 ^ 80 : ℕ) ^ d) ^ 2 ≤ d.factorial
  size : 6 * d * d < p
  depth : 2 ^ h = p * 64

/-- There exist natural numbers `d, p, h` with `d > 0`, `((2^80)^d)^2 ≤ d!`, `6 * d * d < p`,
and `2^h = 64 * p`. -/
theorem exists_dimensions : ∃ d p h, Dimensions d p h := by
  obtain ⟨M,hM⟩ : ∃ M : ℕ, 2 ^ 320 ≤ M := ⟨_,le_rfl⟩
  let d := M + M
  have hpos : 0 < M := lt_of_lt_of_le (by positivity) hM
  let m := 6*d*d
  refine ⟨d, 2^m, m+6, by unfold d; omega, ?_, Nat.lt_two_pow_self (n := m), ?_⟩
  · calc
      _ = (2 ^ 320 : ℕ) ^ M := by
        unfold d
        simp only [← pow_mul]
        congr 1; ring
      _ ≤ (M+1)^M := Nat.pow_le_pow_left (by omega) _
      _ ≤ M.factorial * (M+1)^M := Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)
      _ ≤ _ := Nat.factorial_mul_pow_le_factorial
  · rw [pow_add]; norm_num

/-- The scale satisfies `q > 4`, `h + 2 ≤ q`, `4^h ≤ q`, `d! < q`, `2 * (5^d * 5^d) ≤ q`,
`t = q^p`, and `20 * (4 + 2 * l)^(h+1) ≤ t`. -/
structure Margins (d p h q t l : ℕ) : Prop where
  base : 4 < q
  depth : h + 2 ≤ q
  mass : 4 ^ h ≤ q
  det : d.factorial < q
  mesh : 2 * (5 ^ d * 5 ^ d) ≤ q
  size : t = q ^ p
  conjugators : 20 * (4 + 2 * l) ^ (h + 1) ≤ t

variable {d p h q t l : ℕ}

/-- **Positive exponent.** Under `Dimensions d p h`, the exponent `p` is positive. -/
theorem Dimensions.p_pos (D : Dimensions d p h) : 0 < p := Nat.zero_lt_of_lt D.size

/-- If `Dimensions d p h` holds, there exists a threshold `n₀` such that for every natural
`n ≥ n₀`, `Margins d p h q t l` holds with `q = 2^n`, `t = 2^(n*p)`, and `l = 31 * (n*p)`. -/
theorem Dimensions.eventually (D : Dimensions d p h) :
    ∀ᶠ n : ℕ in atTop, Margins d p h (2 ^ n) (2 ^ (n * p)) (31 * (n * p)) := by
  let c := 4 + 62*p
  have ht := tendsto_pow_const_mul_const_pow_of_lt_one (h+1)
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have hlim := ht.const_mul ((20:ℝ) * (c:ℝ)^(h+1))
  rw [mul_zero] at hlim
  have hq := tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ))
  filter_upwards [eventually_ge_atTop 1, hq.eventually (eventually_gt_atTop 4),
    hq.eventually (eventually_ge_atTop (h+2)), hq.eventually (eventually_ge_atTop (4^h)),
    hq.eventually (eventually_gt_atTop d.factorial),
    hq.eventually (eventually_ge_atTop (2 * (5^d * 5^d))),
    hlim.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1))] with n hn h1 h2 h3 h4 h5 h6
  refine ⟨h1,h2,h3,h4,h5,pow_mul ..,?_⟩
  have hle : 4 + 2 * (31 * (n * p)) ≤ c*n := by unfold c; nlinarith
  have hlt : 20 * (c*n)^(h+1) < 2^n := by
    have he : (20:ℝ) * ((c:ℝ)*n)^(h+1) < 2^n := by
      rw [mul_pow]
      rw [one_div, inv_pow, ← mul_assoc, ← div_eq_mul_inv, div_lt_one (by positivity)] at h6
      simpa [mul_assoc] using h6
    exact_mod_cast he
  exact (Nat.mul_le_mul_left 20 (Nat.pow_le_pow_left hle _)).trans
    (hlt.le.trans (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right n D.p_pos)))

/-- **Scale comparison.** Under `Margins d p h q t l` and `Dimensions d p h`, the base `q` is at
most the scale `t`. -/
theorem Margins.le (hm : Margins d p h q t l) (D : Dimensions d p h) : q ≤ t := by
  rw [hm.size]; exact Nat.le_self_pow D.p_pos.ne' _

/-- Under `Margins d p h q t l` and `Dimensions d p h`, the number of `d × d` arrays with
entries in `Fin (2 * q^4 + 1)` is strictly less than `t`. -/
theorem Margins.codes (hm : Margins d p h q t l) (D : Dimensions d p h) :
    Fintype.card (Fin d → Fin d → Fin (2 * q ^ 4 + 1)) < t := by
  simp only [Fintype.card_fun, Fintype.card_fin]
  have hq := hm.base
  have he : 2*q^4 + 1 ≤ q^6 := by
    rw [show q^6 = q^4 * q^2 by ring]
    nlinarith [show 1 ≤ q^4 from one_le_pow₀ (by omega),
      Nat.mul_le_mul_left (q^4) (show 3 ≤ q^2 by nlinarith)]
  apply lt_of_le_of_lt (Nat.pow_le_pow_left (Nat.pow_le_pow_left he _) _)
  rw [← pow_mul, ← pow_mul, hm.size]
  exact Nat.pow_lt_pow_right (by omega) (by rw [← mul_assoc]; exact D.size)

/-- **Accumulated mesh error.** Under `Margins d p h q t l`, multiplying the mesh size `1 / q^4`
twice by `5^d` gives an error of at most `1 / (2 * q)`. -/
theorem Margins.error (hm : Margins d p h q t l) :
    (5:ℝ)^d * (5^d * (1 / ((q^4 : ℕ) : ℝ))) ≤ 1 / (2 * (q:ℝ)) := by
  have hq := hm.base
  have h : (2:ℝ) * (5^d * 5^d) ≤ q := by exact_mod_cast hm.mesh
  have h1 : 1 ≤ (q:ℝ) := by exact_mod_cast (show 1 ≤ q by omega)
  push_cast
  rw [← mul_assoc, ← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by positivity),
    one_mul, ← mul_assoc, mul_comm _ (2:ℝ)]
  exact (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (q:ℝ))).trans
    (by rw [← sq]; exact pow_le_pow_right₀ h1 (by decide))

end MathlibExt.GraphTheory.CayleyReturn
