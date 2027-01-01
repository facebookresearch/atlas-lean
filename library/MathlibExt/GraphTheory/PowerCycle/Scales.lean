/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-!
# Scales for power cycles

The density deficit has exponent `a` just below one. Round the real root `n^(1-a)`
down to a power of two `y`, so each positive integer power of `y` is a target length.
The degree constant is chosen before the order of the graph is known.
-/

@[expose] public section

namespace MathlibExt.GraphTheory.PowerCycle

/-- Parameters at order `n`, cutoff `N`, degree constant `D` and deficit exponent `a`.
The root `x = n^(1-a)` lies between the power of two `y` and `2y`. The bounds on `c`
control the deletion budget, and the large-set power comparison starts at `m₀`. -/
structure Scale (N n D : ℕ) (a : ℝ) where
  y : ℕ
  m₀ : ℕ
  x : ℝ
  c : ℝ
  dyadic : ∃ k ≥ N, y = 2 ^ k
  big : 10000 ≤ y
  small : 2 ^ N ≤ m₀
  degree : 10000 * m₀ ≤ D
  exponent : 0.99999 ≤ a
  lt_one : a < 1
  root : (n : ℝ) ^ (1 - a) = x
  lower : (y : ℝ) ≤ x
  upper : x ≤ 2 * y
  coeff : c = (1 - (1 / 2 : ℝ) ^ (1 - a)) / 2
  budget : 100 ≤ c * y
  order : y ^ (50010 + 42000 * 2 ^ N) ≤ n
  log : n < 2 ^ (y ^ 2)
  large : ∀ m : ℕ, m₀ ≤ m → (8000 + (2 : ℝ) ^ N) ≤ (m : ℝ) ^ (0.005 : ℝ)

variable {N n D : ℕ} {a : ℝ}

private theorem threshold (N : ℕ) : ∃ m₀ : ℕ, 2 ^ N ≤ m₀ ∧
    ∀ m : ℕ, m₀ ≤ m → (8000 + (2 : ℝ) ^ N) ≤ (m : ℝ) ^ (0.005 : ℝ) := by
  let t := 8000 + 2 ^ N
  refine ⟨t ^ 200, le_trans (show 2 ^ N ≤ t by simp [t]) (Nat.le_self_pow (by decide) _), ?_⟩
  intro m h
  have h' : (t : ℝ) ^ 200 ≤ m := by exact_mod_cast h
  have z := Real.rpow_le_rpow (by positivity) h' (by norm_num : (0 : ℝ) ≤ 0.005)
  rw [← Real.rpow_natCast_mul (by positivity), show (↑(200 : ℕ) * 0.005 : ℝ) = 1 by norm_num,
    Real.rpow_one] at z
  simpa [t] using z

private theorem rounded {q M : ℕ} (hq : 0 < q) (hM : q ≤ M) (hn : (2 * M) ^ q ≤ n) :
    ∃ k : ℕ, M ≤ 2 ^ k ∧ ((2 ^ k : ℕ) : ℝ) ≤ (n : ℝ) ^ (q : ℝ)⁻¹ ∧
      (n : ℝ) ^ (q : ℝ)⁻¹ ≤ 2 * (2 ^ k : ℕ) ∧ (2 ^ k) ^ q ≤ n ∧ n < 2 ^ ((2 ^ k) ^ 2) := by
  have hp : 0 < M := hq.trans_le hM
  have hn' : 0 < n := lt_of_lt_of_le (by positivity) hn
  let k := Nat.log 2 n / q
  have h1 : (2 ^ k) ^ q ≤ n := by
    rw [← pow_mul]
    exact Nat.pow_le_of_le_log hn'.ne' (Nat.div_mul_le_self _ _)
  have h2 : n < (2 ^ (k + 1)) ^ q := by
    rw [← pow_mul]
    exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).trans_le
      (Nat.pow_le_pow_right (by decide) ((Nat.div_lt_iff_lt_mul hq).mp (Nat.lt_succ_self k)))
  have h3 : M ≤ 2 ^ k := by
    by_contra! h
    rw [pow_succ, mul_comm] at h2
    exact h2.not_ge ((Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 h.le) q).trans hn)
  refine ⟨k, h3, ?_, ?_, h1, ?_⟩
  · have t := Real.rpow_le_rpow (by positivity)
      (show ((2 ^ k : ℕ) : ℝ) ^ q ≤ n by exact_mod_cast h1)
      (by positivity : 0 ≤ (q : ℝ)⁻¹)
    rwa [Real.pow_rpow_inv_natCast (by positivity) hq.ne'] at t
  · rw [pow_succ, mul_comm] at h2
    have t := Real.rpow_le_rpow (by positivity)
      (show (n : ℝ) ≤ (2 * ((2 ^ k : ℕ) : ℝ)) ^ q by exact_mod_cast h2.le)
      (by positivity : 0 ≤ (q : ℝ)⁻¹)
    rwa [Real.pow_rpow_inv_natCast (by positivity) hq.ne'] at t
  · rw [← pow_mul] at h2
    rw [sq]
    exact h2.trans_le (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul Nat.lt_two_pow_self (hM.trans h3)))

/-- For any cutoff one can first fix a deficit exponent in `(0,1)` and a positive
integer `D`, then obtain all the scale bounds at every order `n` with `D < 2n`. -/
theorem exists_scale (N : ℕ) : ∃ (a : ℝ) (D : ℕ), 0 < a ∧ a < 1 ∧ 0 < D ∧
    ∀ n : ℕ, D < 2 * n → Nonempty (Scale N n D a) := by
  obtain ⟨m₀, hm, ht⟩ := threshold N
  let q := 10000000 * 2 ^ N
  have hpow : 0 < 2 ^ N := by positivity
  have hq : 10000000 ≤ q := by unfold q; omega
  have hqp : 0 < q := by omega
  have hqr : (10000000 : ℝ) ≤ q := by exact_mod_cast hq
  let a := 1 - (q : ℝ)⁻¹
  have ha : (0.99999 : ℝ) ≤ a := by
    have hh : (q : ℝ)⁻¹ ≤ 0.00001 := by rw [inv_le_iff_one_le_mul₀ (by positivity)]; linarith
    unfold a
    linarith
  have ha' : a < 1 := sub_lt_self _ (by positivity)
  let c := (1 - (1 / 2 : ℝ) ^ (1 - a)) / 2
  have hc : 0 < c := by
    have := Real.rpow_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) (sub_pos.mpr ha')
    unfold c
    linarith
  obtain ⟨l, hl⟩ := exists_nat_gt (100 / c)
  let M := q + l
  let D := 10000 * m₀ + 2 * (2 * M) ^ q
  refine ⟨a, D, by linarith, ha', by unfold D M; positivity, ?_⟩
  intro n hn
  have hm' : q ≤ M := Nat.le_add_right _ _
  obtain ⟨k, hy, hx, hx', hlow, hlog⟩ := rounded hqp hm' (n := n) (by unfold D at hn; omega)
  have hN : 2 ^ N ≤ 2 ^ k := le_trans (by unfold q; omega : 2 ^ N ≤ q) (hm'.trans hy)
  refine ⟨⟨2 ^ k, m₀, (n : ℝ) ^ (q : ℝ)⁻¹, c, ⟨k, (Nat.pow_le_pow_iff_right (by decide)).mp hN,
    rfl⟩, by omega, hm, Nat.le_add_right _ _, ha, ha', by simp [a], hx, hx', rfl, ?_, ?_,
    hlog, ht⟩⟩
  · have hy' : (l : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast (Nat.le_add_left l q).trans hy
    rw [mul_comm]
    exact (div_le_iff₀ hc).mp (hl.le.trans hy')
  · exact (Nat.pow_le_pow_right (by positivity) (show 50010 + 42000 * 2 ^ N ≤ q by
      unfold q; omega)).trans hlow

namespace Scale

variable (s : Scale N n D a)

/-- Positivity of the expansion coefficient from the scale budget. -/
theorem coeff_pos : 0 < s.c := by
  by_contra! h
  have := mul_nonpos_of_nonpos_of_nonneg h (Nat.cast_nonneg (α := ℝ) s.y)
  linarith [s.budget]

/-- A positive deficit exponent on this scale. -/
theorem exponent_pos (s : Scale N n D a) : 0 < a := by
  linarith [s.exponent]

/-- The real root is at least `10000`. -/
theorem root_large : 10000 ≤ s.x := by
  exact le_trans (by exact_mod_cast s.big : (10000 : ℝ) ≤ s.y) s.lower

/-- For `0 < m ≤ n/2`, the difference between `m^a` and `m/x` is at least `2 c m^a`. -/
theorem half {m : ℝ} (hm : 0 < m) (hn : 2 * m ≤ n) :
    s.c * m ^ a ≤ (m ^ a - m / s.x) / 2 := by
  have h := Real.rpow_le_rpow hm.le (show m ≤ 1 / 2 * (n : ℝ) by linarith)
    (sub_nonneg.mpr s.lt_one.le)
  rw [Real.mul_rpow (by norm_num) (by positivity), s.root] at h
  have hx : 0 < s.x := by linarith [s.root_large]
  have H := mul_le_mul_of_nonneg_left h (Real.rpow_pos_of_pos hm a).le
  rw [← Real.rpow_add hm, add_sub_cancel, Real.rpow_one] at H
  have H' : m / s.x ≤ m ^ a * (1 / 2 : ℝ) ^ (1 - a) := (div_le_iff₀ hx).mpr (by
    rwa [mul_assoc])
  rw [s.coeff]
  linarith

private theorem smallLoss {m p : ℝ} {b : ℕ} (hm : 0 < m) (hb : m ≤ (s.y : ℝ) ^ b)
    (hp : 0 ≤ p) (he : b * p ≤ 0.5) : 8 * (m / s.x) ≤ m ^ (1 - p) := by
  have hy : (10000 : ℝ) ≤ s.y := by exact_mod_cast s.big
  have hx : 0 < s.x := by linarith [s.lower]
  have h := Real.rpow_le_rpow hm.le hb hp
  rw [← Real.rpow_natCast_mul (by positivity)] at h
  have t := h.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) he)
  have hl : 8 ≤ (s.y : ℝ) ^ (0.5 : ℝ) := by
    have hl := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 8 ^ 2)
      (show (8 : ℝ) ^ 2 ≤ s.y by linarith) (by norm_num : (0 : ℝ) ≤ 0.5)
    rw [← Real.rpow_natCast_mul (by norm_num), show (↑(2 : ℕ) * 0.5 : ℝ) = 1 by norm_num,
      Real.rpow_one] at hl
    exact hl
  have hs := mul_le_mul hl t (by positivity) (by positivity)
  rw [← Real.rpow_add (by positivity), show (0.5 : ℝ) + 0.5 = 1 by norm_num, Real.rpow_one] at hs
  rw [Real.rpow_sub hm, Real.rpow_one]
  have := hs.trans s.lower
  field_simp
  nlinarith

/-- For `0 < m ≤ y^41000`, the power `m^a` is at least `2m/x`. -/
theorem tiny {m : ℝ} (hm : 0 < m) (hb : m ≤ (s.y : ℝ) ^ 41000) :
    2 * (m / s.x) ≤ m ^ a := by
  have h := s.smallLoss hm hb (sub_nonneg.mpr s.lt_one.le) (by
    push_cast
    linarith [s.exponent])
  rw [sub_sub_cancel] at h
  linarith [Real.rpow_pos_of_pos hm a]

/-- For `m₀ ≤ m ≤ y^2100`, the sum of `1000 m^0.99`, `2^N` and `m/x`, multiplied
by `m`, is strictly less than `m^(2a)/2`. -/
theorem deficit {m : ℕ} (hl : s.m₀ ≤ m) (hu : m ≤ s.y ^ 2100) :
    (m : ℝ) * (1000 * (m : ℝ) ^ (0.99 : ℝ) + 2 ^ N + m / s.x) <
      (m : ℝ) ^ (2 * a) / 2 := by
  have h1 : (1 : ℝ) ≤ m := by
    exact_mod_cast (Nat.one_le_pow N 2 (by decide)).trans (s.small.trans hl)
  have hm : 0 < (m : ℝ) := by linarith
  have ht := s.smallLoss hm (by exact_mod_cast hu : (m : ℝ) ≤ (s.y : ℝ) ^ 2100)
    (show 0 ≤ 1 - (2 * a - 1) by linarith [s.lt_one]) (by push_cast; linarith [s.exponent])
  rw [sub_sub_cancel] at ht
  have h := mul_le_mul_of_nonneg_right (s.large m hl)
    (Real.rpow_pos_of_pos hm (0.99 : ℝ)).le
  rw [← Real.rpow_add hm] at h
  have hz := h.trans (Real.rpow_le_rpow_of_exponent_le h1
    (show 0.005 + (0.99 : ℝ) ≤ 2 * a - 1 by linarith [s.exponent]))
  have h2 := mul_le_mul_of_nonneg_left (Real.one_le_rpow h1 (by norm_num : (0 : ℝ) ≤ 0.99))
    (by positivity : (0 : ℝ) ≤ 2 ^ N)
  have h3 : 8 * (2 : ℝ) ^ N ≤ (m : ℝ) ^ (2 * a - 1) := by
    have hm' : (8 : ℝ) ≤ (m : ℝ) ^ (0.99 : ℝ) := by
      have := (s.large m hl).trans (Real.rpow_le_rpow_of_exponent_le h1 (by norm_num :
        (0.005 : ℝ) ≤ 0.99))
      linarith [show (0 : ℝ) ≤ 2 ^ N by positivity]
    linarith [mul_le_mul_of_nonneg_left hm' (by positivity : (0 : ℝ) ≤ 2 ^ N)]
  rw [show 2 * a = 1 + (2 * a - 1) by ring, Real.rpow_add hm, Real.rpow_one, mul_div_assoc]
  apply mul_lt_mul_of_pos_left _ hm
  linarith [Real.rpow_pos_of_pos hm (2 * a - 1)]

set_option exponentiation.threshold 1000 in
/-- With `P = y^250` and `R = y^60`, the open budget `y^700 + 10PR` is at most
`c (y^1000 - 1)^a / 2`, and the closing budget `10PR` is at most `c (y^700 - 1)^a / 2`. -/
theorem budgets :
    ((s.y ^ 700 + 10 * s.y ^ 250 * s.y ^ 60 : ℕ) : ℝ) ≤
      s.c * ((s.y ^ 1000 - 1 : ℕ) : ℝ) ^ a / 2 ∧
    ((10 * s.y ^ 250 * s.y ^ 60 : ℕ) : ℝ) ≤ s.c * ((s.y ^ 700 - 1 : ℕ) : ℝ) ^ a / 2 := by
  have hy : 1 < s.y := by have := s.big; omega
  have hy' : (1 : ℝ) ≤ s.y := by exact_mod_cast hy.le
  have cover (b j : ℕ) (h : (b : ℝ) + 1 ≤ (j : ℝ) * a) :
      11 * (s.y : ℝ) ^ b ≤ s.c * ((s.y ^ (j+1) - 1 : ℕ) : ℝ) ^ a / 2 := by
    have hsub : s.y ^ j ≤ s.y ^ (j+1) - 1 := by
      have : s.y ^ j < s.y ^ (j + 1) := Nat.pow_lt_pow_right hy (Nat.lt_succ_self j)
      omega
    have hpow : (s.y : ℝ) ^ b * s.y ≤ ((s.y ^ (j+1) - 1 : ℕ) : ℝ) ^ a := by
      rw [← pow_succ, ← Real.rpow_natCast, Nat.cast_succ]
      apply (Real.rpow_le_rpow_of_exponent_le hy' h).trans
      rw [Real.rpow_natCast_mul (by positivity)]
      exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hsub) s.exponent_pos.le
    have hb := mul_le_mul_of_nonneg_right s.budget (by positivity : 0 ≤ (s.y : ℝ) ^ b)
    linarith only [hb, mul_le_mul_of_nonneg_left hpow s.coeff_pos.le,
      show 0 ≤ (s.y : ℝ) ^ b by positivity]
  have hq : 10 * s.y ^ 250 * s.y ^ 60 = 10 * s.y ^ 310 := by rw [mul_assoc, ← pow_add]
  rw [hq]
  have h := Nat.pow_le_pow_right (Nat.zero_lt_of_lt hy) (by decide : 310 ≤ 700)
  constructor
  · refine le_trans ?_ (cover 700 999 (by push_cast; linarith [s.exponent]))
    exact_mod_cast (show s.y ^ 700 + 10 * s.y ^ 310 ≤ 11 * s.y ^ 700 by omega)
  · refine le_trans ?_ (cover 310 699 (by push_cast; linarith [s.exponent]))
    exact_mod_cast (show 10 * s.y ^ 310 ≤ 11 * s.y ^ 310 by omega)

end Scale
end MathlibExt.GraphTheory.PowerCycle
