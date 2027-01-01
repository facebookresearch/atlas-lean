/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.TriangleRamseyMinimal.Scales
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith

/-!
# Uniform bounds for one round

The one-step estimates use powers of the root parameter divided by the time
denominator. Normalizing a count by the next open fraction or its square
costs at most two powers in a jump and four in a second moment.
-/

@[expose] public noncomputable section

namespace MathlibExt.Combinatorics.TriangleRamseyMinimal

namespace Scale

variable (s : Scale) {i a b : ℕ} {x y u r : ℝ}

/-- A power allowance for a single step. -/
def unit (a : ℕ) : ℝ := (s.m : ℝ) ^ a / s.N

/-- Reciprocal power used as a slope in the charge. -/
def slope (a : ℕ) : ℝ := 1 / (s.m : ℝ) ^ a

/-- Acceptance mass per currently open pair. -/
def pick (i : ℕ) : ℝ := 1 / (s.N * s.q i)

theorem pick_pos (i : ℕ) : 0 < s.pick i :=
  one_div_pos.mpr (mul_pos s.N_pos (s.q_pos i))

theorem k_pos : 0 < (s.k : ℝ) := (pow_pos s.m_pos _).trans_le s.k_low

theorem unit_pos (a : ℕ) : 0 < s.unit a := div_pos (pow_pos s.m_pos _) s.N_pos

theorem slope_pos (a : ℕ) : 0 < s.slope a := one_div_pos.mpr (pow_pos s.m_pos _)

theorem slope_anti (hab : a ≤ b) : s.slope b ≤ s.slope a :=
  one_div_le_one_div_of_le (pow_pos s.m_pos _) (pow_le_pow_right₀ s.m_one hab)

theorem slope_tiny (ha : 1 ≤ a) : s.slope a ≤ 1 / 100 := by
  refine (s.slope_anti ha).trans ?_
  rw [slope, pow_one]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith [s.big])

theorem unit_mono (hab : a ≤ b) : s.unit a ≤ s.unit b :=
  div_le_div_of_nonneg_right (pow_le_pow_right₀ s.m_one hab) s.N_pos.le

theorem unit_le_one (ha : a ≤ 300) : s.unit a ≤ 1 := by
  rw [unit, div_le_iff₀ s.N_pos, one_mul, s.N_eq]
  exact pow_le_pow_right₀ s.m_one ha

theorem unit_absorb (hab : a < b) {c : ℝ} (hc : c ≤ 10 ^ 24) :
    c * s.unit a ≤ s.unit b := by
  rw [unit, unit, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (s.absorb hc hab) s.N_pos.le

theorem unit_mul (a b : ℕ) : s.unit a * (s.m : ℝ) ^ b = s.unit (a + b) := by
  rw [unit, unit, div_mul_eq_mul_div, pow_add]

theorem unit_slope (a b : ℕ) : s.slope a * s.unit (a + b) = s.unit b := by
  have := s.m_pos
  rw [slope, unit, unit, pow_add]
  field_simp

theorem rate_unit : s.rate ≤ s.unit 52 := by
  apply div_le_div_of_nonneg_right _ s.N_pos.le
  exact (mul_le_mul_of_nonneg_left s.d_high (by norm_num : (0 : ℝ) ≤ 16)).trans
    (s.absorb (by norm_num) (by decide))

theorem pick_unit (hi : i ≤ s.steps) : s.pick i ≤ s.unit 1 := by
  rw [pick, unit, pow_one, div_le_div_iff₀ (mul_pos s.N_pos (s.q_pos i)) s.N_pos]
  have h := (div_le_iff₀ s.m_pos).mp (s.q_lower hi)
  linarith [mul_le_mul_of_nonneg_left h s.N_pos.le]

theorem survival (hi : i ≤ s.steps) : s.slope 2 ≤ s.q i :=
  (s.slope_anti (show 1 ≤ 2 by decide)).trans (by simpa [slope] using s.q_lower hi)

theorem survival_sq (hi : i ≤ s.steps) : s.slope 2 ≤ s.q i ^ 2 := by
  simpa [slope, div_pow] using pow_le_pow_left₀ (one_div_pos.mpr s.m_pos).le (s.q_lower hi) 2

theorem scaled_unit (hr : s.slope 2 ≤ r) (hab : a + 2 ≤ b) : s.unit a ≤ s.unit b * r := by
  rw [← s.unit_slope 2 a, mul_comm]
  exact mul_le_mul (s.unit_mono (by omega)) hr (s.slope_pos _).le (s.unit_pos _).le

theorem jump (hr : s.slope 2 ≤ r) (hθ : 40 ≤ b) (hx : x ≤ 1) :
    s.slope b * (x + 1) ≤ r := by
  refine le_trans (mul_le_mul_of_nonneg_left (show x + 1 ≤ 2 by linarith)
    (s.slope_pos b).le) (le_trans ?_ hr)
  rw [slope, slope, div_mul_eq_mul_div,
    div_le_div_iff₀ (pow_pos s.m_pos _) (pow_pos s.m_pos _), one_mul, one_mul]
  exact s.absorb (by norm_num) (by omega)

theorem moment (ha : a ≤ 300) (hr : s.slope 2 ≤ r) (hx : 0 ≤ x)
    (hx' : x ≤ s.unit a) (hy : y ≤ s.unit a) (hu : u ≤ s.unit a) :
    3 * (x ^ 2 + y + u) ≤ s.unit (a + 5) * r ^ 2 := by
  have hsq := mul_le_mul_of_nonneg_right (hx'.trans (s.unit_le_one ha)) hx
  have h1 : 3 * (x ^ 2 + y + u) ≤ s.unit (a + 1) :=
    le_trans (by linarith : 3 * (x ^ 2 + y + u) ≤ 9 * s.unit a)
      (s.unit_absorb (by omega) (by norm_num))
  have h2 := s.scaled_unit (a := a + 1) (b := a + 3) hr (by omega)
  rw [sq r, ← mul_assoc]
  exact (h1.trans h2).trans
    (mul_le_mul_of_nonneg_right (s.scaled_unit hr (by omega)) ((s.slope_pos _).le.trans hr))

theorem rate_mass : (s.n : ℝ) ^ 2 * s.rate ≤ 1 := by
  rw [mul_comm, s.size, ← pow_mul]
  exact (mul_le_mul_of_nonneg_right s.rate_unit (by positivity)).trans
    ((s.unit_mul 52 200).le.trans (s.unit_le_one (by decide)))

theorem small_count (hx : x ≤ s.n) : x ≤ (s.m : ℝ) ^ 102 := by
  rw [s.size] at hx
  exact hx.trans (pow_le_pow_right₀ s.m_one (by decide))

theorem small_set (hx : x ≤ (s.k : ℝ) ^ 2) : x ≤ (s.m : ℝ) ^ 102 := by
  have := pow_le_pow_left₀ (Nat.cast_nonneg _) s.high 2
  rw [← pow_mul] at this
  exact hx.trans this

theorem loss_rate (hx : x ≤ (s.m : ℝ) ^ 102) : s.rate * x ≤ s.unit 154 :=
  (mul_le_mul_of_nonneg_left hx s.rate_pos.le).trans
    ((mul_le_mul_of_nonneg_right s.rate_unit (by positivity)).trans_eq (s.unit_mul 52 102))

theorem star_second (hx : x ≤ s.n) :
    (2 * (2 * (3 * s.d) + 1)) * (2 * s.rate * x) ≤ s.unit 215 := by
  have h : 2 * (2 * (3 * (s.d : ℝ)) + 1) ≤ 14 * (s.m : ℝ) ^ 51 := by
    linarith [s.d_high, one_le_pow₀ (n := 51) s.m_one]
  have hm := s.loss_rate (s.small_count hx)
  have hb : (2 * (2 * (3 * (s.d : ℝ)) + 1)) * (2 * s.rate * x) ≤
      28 * (s.unit 154 * (s.m : ℝ) ^ 51) := by
    linarith [mul_le_mul_of_nonneg_left hm
        (show 0 ≤ 2 * (2 * (3 * (s.d : ℝ)) + 1) by positivity),
      mul_le_mul_of_nonneg_right h (s.unit_pos 154).le]
  rw [s.unit_mul] at hb
  exact hb.trans (s.unit_absorb (by decide) (by norm_num))

theorem both_drift (hi : i < s.steps) (hx : x ≤ s.n) :
    s.pick i * ((s.m : ℝ) ^ 5 + 2) * x ≤ s.unit 120 * s.q (i + 1) ^ 2 := by
  have ht : (s.m : ℝ) ^ 5 + 2 ≤ 3 * (s.m : ℝ) ^ 5 := by
    linarith [one_le_pow₀ (n := 5) s.m_one]
  calc
    _ ≤ s.unit 1 * (3 * (s.m : ℝ) ^ 5) * (s.m : ℝ) ^ 102 := by
      have hp := s.pick_pos i
      have hu := s.unit_pos 1
      have h1 := s.pick_unit hi.le
      have h2 := s.small_count hx
      exact (mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ s.pick i *
        ((s.m : ℝ) ^ 5 + 2))).trans (by gcongr)
    _ = 3 * s.unit (1 + 5 + 102) := by rw [← s.unit_mul, ← s.unit_mul]; ring
    _ ≤ s.unit 118 := s.unit_absorb (by decide) (by norm_num)
    _ ≤ _ := s.scaled_unit (s.survival_sq hi) (by decide)

theorem mixed_drift (hi : i < s.steps) :
    s.pick i * (2 * s.n * s.q i ^ 2) + s.pick i * (4 * s.d) ≤
      (3 * s.n / s.N) * s.q (i + 1) := by
  have h1 : 8 * (s.d : ℝ) ≤ (s.n : ℝ) * s.q i ^ 2 := by
    have h2 := s.absorb (a := 51) (b := 98) (c := 8) (by norm_num) (by decide)
    calc
      _ ≤ (s.m : ℝ) ^ 98 := (mul_le_mul_of_nonneg_left s.d_high (by norm_num)).trans h2
      _ = (s.n : ℝ) * s.slope 2 := by
        have := s.m_pos
        rw [s.size, slope]
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (s.survival_sq hi.le) (Nat.cast_nonneg _)
  have hq := s.q_pos i
  have hN := s.N_pos
  rw [pick, show s.q (i + 1) = s.q i * (1 - s.rate) by rw [q, q, pow_succ]]
  field_simp
  linarith [mul_le_mul_of_nonneg_left s.rate_small.le
    (show 0 ≤ (s.n : ℝ) * s.q i ^ 2 by positivity), s.d_pos]

theorem mixed_rate (hx : x ≤ 4 * s.d) : s.rate * x ≤ s.unit 104 := by
  calc
    _ ≤ s.unit 52 * (4 * (s.m : ℝ) ^ 51) := by
      refine (mul_le_mul_of_nonneg_left hx s.rate_pos.le).trans ?_
      have := s.unit_pos 52
      gcongr
      · exact s.rate_unit
      · exact s.d_high
    _ = 4 * s.unit (52 + 51) := by rw [← s.unit_mul]; ring
    _ ≤ _ := s.unit_absorb (by decide) (by norm_num)

theorem mixed_second (hx : x ≤ 4 * s.d) :
    ((s.m : ℝ) ^ 5 + 2) * (s.rate * x) ≤ s.unit 120 := by
  have hm := s.mixed_rate hx
  have ht : (s.m : ℝ) ^ 5 + 2 ≤ 3 * (s.m : ℝ) ^ 5 := by
    linarith [one_le_pow₀ (n := 5) s.m_one]
  refine le_trans ?_ (s.unit_absorb (a := 104 + 5) (by decide) (by norm_num : (3 : ℝ) ≤ 10 ^ 24))
  rw [← s.unit_mul]
  linarith [mul_le_mul_of_nonneg_left hm (show 0 ≤ (s.m : ℝ) ^ 5 + 2 by positivity),
    mul_le_mul_of_nonneg_right ht (s.unit_pos 104).le]

theorem common_drift (hi : i ≤ s.steps) : s.pick i * (6 * s.d) ≤ s.unit 53 := by
  calc
    _ ≤ s.unit 1 * (6 * (s.m : ℝ) ^ 51) := by
      have := s.unit_pos 1
      gcongr
      · exact s.pick_unit hi
      · exact s.d_high
    _ = 6 * s.unit (1 + 51) := by rw [← s.unit_mul]; ring
    _ ≤ _ := s.unit_absorb (by decide) (by norm_num)

theorem set_second (hi : i ≤ s.steps) (hx : x ≤ (s.k : ℝ) ^ 2)
    (hy : y ≤ s.k) (hy' : 0 ≤ y) :
    s.pick i * (3 * (y ^ 2 + 2 * y * (y * (3 * s.d + y * (s.m : ℝ) ^ 5)))) +
      s.rate * x ≤ s.unit 170 := by
  have h := hy.trans s.high
  have he : 3 * (s.d : ℝ) + y * (s.m : ℝ) ^ 5 ≤ 4 * (s.m : ℝ) ^ 56 := by
    have hd := s.d_high.trans (pow_le_pow_right₀ s.m_one (show 51 ≤ 56 by decide))
    have hu := mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (s.m : ℝ) ^ 5)
    rw [← pow_add] at hu
    norm_num at hu
    linarith
  have hh := (pow_le_pow_left₀ hy' h 2).trans_eq (pow_mul (s.m : ℝ) 51 2).symm
  have hm : y ^ 2 + 2 * y * (y * (3 * s.d + y * (s.m : ℝ) ^ 5)) ≤
      9 * (s.m : ℝ) ^ 158 := by
    have ha := mul_le_mul_of_nonneg_right he (sq_nonneg y)
    have hb := mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ (s.m : ℝ) ^ 56)
    have hc := hh.trans (pow_le_pow_right₀ s.m_one (show 51 * 2 ≤ 158 by decide))
    norm_num at hb
    linarith
  have hd := s.loss_rate (s.small_set hx)
  have hp := mul_le_mul_of_nonneg_left hm (s.pick_pos i).le
  have hu := mul_le_mul_of_nonneg_right (s.pick_unit hi) (by positivity : 0 ≤ (s.m : ℝ) ^ 158)
  rw [s.unit_mul] at hu
  linarith only [hd, hp, hu, s.unit_mono (show 154 ≤ 159 by decide),
    s.unit_absorb (show 159 < 170 by decide) (by norm_num : (28 : ℝ) ≤ 10 ^ 24)]

theorem cut_jump (hi : i ≤ s.steps) :
    s.slope 40 * (2 * (s.m : ℝ) ^ 30 + 1) ≤ s.q i := by
  refine le_trans ?_ (s.survival hi)
  rw [slope, slope, div_mul_eq_mul_div, one_mul, one_div,
    div_le_iff₀ (pow_pos s.m_pos _), inv_mul_eq_div,
    le_div_iff₀ (pow_pos s.m_pos _)]
  have hh : 2 * (s.m : ℝ) ^ 30 + 1 ≤ 3 * (s.m : ℝ) ^ 30 := by
    linarith [one_le_pow₀ (n := 30) s.m_one]
  refine (mul_le_mul_of_nonneg_right hh (by positivity)).trans ?_
  rw [mul_assoc, ← pow_add]
  exact s.absorb (by norm_num) (by decide)

/-- A linear threshold with initial offset `R` above `base` and one-step
allowance `u + θ * v`. -/
def line (i : ℕ) (base R θ u v : ℝ) : ℝ := base + R + i * (u + θ * v)

theorem line_step (i : ℕ) (base R θ u v : ℝ) :
    line i base R θ u v + (u + θ * v) ≤ line (i + 1) base R θ u v := by
  unfold line
  push_cast
  exact le_of_eq (by ring)

private theorem prefix_unit (hi : i ≤ s.steps) {c : ℝ} (hc : c ≤ 10 ^ 24)
    (ha : a + 51 < b + 100) : c * (i * s.unit a) ≤ (s.m : ℝ) ^ b := by
  have h : (i : ℝ) ≤ s.steps := by exact_mod_cast hi
  have hu : (i : ℝ) * s.unit a ≤ s.d * (s.m : ℝ) ^ a / s.n := by
    refine (mul_le_mul_of_nonneg_right h (s.unit_pos a).le).trans_eq ?_
    rw [s.steps_eq, unit, N]
    have := s.n_pos
    field_simp
  by_cases hn : 0 ≤ c
  · refine (mul_le_mul_of_nonneg_left hu hn).trans ?_
    rw [← mul_div_assoc, div_le_iff₀ s.n_pos, s.size, ← pow_add]
    refine le_trans ?_ (s.absorb hc ha)
    rw [pow_add]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right s.d_high (by positivity)).trans_eq (mul_comm _ _)) hn
  · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hn)
      (mul_nonneg (Nat.cast_nonneg _) (s.unit_pos _).le)).trans (by positivity)

theorem open_limit (hi : i ≤ s.steps) :
    line i s.n (s.n / 3) (s.slope 85) (s.unit 120) (s.unit 220) ≤ 2 * s.n := by
  have h := s.prefix_unit (a := 135) (b := 100) hi (by norm_num : (4 : ℝ) ≤ 10 ^ 24)
    (by decide)
  have hu := mul_le_mul_of_nonneg_left (s.unit_mono (show 120 ≤ 135 by decide))
    (Nat.cast_nonneg (α := ℝ) i)
  rw [line, s.unit_slope 85 135, s.size]
  linarith [s.n_pos, s.size]

theorem set_limit (hi : i ≤ s.steps) (x : ℝ) :
    line i x ((s.k : ℝ) ^ 2 / 200) (s.slope 40) 0 (s.unit 175) ≤ x + (s.k : ℝ) ^ 2 / 100 := by
  have h := s.prefix_unit (a := 135) (b := 100) hi
    (by norm_num : (200 : ℝ) ≤ 10 ^ 24) (by decide)
  have hu := pow_le_pow_left₀ (by positivity) s.k_low 2
  rw [← pow_mul, show 50 * 2 = 100 by rfl] at hu
  rw [line, s.unit_slope 40 135]
  linarith

theorem common_limit (hi : i ≤ s.steps) :
    line i 0 ((s.m : ℝ) ^ 5 / 3) (s.slope 2) (s.unit 53) (s.unit 53) ≤ (s.m : ℝ) ^ 5 := by
  have h := s.prefix_unit (a := 53) (b := 5) hi (by norm_num : (3 : ℝ) ≤ 10 ^ 24) (by decide)
  have hu := mul_le_mul_of_nonneg_right (s.slope_tiny (show 1 ≤ 2 by decide))
    (mul_nonneg (Nat.cast_nonneg (α := ℝ) i) (s.unit_pos 53).le)
  rw [line]
  linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) i) (s.unit_pos 53).le]

private theorem prefix_degree (hi : i ≤ s.steps) {c : ℝ} (hc : 0 ≤ c) :
    (i : ℝ) * (c * s.n / s.N) ≤ c * s.d := by
  have h : (i : ℝ) ≤ s.steps := by exact_mod_cast hi
  have := s.N_pos
  refine (mul_le_mul_of_nonneg_right h (by positivity)).trans_eq ?_
  have := s.n_pos
  rw [s.steps_eq, N]
  field_simp

theorem degree_limit (hi : i ≤ s.steps) :
    line i 0 (s.d / 3) (s.slope 2) (2 * s.n / s.N) (2 * s.n / s.N) ≤ 3 * s.d := by
  have h := s.prefix_degree hi (by norm_num : (0 : ℝ) ≤ 2)
  have := s.N_pos
  have hu := mul_le_mul_of_nonneg_right (s.slope_tiny (show 1 ≤ 2 by decide))
    (show 0 ≤ (i : ℝ) * (2 * s.n / s.N) by positivity)
  rw [line]
  linarith [s.d_pos]

theorem mixed_limit (hi : i ≤ s.steps) :
    line i 0 (s.d / 3) (s.slope 40) (3 * s.n / s.N) (s.unit 125) ≤ 4 * s.d := by
  have h := s.prefix_unit (a := 85) (b := 50) hi
    (by norm_num : (2 : ℝ) ≤ 10 ^ 24) (by decide)
  rw [line, s.unit_slope 40 85]
  linarith [s.prefix_degree hi (by norm_num : (0 : ℝ) ≤ 3), s.low, s.d_pos]

theorem kept_limit (hi : i ≤ s.steps) :
    line i 0 (s.p * (s.k : ℝ) ^ 2) (1 / 2) ((s.k : ℝ) ^ 2 / s.N)
      ((s.k : ℝ) ^ 2 / s.N) ≤ 4 * s.p * (s.k : ℝ) ^ 2 := by
  have := s.N_pos
  have h := mul_le_mul_of_nonneg_right (show (i : ℝ) ≤ s.steps by exact_mod_cast hi)
    (show 0 ≤ (s.k : ℝ) ^ 2 / s.N by positivity)
  have hp : 0 ≤ s.p := (div_pos s.d_pos s.n_pos).le
  rw [line]
  rw [show (s.steps : ℝ) * ((s.k : ℝ) ^ 2 / s.N) = s.p * (s.k : ℝ) ^ 2 by
    rw [← s.steps_div]; ring] at h
  linarith [mul_nonneg hp (sq_nonneg (s.k : ℝ))]

theorem k_large : 20 ≤ (s.k : ℝ) := by
  have h := pow_le_pow_right₀ s.m_one (show 1 ≤ 50 by decide)
  rw [pow_one] at h
  linarith [s.big, s.k_low]

theorem cut_room :
    s.k + (s.m ^ 22) ^ 2 * s.m ^ 5 < s.m ^ 22 * s.m ^ 30 ∧
    2 * (s.k / 4) + (s.m ^ 22) ^ 2 * s.m ^ 5 + 3 * s.d ≤ s.k := by
  have h1 := s.absorb (a := 51) (b := 52) (by norm_num : (3 : ℝ) ≤ 10 ^ 24) (by decide)
  have h2 := s.absorb (a := 49) (b := 50) (by norm_num : (4 : ℝ) ≤ 10 ^ 24) (by decide)
  have h3 := pow_le_pow_right₀ s.m_one (show 49 ≤ 51 by decide)
  have ha : s.k + (s.m ^ 22) ^ 2 * s.m ^ 5 < s.m ^ 22 * s.m ^ 30 := by
    rw [← pow_mul, ← pow_add, ← pow_add]
    change s.k + s.m ^ 49 < s.m ^ 52
    exact_mod_cast (show (s.k : ℝ) + (s.m : ℝ) ^ 49 < (s.m : ℝ) ^ 52 by
      linarith [s.high, pow_pos s.m_pos 51])
  have hb : 4 * (s.m ^ 22) ^ 2 * s.m ^ 5 ≤ s.k := by
    rw [mul_assoc, ← pow_mul, ← pow_add]
    exact_mod_cast h2.trans s.k_low
  have hc : 12 * s.d ≤ s.k := by
    exact_mod_cast (show 12 * (s.d : ℝ) ≤ s.k by linarith [s.ratio, s.d_pos])
  rw [mul_assoc] at hb
  exact ⟨ha, by omega⟩

theorem cut_size : (s.k : ℝ) ^ 2 / 25 ≤ (↑(s.k / 4) : ℝ) ^ 2 := by
  have he : 20 ≤ s.k := by exact_mod_cast s.k_large
  have hu : (s.k : ℝ) ≤ 5 * (↑(s.k / 4) : ℝ) := by
    exact_mod_cast (by omega : s.k ≤ 5 * (s.k / 4))
  linarith [pow_le_pow_left₀ (Nat.cast_nonneg _) hu 2]

/-- Per-step increase in the lower target for the number of fresh hits. -/
def increment : ℝ := (s.k : ℝ) ^ 2 / (100 * s.N)

/-- Target for the number of fresh hits after `i` steps. -/
def target (i : ℕ) : ℝ := i * s.increment - s.p * (s.k : ℝ) ^ 2 / 200

theorem target_step (i : ℕ) : s.target (i + 1) = s.target i + s.increment := by
  unfold target
  push_cast
  ring

theorem target_end : 0 ≤ s.target s.steps := by
  have hp : 0 ≤ s.p := (div_pos s.d_pos s.n_pos).le
  rw [target, increment, ← s.steps_div]
  have := s.N_pos
  field_simp
  linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) s.steps) (sq_nonneg (s.k : ℝ))]

theorem pick_safe (hi : i ≤ s.steps) :
    s.pick i * (4 * s.d * s.q i + 4 * s.d * s.q i + 1) ≤ s.rate := by
  have ht := pow_le_pow_right₀ s.m_one (show 1 ≤ 50 by decide)
  rw [pow_one] at ht
  have hm := (div_le_iff₀ s.m_pos).mp (s.q_lower hi)
  have hq := s.q_pos i
  have hN := s.N_pos
  rw [pick, rate]
  field_simp
  linarith [mul_le_mul_of_nonneg_left (ht.trans s.low) hq.le]

end Scale

end MathlibExt.Combinatorics.TriangleRamseyMinimal
