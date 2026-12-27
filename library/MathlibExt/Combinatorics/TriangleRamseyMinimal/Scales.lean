/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import MathlibExt.Analysis.SpecialFunctions.Log.Inequalities
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-!
# Integer parameters for one round

The vertex count is a hundredth power. We choose the degree parameter first
and take exactly that many times the square of the vertex count as the number
of moves. The logarithmic bounds ensure slow decay of the open fraction and
a large initial penalty for the fresh-hit tests.
-/

@[expose] public noncomputable section

namespace MathlibExt.Combinatorics.TriangleRamseyMinimal

/-- Parameters of a round. The degree and block sizes lie between powers 50
and 51 of the root parameter. The last two inequalities control the decay of
the open fraction and the number of hits required on a block. -/
structure Scale where
  m : ℕ
  n : ℕ
  d : ℕ
  k : ℕ
  big : (10 : ℝ) ^ 24 ≤ m
  size : (n : ℝ) = (m : ℝ) ^ 100
  ratio : (k : ℝ) = 10 ^ 11 * (d : ℝ)
  low : (m : ℝ) ^ 50 ≤ d
  high : (k : ℝ) ≤ (m : ℝ) ^ 51
  slow : 32 * (d : ℝ) ^ 2 ≤ n * Real.log m
  dense : 10 ^ 5 * Real.log n * n ≤ (d : ℝ) * k

namespace Scale

variable (s : Scale)

/-- Denominator in the time scaling. -/
def N : ℝ := (s.n : ℝ) ^ 3

/-- Number of moves in a round. -/
def steps : ℕ := s.d * s.n ^ 2

/-- Total nominal acceptance density. -/
def p : ℝ := (s.d : ℝ) / s.n

/-- Closure weight per move for each open pair. -/
def rate : ℝ := 16 * s.d / s.N

/-- Geometrically decreasing normalization for open counts after `i` steps. -/
def q (i : ℕ) : ℝ := (1 - s.rate) ^ i

theorem m_one : 1 ≤ (s.m : ℝ) := by linarith [s.big]

theorem m_pos : 0 < (s.m : ℝ) := zero_lt_one.trans_le s.m_one

theorem n_pos : 0 < (s.n : ℝ) := by rw [s.size]; exact pow_pos s.m_pos _

theorem d_pos : 0 < (s.d : ℝ) := (pow_pos s.m_pos _).trans_le s.low

theorem k_low : (s.m : ℝ) ^ 50 ≤ s.k := by linarith [s.low, s.ratio, s.d_pos]

theorem d_high : (s.d : ℝ) ≤ (s.m : ℝ) ^ 51 := by linarith [s.high, s.ratio, s.d_pos]

theorem N_pos : 0 < s.N := pow_pos s.n_pos _

theorem N_eq : s.N = (s.m : ℝ) ^ 300 := by rw [N, s.size, ← pow_mul]

theorem steps_eq : (s.steps : ℝ) = s.d * (s.n : ℝ) ^ 2 := by simp [steps]

theorem steps_div : (s.steps : ℝ) / s.N = s.p := by
  have := s.n_pos
  rw [s.steps_eq, N, p]
  field_simp

theorem absorb {a b : ℕ} {c : ℝ} (hc : c ≤ 10 ^ 24) (hab : a < b) :
    c * (s.m : ℝ) ^ a ≤ (s.m : ℝ) ^ b :=
  (mul_le_mul_of_nonneg_right (hc.trans s.big) (by positivity)).trans
    (by rw [← pow_succ']; exact pow_le_pow_right₀ s.m_one hab)

theorem rate_pos : 0 < s.rate := div_pos (mul_pos (by norm_num) s.d_pos) s.N_pos

theorem rate_le : s.rate ≤ 1 / (s.m : ℝ) ^ 248 := by
  rw [rate, s.N_eq, div_le_div_iff₀ (pow_pos s.m_pos _) (pow_pos s.m_pos _), one_mul]
  calc
    _ ≤ 16 * (s.m : ℝ) ^ 51 * (s.m : ℝ) ^ 248 := by gcongr; exact s.d_high
    _ ≤ _ := by rw [mul_assoc, ← pow_add]; exact s.absorb (by norm_num) (by decide)

theorem rate_small : s.rate < 1 / 10 := by
  have h : 10 < (s.m : ℝ) ^ 248 := by
    have he := pow_le_pow_right₀ s.m_one (show 1 ≤ 248 by decide)
    rw [pow_one] at he
    linarith [s.big]
  exact s.rate_le.trans_lt (one_div_lt_one_div_of_lt (by norm_num) h)

theorem q_pos (i : ℕ) : 0 < s.q i := pow_pos (by linarith [s.rate_small]) _

theorem q_le (i : ℕ) : s.q i ≤ 1 :=
  pow_le_one₀ (by linarith [s.rate_small]) (sub_le_self _ s.rate_pos.le)

/-- Through the final move the normalization is at least `1 / m`. Apply
`Real.neg_add_sq_le_log_one_sub` to each factor. -/
theorem q_lower {i : ℕ} (hi : i ≤ s.steps) : 1 / (s.m : ℝ) ≤ s.q i := by
  have hl := Real.neg_add_sq_le_log_one_sub _ s.rate_pos (by linarith [s.rate_small])
  have he : -2 * s.rate ≤ Real.log (1 - s.rate) := by
    nlinarith [s.rate_pos, s.rate_small]
  have hm : (s.steps : ℝ) * (2 * s.rate) ≤ Real.log s.m := by
    have := s.n_pos
    rw [s.steps_eq, rate, N]
    field_simp
    linarith [s.slow]
  rw [← Real.log_le_log_iff (one_div_pos.mpr s.m_pos) (s.q_pos i), q, Real.log_pow,
    one_div, Real.log_inv]
  have hi' : (i : ℝ) ≤ s.steps := by exact_mod_cast hi
  linarith [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg i),
    mul_le_mul_of_nonneg_right hi' s.rate_pos.le]

theorem hits : 10 ^ 5 * Real.log s.n ≤ s.p * s.k := by
  rw [p, div_mul_eq_mul_div, le_div_iff₀ s.n_pos]
  exact s.dense

-- Rounding the hundredth root up costs at most a factor of two once the
-- root is large. Apply Bernoulli's inequality at the reciprocal root.
private theorem rounded {m a : ℕ} (hm : 200 ≤ (m : ℝ)) (h : (m - 1) ^ 100 < a) :
    (m : ℝ) ^ 100 ≤ 2 * (a : ℝ) := by
  have hp : 0 < (m : ℝ) := by linarith
  have ht : (1 : ℝ) / m ≤ 1 / 200 := one_div_le_one_div_of_le (by norm_num) hm
  have he := one_add_mul_le_pow (show -(2 : ℝ) ≤ -(1 / (m : ℝ)) by linarith) 100
  norm_num only [Nat.cast_ofNat] at he
  have hh : 1 / 2 ≤ (1 + -(1 / (m : ℝ))) ^ 100 := by linarith
  have h1 : 1 ≤ m := by exact_mod_cast (show (1 : ℝ) ≤ m by linarith)
  have h2 : ((m : ℝ) - 1) ^ 100 < a := by
    simpa [Nat.cast_sub h1] using (Nat.cast_lt.mpr h : (((m - 1) ^ 100 : ℕ) : ℝ) < a)
  have hx := mul_le_mul_of_nonneg_right hh (pow_pos hp 100).le
  rw [← mul_pow, show (1 + -(1 / (m : ℝ))) * m = m - 1 by field_simp; ring] at hx
  linarith

private theorem choose_root (a : ℕ) (r : ℕ) (hr : 0 < (r : ℝ))
    (ha : r ≤ a) (hl : (10 : ℝ) ^ 30 ≤ Real.log r) :
    ∃ m : ℕ, (10 : ℝ) ^ 24 ≤ m ∧ (a : ℝ) ≤ (m : ℝ) ^ 100 ∧
      (m : ℝ) ^ 100 ≤ 2 * (a : ℝ) := by
  have hex : ∃ m : ℕ, a ≤ m ^ 100 := ⟨a, Nat.le_self_pow (by decide) _⟩
  let m := Nat.find hex
  have h : a ≤ m ^ 100 := Nat.find_spec hex
  have h' : (r : ℝ) ≤ (m : ℝ) ^ 100 := by exact_mod_cast ha.trans h
  have hp : 0 < (m : ℝ) := by
    by_contra! hn
    have hz := le_antisymm hn (Nat.cast_nonneg _)
    rw [hz, zero_pow (by decide)] at h'
    exact hr.not_ge h'
  have hlog := Real.log_le_log hr h'
  rw [Real.log_pow] at hlog
  norm_num only [Nat.cast_ofNat] at hlog
  have hb : (10 : ℝ) ^ 24 ≤ m := by linarith [Real.log_le_sub_one_of_pos hp]
  refine ⟨m, hb, by exact_mod_cast h, rounded (by linarith) ?_⟩
  have hpos : 0 < m := by exact_mod_cast hp
  exact lt_of_not_ge (Nat.find_min hex (show m - 1 < m by omega))

/-- For every sufficiently large positive integer `r`, the scale conditions
hold with `r * k ≤ n ≤ 4 * 10 ^ 18 * r ^ 2 * log r` and `r * p ≤ 10⁻⁴`. -/
theorem eventually_scale : ∀ᶠ r : ℕ in Filter.atTop, ∃ s : Scale,
    r * s.k ≤ s.n ∧ (s.n : ℝ) ≤ 4 * 10 ^ 18 * (r : ℝ) ^ 2 * Real.log r ∧
      (r : ℝ) * s.p ≤ 1 / 10 ^ 4 := by
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ht.eventually_ge_atTop (10 ^ 30), Filter.eventually_ge_atTop 1] with r hl hr
  change (10 : ℝ) ^ 30 ≤ Real.log r at hl
  have hr' : 1 ≤ (r : ℝ) := by exact_mod_cast hr
  have hp : 0 < (r : ℝ) := by linarith
  have hl' : 0 < Real.log r := by linarith
  let d := ⌈10 ^ 7 * (r : ℝ) * Real.log r⌉₊
  let k := 10 ^ 11 * d
  have hd : 10 ^ 7 * (r : ℝ) * Real.log r ≤ d := Nat.le_ceil _
  have hdl : 2 * 10 ^ 11 * (r : ℝ) ≤ d := by
    linarith [mul_le_mul_of_nonneg_left hl hp.le]
  have hdp : 0 < (d : ℝ) := by linarith
  have hdu : (d : ℝ) ≤ 2 * 10 ^ 7 * r * Real.log r := by
    have hx : (d : ℝ) < 10 ^ 7 * (r : ℝ) * Real.log r + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    linarith [mul_le_mul_of_nonneg_left hl hp.le]
  have hk : (k : ℝ) = 10 ^ 11 * (d : ℝ) := by norm_num [k]
  have hkp : 1 ≤ k := by exact_mod_cast (show (1 : ℝ) ≤ k by linarith)
  have hkr : r ≤ r * k := Nat.le_mul_of_pos_right _ hkp
  obtain ⟨m, hm, hm1, hm2⟩ := choose_root (r * k) r hp hkr hl
  rw [Nat.cast_mul] at hm1 hm2
  let n := m ^ 100
  have hn : (n : ℝ) = (m : ℝ) ^ 100 := by simp [n]
  have h1 : (r : ℝ) * k ≤ n := hm1.trans_eq hn.symm
  have h2 : (n : ℝ) ≤ 2 * (r : ℝ) * k := by linarith
  have hrn : (r : ℝ) ≤ n := (show (r : ℝ) ≤ ↑(r * k) by exact_mod_cast hkr).trans
    (by rwa [Nat.cast_mul])
  have hnp := hp.trans_le hrn
  have hmp : 0 < (m : ℝ) := by linarith
  have hu : (n : ℝ) ≤ 4 * 10 ^ 18 * (r : ℝ) ^ 2 * Real.log r := by
    rw [hk] at h2
    linarith [mul_le_mul_of_nonneg_left hdu hp.le]
  have hln : Real.log n ≤ 4 * Real.log r := by
    have he := Real.log_le_log hnp hu
    rw [Real.log_mul (by positivity) hl'.ne', Real.log_mul (by norm_num) (by positivity),
      Real.log_pow] at he
    push_cast at he
    linarith [Real.log_le_sub_one_of_pos hl',
      Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 * 10 ^ 18 by norm_num)]
  have hlm := Real.log_le_log hp hrn
  rw [hn, Real.log_pow] at hlm
  push_cast at hlm
  have hmn : Real.log r ≤ 100 * m := by linarith [Real.log_le_sub_one_of_pos hmp]
  have hdlo : (m : ℝ) ^ 50 ≤ d := by
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ (0 : ℕ)) hdp.le
    rw [← pow_mul, show 50 * 2 = 100 by rfl, ← hn]
    rw [hk] at h2
    linarith [mul_le_mul_of_nonneg_right hdl hdp.le]
  have hkhi : (k : ℝ) ≤ (m : ℝ) ^ 51 := by
    have he : (k : ℝ) ≤ (r : ℝ) * (m : ℝ) ^ 2 := by
      have hmx : 2 * 10 ^ 18 * Real.log r ≤ (m : ℝ) ^ 2 := by
        linarith only [hmn, mul_le_mul_of_nonneg_right hm hmp.le]
      linarith [mul_le_mul_of_nonneg_left hmx hp.le]
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ (0 : ℕ)) (by positivity)
    linarith [mul_le_mul_of_nonneg_right he (Nat.cast_nonneg k),
      mul_le_mul_of_nonneg_right hm1 (sq_nonneg (m : ℝ))]
  have slow : 32 * (d : ℝ) ^ 2 ≤ (n : ℝ) * Real.log m := by
    have hml : 0 ≤ Real.log m := by linarith
    rw [hk] at h1
    linarith only [sq_nonneg (d : ℝ), mul_le_mul_of_nonneg_right hdu hdp.le,
      mul_le_mul_of_nonneg_right h1 hml, mul_le_mul_of_nonneg_left hlm (mul_pos hp hdp).le]
  have dense : 10 ^ 5 * Real.log n * n ≤ (d : ℝ) * k := by
    have hkp' := Nat.cast_nonneg (α := ℝ) k
    linarith [mul_le_mul_of_nonneg_right hd hkp', mul_le_mul_of_nonneg_left h2 hl'.le,
      mul_le_mul_of_nonneg_right hln hnp.le, mul_nonneg (mul_nonneg hp.le hl'.le) hkp']
  refine ⟨⟨m, n, d, k, hm, hn, hk, hdlo, hkhi, slow, dense⟩, ?_, hu, ?_⟩
  · exact_mod_cast h1
  · change (r : ℝ) * ((d : ℝ) / n) ≤ _
    rw [← mul_div_assoc, div_le_iff₀ hnp]
    rw [hk] at h1
    linarith [mul_pos hp hdp]

end Scale

end MathlibExt.Combinatorics.TriangleRamseyMinimal
