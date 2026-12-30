/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Combinatorics.RandomThreeSat.Internal.Tail
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The resource inequalities, including the tails of the degree distribution
-/

@[expose] public section

namespace MathlibExt.Combinatorics.RandomThreeSatWanted.Internal.Rates

noncomputable section

open Finset

/-- Strict slack retained when the integer comparisons are rescaled. -/
def margin : ℝ := ((scale / 1000000 : ℕ) : ℝ) / scale

-- The margin in the real resource inequalities is positive.
theorem margin_pos : 0 < margin := by norm_num [margin, scale]

private def report (s : Slab) (u : ℝ) : Conditions ℝ :=
  let S := weight s u 17 (sizeTerm s u)
  let D := weight s u 17 (sameTerm s u) + s.err 243 10000
  let H := weight s u 17 (mixTerm s u) + s.err 715 100000
  let P := weight s u 17 (posTerm s u)
  let N := weight s u 17 (negTerm s u)
  ⟨⟨s.B u * S + s.err 176 100000 + margin, q * (s.A u - s.Y u)⟩,
    ⟨2 * s.Y u * s.dy * D + margin * s.dt + s.B u * P, q * s.dt⟩,
    ⟨4 * s.Y u * s.dy * H + margin * s.dy + s.B u * N, q * s.dy⟩,
    ⟨2 * s.A u * (D + 2 * H) + margin, q⟩⟩

private def mulTest (r : ℝ) (v : Test ℝ) : Test ℝ := ⟨v.lhs * r, v.rhs * r⟩

private def reflect (v : Conditions ℝ) : Conditions ℝ :=
  let rb := 25 * (scale : ℝ) * ((clock : ℝ)^2)^30
  ⟨mulTest (rb * (clock : ℝ)^2) v.reserve, mulTest (rb * (clock : ℝ)^4) v.positive,
    mulTest (rb * (clock : ℝ)^4) v.negative, mulTest (rb * clock) v.terminal⟩

private theorem conditions_eq {s : Slab} (hs : Good s) (u : ℝ) :
    conditions s (1-u) u = reflect (report s u) := by
  have hc := clock_pos
  have ha : (s.a : ℝ)*(1-u) + s.b*u = s.A u * clock := by
    unfold Slab.A time
    field_simp
  have hy : (s.y : ℝ)*(1-u) + s.w*u = s.Y u * clock := by
    unfold Slab.Y time
    field_simp
  have hx : ((s.a-s.y : ℕ) : ℝ)*(1-u) + ((s.b-s.w : ℕ) : ℝ)*u =
      (s.A u - s.Y u) * clock := by
    rw [Nat.cast_sub ((hs.2.2.1.trans hs.2.2.2.1).trans hs.1).le,
      Nat.cast_sub hs.2.2.2.1.le]
    linear_combination ha - hy
  have hb : (s.A u - s.Y u) * clock * (s.A u * clock + s.Y u * clock) =
      s.B u * (clock : ℝ)^2 := by unfold Slab.B; ring
  have ht : ((s.a-s.b : ℕ) : ℝ) = s.dt * clock := by
    rw [Slab.dt, time, div_mul_cancel₀ _ hc.ne']
  have hw : ((s.w-s.y : ℕ) : ℝ) = s.dy * clock := by
    rw [Slab.dy, time, div_mul_cancel₀ _ hc.ne']
  have hd : ∀ p d : ℕ, (↑(p * s.extra / d + 1 : ℕ) : ℝ) = s.err p d * scale :=
    fun _ _ => (div_mul_cancel₀ _ scale_pos.ne').symm
  have he : (↑(scale / 1000000 : ℕ) : ℝ) = margin * scale :=
    (div_mul_cancel₀ _ scale_pos.ne').symm
  have hei : 38562 * poissonBase s.b * s.a ^ 32 / clock ^ 32 + 1 = s.extra := rfl
  simp only [conditions, sub_add_cancel, mul_one, one_pow, ha, hy, hx, hb, ht, hw, table_eq,
    hei, hd, he, reflect, report, mulTest, q]
  ext <;> ring

private theorem cancel_test {r : ℝ} (hr : 0 < r) (t : Test ℝ)
    (h : (mulTest r t).lhs ≤ (mulTest r t).rhs) : t.lhs ≤ t.rhs :=
  (mul_le_mul_iff_left₀ hr).mp h

private theorem report_valid {s : Slab} (hs : Good s) {u : ℝ} (hu : u ∈ Set.Ico (0 : ℝ) 1) :
    let c := report s u
    c.reserve.lhs ≤ c.reserve.rhs ∧ c.positive.lhs ≤ c.positive.rhs ∧
      c.negative.lhs ≤ c.negative.rhs := by
  have hh := hs.at_point (sub_pos.mpr hu.2) hu.1
  rw [conditions_eq hs] at hh
  have ht := scale_pos
  have hc := clock_pos
  obtain ⟨h₁,h₂,h₃⟩ := hh
  exact ⟨cancel_test (by positivity) _ h₁, cancel_test (by positivity) _ h₂,
    cancel_test (by positivity) _ h₃⟩

-- Pure reserve margin on a good slab for `u ∈ [0,1)` and `n ≥ 17`.
theorem Good.reserve {s : Slab} (hs : Good s) {u : ℝ} (hu : u ∈ Set.Ico (0 : ℝ) 1)
    {n : ℕ} (hn : 17 ≤ n) :
    s.B u * weight s u n (sizeTerm s u) + margin ≤ q * (s.A u - s.Y u) := by
  have hu' : u ∈ Set.Icc (0 : ℝ) 1 := ⟨hu.1, hu.2.le⟩
  have he : 0 ≤ s.err 176 100000 := by unfold Slab.err; positivity
  have hle := mul_le_mul_of_nonneg_left (hs.size_bound hu' hn) (hs.B_pos hu').le
  have hg : s.B u * weight s u 17 (sizeTerm s u) + s.err 176 100000 + margin ≤
      q * (s.A u - s.Y u) := (report_valid hs hu).1
  nlinarith [(hs.B_le hu').2]

-- Positive quota margin on a good slab for `u ∈ [0,1)` and `n ≥ 17`.
theorem Good.positive {s : Slab} (hs : Good s) {u : ℝ} (hu : u ∈ Set.Ico (0 : ℝ) 1)
    {n : ℕ} (hn : 17 ≤ n) :
    2 * s.Y u * s.dy * weight s u n (sameTerm s u) + margin * s.dt +
      s.B u * weight s u n (posTerm s u) ≤ q * s.dt := by
  have hu' : u ∈ Set.Icc (0 : ℝ) 1 := ⟨hu.1, hu.2.le⟩
  have hy := s.Y_nonneg hu'
  have hd := hs.dy_pos
  rw [pos_weight _ _ hn]
  exact (add_le_add_left (add_le_add_left (mul_le_mul_of_nonneg_left
    (hs.same_bound hu' hn) (by positivity : 0 ≤ 2 * s.Y u * s.dy)) _) _).trans
    (report_valid hs hu).2.1

-- Negative quota margin on a good slab for `u ∈ [0,1)` and `n ≥ 17`.
theorem Good.negative {s : Slab} (hs : Good s) {u : ℝ} (hu : u ∈ Set.Ico (0 : ℝ) 1)
    {n : ℕ} (hn : 17 ≤ n) :
    4 * s.Y u * s.dy * weight s u n (mixTerm s u) + margin * s.dy +
      s.B u * weight s u n (negTerm s u) ≤ q * s.dy := by
  have hu' : u ∈ Set.Icc (0 : ℝ) 1 := ⟨hu.1, hu.2.le⟩
  have hy := s.Y_nonneg hu'
  have hd := hs.dy_pos
  rw [neg_weight _ _ hn]
  exact (add_le_add_left (add_le_add_left (mul_le_mul_of_nonneg_left
    (hs.mixed_bound hu' hn) (by positivity : 0 ≤ 4 * s.Y u * s.dy)) _) _).trans
    (report_valid hs hu).2.2

-- Branching margin at the right endpoint of a good final slab for `n ≥ 17`.
theorem Good.terminal {s : Slab} (hs : Good s) (hf : Final s) {n : ℕ} (hn : 17 ≤ n) :
    2 * s.A 1 * (weight s 1 n (sameTerm s 1) + 2 * weight s 1 n (mixTerm s 1)) +
      margin ≤ q := by
  have hu : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have ha := hs.A_pos hu
  have ht := scale_pos
  have hc := clock_pos
  have he := conditions_eq hs 1
  rw [sub_self] at he
  unfold Final at hf
  rw [he] at hf
  have hfinal : (report s 1).terminal.lhs ≤ (report s 1).terminal.rhs :=
    cancel_test (by positivity) _ hf
  refine le_trans ?_ hfinal
  change _ ≤ 2 * s.A 1 * ((weight s 1 17 (sameTerm s 1) + s.err 243 10000) +
    2 * (weight s 1 17 (mixTerm s 1) + s.err 715 100000)) + margin
  gcongr
  · exact hs.same_bound hu hn
  · exact hs.mixed_bound hu hn

end

end MathlibExt.Combinatorics.RandomThreeSatWanted.Internal.Rates
