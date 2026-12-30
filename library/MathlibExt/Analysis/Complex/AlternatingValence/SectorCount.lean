/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic

/-!
# Angular counts on an eccentric circle

The squared radius of a point on the circle of center `1` and radius `2/3` is affine in
its angular cosine. A quadratic modulus for the inverse cosine controls both tangencies.
-/

open Real Finset

noncomputable section

namespace AlternatingValence

/-- The angle after `k` steps of a regular `m`-gon, starting at zero. -/
@[expose] public def angle (m k : ℕ) : ℝ := k * (2 * π / m)

/-- Indices with squared distance from the origin strictly below `t` on the regular
`m`-gon of center `1`, radius `2/3`, starting at `5/3`. -/
@[expose] public def grid (m : ℕ) (t : ℝ) : Finset ℕ :=
  (range m).filter fun k => 1 + (2 / 3 : ℝ) ^ 2 + 2 * (2 / 3) * cos (angle m k) < t

variable {m k : ℕ} {t x y : ℝ}

private lemma cos_gap (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ π) :
    2 * ((y - x) / π) ^ 2 ≤ cos x - cos y := by
  have hp := Real.pi_pos
  have hs : (y - x) / π ≤ sin ((y - x) / 2) := by
    convert Real.mul_le_sin (x := (y - x) / 2) (by linarith) (by linarith) using 1
    ring
  have hm : (y - x) / π ≤ sin ((x + y) / 2) := by
    by_cases h : (x + y) / 2 ≤ π / 2
    · exact hs.trans (sin_le_sin_of_le_of_le_pi_div_two (by linarith) h (by linarith))
    rw [← sin_pi_sub ((x + y) / 2)]
    exact hs.trans (sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith))
  have hn : 0 ≤ (y - x) / π := div_nonneg (by linarith) hp.le
  have := mul_le_mul hm hs hn (hn.trans hm)
  rw [cos_sub_cos, show (x - y) / 2 = -((y - x) / 2) by ring, sin_neg]
  nlinarith

private lemma small_gap (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ π)
    (h : cos x - cos y ≤ 1 / 10 ^ 12) : y - x ≤ π / 10 ^ 6 := by
  have h' : (y - x) / π ≤ 1 / 10 ^ 6 := by
    nlinarith [cos_gap hx hxy hy]
  linarith [(div_le_iff₀ pi_pos).mp h']

private lemma narrow_card (s : Finset ℕ) (hm : 10 ^ 20 ≤ m)
    (h : ∀ i ∈ s, ∀ j ∈ s, i ≤ j → angle m j - angle m i ≤ π / 10 ^ 6) :
    (s.card : ℝ) ≤ m / 10 ^ 6 := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · rw [card_empty, Nat.cast_zero]; positivity
  have hm' : (10 : ℝ) ^ 20 ≤ m := by exact_mod_cast hm
  have hp : (0 : ℝ) < m := by linarith
  have hl := s.min'_mem hs
  have hu := s.max'_mem hs
  have hle := s.min'_le _ hu
  have hw := h _ hl _ hu hle
  unfold angle at hw
  rw [← sub_mul, ← mul_div_assoc, div_le_iff₀ hp] at hw
  have hw' : (s.max' hs : ℝ) - s.min' hs ≤ (m : ℝ) / (2 * 10 ^ 6) := by
    apply le_of_mul_le_mul_right _ pi_pos
    linarith
  have hc := card_le_card (show s ⊆ Icc (s.min' hs) (s.max' hs) from
    fun i hi => mem_Icc.mpr ⟨s.min'_le i hi, s.le_max' i hi⟩)
  rw [Nat.card_Icc] at hc
  have hc' : s.card + s.min' hs ≤ s.max' hs + 1 := by omega
  have hc'' : (s.card : ℝ) + s.min' hs ≤ s.max' hs + 1 := by exact_mod_cast hc'
  linarith

private lemma band_card (hm : 10 ^ 20 ≤ m) (t : ℝ) :
    (((grid m (t + 1 / 10 ^ 12) \ grid m t).card : ℕ) : ℝ) ≤ m / 10 ^ 5 := by
  let s := grid m (t + 1 / 10 ^ 12) \ grid m t
  have hp : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hd : 0 < 2 * π / m := by positivity
  have hi (i : ℕ) (hi : i ∈ s) : angle m i ≤ 2 * π := by
    have hil := mem_range.mp (mem_filter.mp (mem_sdiff.mp hi).1).1
    calc
      _ ≤ (m : ℝ) * (2 * π / m) := by unfold angle; gcongr
      _ = _ := by field_simp
  have hc (i : ℕ) (hi : i ∈ s) (j : ℕ) (hj : j ∈ s) :
      cos (angle m i) - cos (angle m j) ≤ 1 / 10 ^ 12 := by
    simp only [s, mem_sdiff, grid, mem_filter, mem_range, not_and, not_lt] at hi hj
    linarith [hi.1.2, hj.2 hj.1.1]
  have h₁ := narrow_card (s.filter fun i => angle m i ≤ π) hm (by
    intro i hi' j hj' hij
    obtain ⟨hi, _⟩ := mem_filter.mp hi'
    obtain ⟨hj, hjπ⟩ := mem_filter.mp hj'
    exact small_gap (by unfold angle; positivity) (by unfold angle; gcongr) hjπ (hc i hi j hj))
  have h₂ := narrow_card (s.filter fun i => ¬angle m i ≤ π) hm (by
    intro i hi' j hj' hij
    obtain ⟨hi', hiπ⟩ := mem_filter.mp hi'
    obtain ⟨hj', _⟩ := mem_filter.mp hj'
    have hle : angle m i ≤ angle m j := by unfold angle; gcongr
    have he := small_gap (sub_nonneg.mpr (hi j hj')) (sub_le_sub_left hle (2 * π))
      (by linarith : 2 * π - angle m i ≤ π) (by simpa only [cos_two_pi_sub] using hc j hj' i hi')
    linarith)
  change (s.card : ℝ) ≤ _
  rw [← card_filter_add_card_filter_not (fun i => angle m i ≤ π), Nat.cast_add]
  linarith

/-- For `m ≥ 10²⁰`, increasing any squared radius threshold by `10⁻¹²` adds at most
`m / 10⁵` grid points. Both comparisons use open disks. -/
public theorem grid_enlarge (hm : 10 ^ 20 ≤ m) (t : ℝ) :
    ((grid m (t + 1 / 10 ^ 12)).card : ℝ) ≤ (grid m t).card + (m : ℝ) / 10 ^ 5 := by
  have h := band_card hm t
  have h' := card_le_card (show grid m (t + 1 / 10 ^ 12) ⊆
      (grid m (t + 1 / 10 ^ 12) \ grid m t) ∪ grid m t by grind)
  have h'' := h'.trans (card_union_le _ _)
  exact (Nat.cast_le.mpr h'').trans (by rw [Nat.cast_add]; linarith)

/-- A point on the sheet from `angle m k` to `angle m (k+1)` at radial coordinate `y`
within `10⁻¹⁶` of `1` and squared distance below `t` puts the left endpoint in the
slightly enlarged grid, for `m ≥ 10²⁰` and `k < m`. -/
public theorem mem_grid_enlarge (hm : 10 ^ 20 ≤ m) (hk : k < m)
    (hx : x ∈ Set.Ico (angle m k) (angle m (k + 1)))
    (hy : 1 - 1 / 10 ^ 16 ≤ y) (hy' : y ≤ 1 + 1 / 10 ^ 16)
    (ht : 1 + (2 / 3 : ℝ) ^ 2 * y ^ 2 + 2 * (2 / 3) * cos x * y < t) :
    k ∈ grid m (t + 1 / 10 ^ 12) := by
  refine mem_filter.mpr ⟨mem_range.mpr hk, ?_⟩
  have hm' : (10 : ℝ) ^ 20 ≤ m := by exact_mod_cast hm
  have hp : (0 : ℝ) < m := by linarith
  have hw : 2 * π / m ≤ 1 / 10 ^ 16 := by
    rw [div_le_iff₀ hp]
    linarith [pi_lt_d2]
  have hu := hx.2
  rw [angle, Nat.cast_add, Nat.cast_one, add_mul, one_mul, ← angle] at hu
  have hd := abs_cos_sub_cos_le x (angle m k)
  rw [abs_of_nonneg (sub_nonneg.mpr hx.1)] at hd
  have h₁ := (abs_le.mp hd).1
  have hl : -1 / 10 ^ 14 ≤ (2 / 3 : ℝ) ^ 2 * (y ^ 2 - 1) + 2 * (2 / 3) * cos x * (y - 1) := by
    have hc := abs_le.mp (abs_cos_le_one x)
    rcases le_total 1 y with h | h <;> nlinarith [hc.1, hc.2]
  linarith

private lemma outer_cos (hx : 0 ≤ x) (hu : x ≤ 4 * π / 15) : 31 / 50 ≤ cos x := by
  have h₁ : 1 - x ^ 2 / 2 ≤ cos x := Real.one_sub_sq_div_two_le_cos
  have h₂ : x ≤ 84 / 100 := by linarith [Real.pi_lt_d2]
  nlinarith

private lemma inner_cos (hx : 0 ≤ x) (hu : x ≤ 3 * π / 4) : -(√2 / 2) ≤ cos x := by
  rw [← cos_pi_div_four, ← cos_pi_sub]
  exact cos_le_cos_of_nonneg_of_le_pi hx (by linarith) (by linarith)

private lemma arc_subset {a b : ℕ} {u : ℝ} (hm : 0 < m) (ha : (a : ℝ) * (2 * π / m) ≤ u)
    (hb : 2 * π - b * (2 * π / m) ≤ u)
    (h : ∀ x : ℝ, 0 ≤ x → x ≤ u → t ≤ 1 + (2 / 3 : ℝ) ^ 2 + 2 * (2 / 3) * cos x) :
    grid m t ⊆ Ico a b := by
  have hp : (0 : ℝ) < m := by exact_mod_cast hm
  intro i hi
  obtain ⟨hi', ht⟩ := mem_filter.mp hi
  have him := mem_range.mp hi'
  refine mem_Ico.mpr ⟨?_, ?_⟩
  · by_contra! hil
    apply ht.not_ge (h _ (by unfold angle; positivity) ?_)
    exact le_trans (by unfold angle; gcongr) ha
  · by_contra! hir
    have hle : angle m i ≤ 2 * π := by
      calc
        _ ≤ (m : ℝ) * (2 * π / m) := by unfold angle; gcongr
        _ = _ := by field_simp
    have hh := h (2 * π - angle m i) (sub_nonneg.mpr hle)
      (le_trans (by unfold angle; gcongr) hb)
    rw [cos_two_pi_sub] at hh
    exact ht.not_ge hh

/-- If `m > 0`, `120 ∣ m`, and the squared radius is at most `(3/2)²`, at least `4m/15` indices
are outside the open disk. -/
public theorem grid_outer (hm : 0 < m) (hd : 120 ∣ m) (ht : t ≤ (3 / 2 : ℝ) ^ 2) :
    ((grid m t).card : ℝ) ≤ m - (4 / 15 : ℝ) * m := by
  obtain ⟨n, rfl⟩ := hd
  have hp : 0 < n := by omega
  have hs : grid (120 * n) t ⊆ Ico (16 * n) (104 * n) := by
    apply arc_subset (u := 4 * π / 15) hm
    · push_cast; field_simp; linarith
    · push_cast; field_simp; linarith
    intro x hx hu
    linarith [outer_cos hx hu]
  have hc : (grid (120 * n) t).card ≤ 88 * n := by
    have := card_le_card hs
    rw [Nat.card_Ico] at this
    omega
  push_cast
  exact (Nat.cast_le.mpr hc).trans (by push_cast; linarith)

/-- If `m > 0`, `120 ∣ m`, and the squared radius is at most `(2/3)²`, at most `m/4` indices
are in the open disk. -/
public theorem grid_inner (hm : 0 < m) (hd : 120 ∣ m) (ht : t ≤ (2 / 3 : ℝ) ^ 2) :
    ((grid m t).card : ℝ) ≤ m / 4 := by
  obtain ⟨n, rfl⟩ := hd
  have hp : 0 < n := by omega
  have hs : grid (120 * n) t ⊆ Ico (45 * n) (75 * n) := by
    apply arc_subset (u := 3 * π / 4) hm
    · push_cast; field_simp; linarith
    · push_cast; field_simp; linarith
    intro x hx hu
    nlinarith [inner_cos hx hu, sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hc : (grid (120 * n) t).card ≤ 30 * n := by
    have := card_le_card hs
    rw [Nat.card_Ico] at this
    omega
  push_cast
  exact (Nat.cast_le.mpr hc).trans (by push_cast; linarith)

end AlternatingValence
