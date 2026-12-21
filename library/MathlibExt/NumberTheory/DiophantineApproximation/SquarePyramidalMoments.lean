/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.DiophantineApproximation.SquarePyramidalEquidistribution
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import MathlibExt.NumberTheory.DiophantineApproximation.DistRoundPowFourierExpansion
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

/-! # Moments of the distance from the square root of a square pyramidal number to ℤ -/

open Real Finset Filter Topology

namespace MetaMathlibExt
namespace SquarePyramidalMoments

noncomputable section

private def root (n : ℕ) : ℝ := √(squarePyramidalNumber n)

private def inc (n : ℕ) : ℝ := root (n + 1) - root n

private lemma root_sq (n : ℕ) :
    root n ^ 2 = n * ((n : ℝ) + 1) * (2 * n + 1) / 6 := by
  rw [root, sq_sqrt (by positivity)]
  induction n with
  | zero => simp [squarePyramidalNumber]
  | succ n ih =>
    unfold squarePyramidalNumber at *
    rw [sum_Icc_succ_top (by omega : 1 ≤ n + 1)]
    push_cast at *
    rw [ih]
    ring

private lemma inc_nonneg (n : ℕ) : 0 ≤ inc n := by
  apply sub_nonneg.mpr
  apply (sq_le_sq₀ (show 0 ≤ root n from sqrt_nonneg _)
    (show 0 ≤ root (n + 1) from sqrt_nonneg _)).mp
  rw [root_sq, root_sq]
  push_cast
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

/-- Squaring the comparison with twice the product of adjacent roots gives a
polynomial inequality. The leading coefficient `3/4` leaves room for curvature. -/
private lemma inc_sq (n : ℕ) : inc n ^ 2 ≤ 3 * n / 4 + 1 := by
  have h : (root (n + 1) ^ 2 + root n ^ 2 - (3 * n / 4 + 1)) ^ 2 ≤
      (2 * root (n + 1) * root n) ^ 2 := by
    rw [mul_pow, mul_pow, root_sq, root_sq]
    push_cast
    have hn := Nat.cast_nonneg (α := ℝ) n
    linarith only [hn, sq_nonneg (n : ℝ), pow_nonneg hn 3]
  have hp : 0 ≤ 2 * root (n + 1) * root n := by unfold root; positivity
  have := (le_abs_self _).trans ((sq_le_sq.mp h).trans_eq (abs_of_nonneg hp))
  unfold inc
  linarith only [this]

private lemma curvature {n : ℕ} {t : ℝ} (hn : (n : ℝ) + 1 ≤ t) :
    1 ≤ 8 * √t * (inc (n + 1) - inc n) := by
  have hn0 := Nat.cast_nonneg (α := ℝ) n
  have identity : 2 * root (n + 1) * (inc (n + 1) - inc n) =
      2 * n + 3 - inc (n + 1) ^ 2 - inc n ^ 2 := by
    unfold inc
    have ha := root_sq (n + 1 + 1)
    have hb := root_sq (n + 1)
    have hc := root_sq n
    push_cast at ha hb
    linarith only [ha, hb, hc]
  have h : (n : ℝ) + 1 ≤ 8 * root (n + 1) * (inc (n + 1) - inc n) := by
    have hi := inc_sq (n + 1)
    push_cast at hi
    linarith only [hi, inc_sq n, identity, hn0]
  have hr : root (n + 1) ≤ ((n : ℝ) + 1) * √t := by
    have ht : 0 ≤ t := by linarith
    apply (sq_le_sq₀ (show 0 ≤ root (n + 1) from sqrt_nonneg _) (by positivity)).mp
    rw [root_sq, mul_pow, sq_sqrt ht]
    push_cast
    linarith only [mul_le_mul_of_nonneg_left hn (sq_nonneg ((n : ℝ) + 1)), hn0,
      sq_nonneg (n : ℝ), pow_nonneg hn0 3]
  have hi : 0 ≤ inc (n + 1) - inc n := by
    by_contra! hh
    have hr0 : 0 ≤ root (n + 1) := sqrt_nonneg _
    linarith [mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 8 * root (n + 1)) hh.le]
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < (n : ℝ) + 1)).mp
  linarith only [h, mul_le_mul_of_nonneg_right hr hi]

private lemma spacing {a b : ℕ} {t : ℝ} (hab : a ≤ b) (hb : (b : ℝ) ≤ t) :
    (b : ℝ) - a ≤ 8 * √t * (inc b - inc a) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b _ ih =>
    push_cast at hb ⊢
    linarith only [ih (by linarith), curvature hb]

private def phase (x : ℝ) : ℂ := Complex.exp (2 * π * Complex.I * (x : ℂ))

private lemma phase_norm (x : ℝ) : ‖phase x‖ = 1 := by
  unfold phase
  convert Complex.norm_exp_ofReal_mul_I (2 * π * x) using 3
  push_cast
  ring

private lemma sin_lower {d x : ℝ} (hd : 0 < d) (hx : d ≤ x) (hx' : x ≤ 1 - d) :
    d ≤ sin (π * x) := by
  have h (u : ℝ) (hu : d ≤ u) (hu' : u ≤ 1 / 2) : d ≤ sin (π * u) := by
    have hp := pi_pos
    refine le_trans ?_ (mul_le_sin (mul_nonneg hp.le (hd.le.trans hu)) (by nlinarith))
    rw [← mul_assoc, div_mul_cancel₀ _ hp.ne']
    linarith
  rcases le_total x (1 / 2) with h₁ | h₁
  · exact h x hx h₁
  · simpa only [mul_sub, mul_one, sin_pi_sub] using h (1 - x) (by linarith) (by linarith)

private def scaledCot (d x : ℝ) : ℝ := d * cos (π * x) / sin (π * x)

private def weight (d x : ℝ) : ℂ := (scaledCot d x : ℂ) - d * Complex.I

private lemma cot_bound {d x : ℝ} (hd : 0 < d) (hx : d ≤ x) (hx' : x ≤ 1 - d) :
    |scaledCot d x| ≤ 1 := by
  have hs := sin_lower hd hx hx'
  rw [scaledCot, abs_div, abs_mul, abs_of_pos hd, abs_of_pos (hd.trans_le hs),
    div_le_iff₀ (hd.trans_le hs), one_mul]
  exact (mul_le_of_le_one_right hd.le (abs_cos_le_one _)).trans hs

private lemma cot_anti {d x y : ℝ} (hd : 0 < d) (hx : d ≤ x) (hxy : x ≤ y)
    (hy : y ≤ 1 - d) : scaledCot d y ≤ scaledCot d x := by
  have hs := sin_nonneg_of_nonneg_of_le_pi
    (mul_nonneg pi_pos.le (sub_nonneg.mpr hxy)) (mul_le_of_le_one_right pi_pos.le
      (show y - x ≤ 1 by linarith))
  rw [mul_sub, sin_sub] at hs
  rw [scaledCot, scaledCot, div_le_div_iff₀ (hd.trans_le (sin_lower hd (hx.trans hxy) hy))
    (hd.trans_le (sin_lower hd hx (hxy.trans hy)))]
  linarith only [mul_nonneg hd.le hs]

private lemma weight_bound {d x : ℝ} (hd : 0 < d) (hx : d ≤ x) (hx' : x ≤ 1 - d) :
    ‖weight d x‖ ≤ 2 := by
  unfold weight
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hd]
  linarith [cot_bound hd hx hx']

private lemma weight_step {d x : ℝ} (hd : 0 < d) (hx : d ≤ x) (hx' : x ≤ 1 - d) :
    weight d x * (phase x - 1) = 2 * d * Complex.I := by
  let a : ℂ := ↑(π * x)
  have hs : Complex.sin a ≠ 0 := by
    dsimp only [a]
    rw [← Complex.ofReal_sin, Complex.ofReal_ne_zero]
    exact (hd.trans_le (sin_lower hd hx hx')).ne'
  have he : phase x = (Complex.cos a + Complex.sin a * Complex.I) ^ 2 := by
    rw [← Complex.exp_mul_I, sq, ← Complex.exp_add, phase]
    congr 1
    dsimp [a]
    push_cast
    ring
  rw [he, weight, scaledCot, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_cos,
    Complex.ofReal_sin]
  change ((d : ℂ) * Complex.cos a / Complex.sin a - d * Complex.I) * _ = _
  have inv : (Complex.cos a - Complex.sin a * Complex.I) *
      (Complex.cos a + Complex.sin a * Complex.I) = 1 := by
    rw [mul_comm, ← sq_sub_sq, mul_pow, Complex.I_sq]
    linear_combination Complex.sin_sq_add_cos_sq a
  have alg (c s i r : ℂ) (h : (c - s * i) * (c + s * i) = 1) (hs : s ≠ 0) :
      (r * c / s - r * i) * ((c + s * i) ^ 2 - 1) = 2 * r * i := by
    rw [show r * c / s - r * i = r / s * (c - s * i) by field_simp]
    rw [mul_assoc, mul_sub (c - s * i), sq, ← mul_assoc (c - s * i), h]
    field_simp
    ring
  exact alg _ _ _ _ inv hs

/-- On a run of increments in `[d,1-d]` modulo a fixed integer, summation by parts
costs only the endpoint weights and the variation of the decreasing cotangent. -/
private lemma good_run {d : ℝ} (hd : 0 < d) {a b : ℕ} (hab : a ≤ b)
    (z : ℕ → ℂ) (hz : ∀ n, ‖z n‖ = 1) (x : ℕ → ℝ)
    (hx : ∀ n ∈ Icc a b, d ≤ x n ∧ x n ≤ 1 - d)
    (hm : ∀ n, a ≤ n → n < b → x n ≤ x (n + 1))
    (he : ∀ n, z (n + 1) = phase (x n) * z n) :
    d * ‖∑ n ∈ Icc a b, z n‖ ≤ 3 := by
  let w n := weight d (x n)
  let c n := scaledCot d (x n)
  let r : ℂ := 2 * d * Complex.I
  have step (n) (hn : n ∈ Icc a b) : r * z n = w n * z (n + 1) - w n * z n := by
    rw [he n]
    dsimp only [r, w]
    rw [← weight_step hd (hx n hn).1 (hx n hn).2]
    ring
  have hw (n) (hn : n ∈ Icc a b) : ‖w n * z (n + 1)‖ ≤ 2 := by
    rw [norm_mul, hz, mul_one]
    exact weight_bound hd (hx n hn).1 (hx n hn).2
  have aux (j : ℕ) (hj : a ≤ j) (hj' : j ≤ b) :
      ‖r * ∑ n ∈ Icc a j, z n - w j * z (j + 1)‖ ≤ 3 - c j := by
    induction j, hj using Nat.le_induction with
    | base =>
      have ha := hx a (mem_Icc.mpr ⟨le_rfl, hab⟩)
      rw [Icc_self, sum_singleton, step a (mem_Icc.mpr ⟨le_rfl, hab⟩), sub_right_comm,
        sub_self, zero_sub, norm_neg, norm_mul, hz, mul_one]
      exact (weight_bound hd ha.1 ha.2).trans (by
        have : c a ≤ 1 := (le_abs_self _).trans (cot_bound hd ha.1 ha.2)
        linarith)
    | succ j hj ih =>
      have hjb := Nat.le_of_succ_le hj'
      have hmem := mem_Icc.mpr ⟨Nat.le_succ_of_le hj, hj'⟩
      have hc : c (j + 1) ≤ c j := cot_anti hd (hx j (mem_Icc.mpr ⟨hj, hjb⟩)).1
        (hm j hj hj') (hx _ hmem).2
      have hdiff : ‖(w j - w (j + 1)) * z (j + 1)‖ = c j - c (j + 1) := by
        rw [norm_mul, hz, mul_one]
        dsimp only [w, weight, c]
        rw [sub_sub_sub_cancel_right, ← Complex.ofReal_sub, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hc)]
      rw [sum_Icc_succ_top (Nat.le_succ_of_le hj), mul_add, step _ hmem]
      convert (norm_add_le (r * ∑ n ∈ Icc a j, z n - w j * z (j + 1))
        ((w j - w (j + 1)) * z (j + 1))).trans (add_le_add (ih hjb) hdiff.le) using 1
      · congr 1
        ring
      · ring
  have hb := mem_Icc.mpr ⟨hab, le_rfl⟩
  have h := (norm_sub_norm_le (r * ∑ n ∈ Icc a b, z n) (w b * z (b + 1))).trans
    (aux b hab le_rfl)
  rw [norm_mul r, show ‖r‖ = 2 * d by
    simp [r, Real.norm_eq_abs, abs_of_pos hd]] at h
  have hc : -1 ≤ c b := (abs_le.mp (cot_bound hd (hx b hb).1 (hx b hb).2)).1
  linarith [hw b hb]

private lemma short_run {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1) (s : Finset ℕ)
    (z : ℕ → ℂ) (hz : ∀ n, ‖z n‖ = 1)
    (h : ∀ a ∈ s, ∀ b ∈ s, a ≤ b → d ^ 2 * ((b : ℝ) - a) ≤ 8 * d) :
    d * ‖∑ n ∈ s, z n‖ ≤ 9 := by
  obtain hs | hs := s.eq_empty_or_nonempty
  · simp [hs]
  let a := s.min' hs
  let b := s.max' hs
  have hab : a ≤ b := s.min'_le b (s.max'_mem hs)
  have hc : (s.card : ℝ) ≤ (b : ℝ) + 1 - a := by
    have sub : s ⊆ Icc a b := fun n hn => mem_Icc.mpr ⟨s.min'_le n hn, s.le_max' n hn⟩
    have hc' := card_le_card sub
    rw [Nat.card_Icc] at hc'
    have hc'' : (s.card : ℝ) ≤ ↑(b + 1 - a : ℕ) := by exact_mod_cast hc'
    rw [Nat.cast_sub (Nat.le_succ_of_le hab), Nat.cast_succ] at hc''
    exact hc''
  have hlen : d * ((b : ℝ) - a) ≤ 8 := by
    apply (mul_le_mul_iff_right₀ hd).mp
    linarith only [h a (s.min'_mem hs) b (s.max'_mem hs) hab]
  have hnorm : ‖∑ n ∈ s, z n‖ ≤ (s.card : ℝ) := by
    simpa [hz] using (norm_sum_le s z)
  linarith only [mul_le_mul_of_nonneg_left (hnorm.trans hc) hd.le, hlen, hd']

/-- Within one integer strip of increments, count the two end pieces by spacing
and use cancellation on the intervening interval. -/
private lemma unit_block {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1) (N : ℕ)
    (z : ℕ → ℂ) (hz : ∀ n, ‖z n‖ = 1) (x : ℕ → ℝ)
    (hgap : ∀ a b : ℕ, a ≤ b → b ≤ N → d ^ 2 * ((b : ℝ) - a) ≤ 8 * (x b - x a))
    (he : ∀ n, z (n + 1) = phase (x n) * z n) :
    d * ‖∑ n ∈ Icc 1 N with 0 ≤ x n ∧ x n < 1, z n‖ ≤ 21 := by
  let s := (Icc 1 N).filter fun n => 0 ≤ x n ∧ x n < 1
  let r := s.filter fun n => ¬x n < d
  let g := r.filter fun n => ¬1 - d < x n
  have low : d * ‖∑ n ∈ s with x n < d, z n‖ ≤ 9 := by
    apply short_run hd hd' _ z hz
    intro a ha b hb hab
    simp only [s, mem_filter, mem_Icc] at ha hb
    linarith [hgap a b hab hb.1.1.2]
  have high : d * ‖∑ n ∈ r with 1 - d < x n, z n‖ ≤ 9 := by
    apply short_run hd hd' _ z hz
    intro a ha b hb hab
    simp only [r, s, mem_filter, mem_Icc] at ha hb
    linarith [hgap a b hab hb.1.1.1.2]
  have mono (a b : ℕ) (hab : a ≤ b) (hb : b ≤ N) : x a ≤ x b := by
    have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
    linarith [hgap a b hab hb, mul_nonneg (sq_nonneg d) (sub_nonneg.mpr hab')]
  have mid : d * ‖∑ n ∈ g, z n‖ ≤ 3 := by
    obtain hg | hg := g.eq_empty_or_nonempty
    · simp [hg]
    let a := g.min' hg
    let b := g.max' hg
    have mem (n) : n ∈ g ↔ (1 ≤ n ∧ n ≤ N) ∧ d ≤ x n ∧ x n ≤ 1 - d := by
      simp only [g, r, s, mem_filter, mem_Icc, not_lt]
      grind
    have ha := (mem a).mp (g.min'_mem hg)
    have hb := (mem b).mp (g.max'_mem hg)
    have hab : a ≤ b := g.min'_le b (g.max'_mem hg)
    have hbounds (n) (hn : n ∈ Icc a b) : d ≤ x n ∧ x n ≤ 1 - d := by
      obtain ⟨han, hnb⟩ := mem_Icc.mp hn
      exact ⟨ha.2.1.trans (mono a n han (hnb.trans hb.1.2)),
        (mono n b hnb hb.1.2).trans hb.2.2⟩
    have eq : g = Icc a b := by
      ext n
      constructor
      · exact fun hn => mem_Icc.mpr ⟨g.min'_le n hn, g.le_max' n hn⟩
      · intro hn
        exact (mem n).mpr ⟨⟨ha.1.1.trans (mem_Icc.mp hn).1,
          (mem_Icc.mp hn).2.trans hb.1.2⟩, hbounds n hn⟩
    rw [eq]
    exact good_run hd hab z hz x hbounds
      (fun n _ hn => mono n _ (Nat.le_succ n) ((Nat.succ_le_of_lt hn).trans hb.1.2)) he
  change d * ‖∑ n ∈ s, z n‖ ≤ 21
  rw [← sum_filter_add_sum_filter_not s (fun n => x n < d) z,
    ← sum_filter_add_sum_filter_not r (fun n => 1 - d < x n) z]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) hd.le).trans ?_
  rw [mul_add]
  refine (add_le_add low (mul_le_mul_of_nonneg_left (norm_add_le _ _) hd.le)).trans ?_
  rw [mul_add]
  exact (add_le_add le_rfl (add_le_add high mid)).trans (by norm_num)

private lemma shifted_step (m : ℝ) (j n : ℕ) :
    phase (m * root (n + 1)) = phase (m * inc n - j) * phase (m * root n) := by
  have hj := Complex.exp_int_mul_two_pi_mul_I (-(j : ℤ))
  push_cast at hj
  unfold phase inc
  rw [← Complex.exp_add, ← mul_one (Complex.exp (2 * π * Complex.I * ↑(m * root (n + 1)))),
    ← hj, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- With `d² = m / √t`, successive increments of the phase argument are separated
by at least `d² / 8`. Group them by integer part when `d ≤ 1`; otherwise the
triangle inequality suffices. -/
private lemma scaled_sum {t m d : ℝ} (ht : 1 ≤ t) (hm : 1 ≤ m) (hd : 0 < d)
    (hd2 : d ^ 2 * √t = m) :
    d * ‖∑ n ∈ Icc 1 ⌊t⌋₊, phase (m * root n)‖ ≤ 63 * (m * √t) := by
  have ht0 : 0 < t := by linarith
  have hm0 : 0 < m := by linarith
  have hmt : 1 ≤ m * √t := one_le_mul_of_one_le_of_one_le hm (Real.one_le_sqrt.mpr ht)
  have hfloor := Nat.floor_le ht0.le
  let z (n : ℕ) := phase (m * root n)
  have hz (n) : ‖z n‖ = 1 := phase_norm _
  change d * ‖∑ n ∈ Icc 1 ⌊t⌋₊, z n‖ ≤ _
  rcases le_total d 1 with hd' | hd'
  · let J := range (⌊2 * (m * √t)⌋₊ + 1)
    let idx (n : ℕ) := ⌊m * inc n⌋₊
    have cover (n) (hn : n ∈ Icc 1 ⌊t⌋₊) : idx n ∈ J := by
      have hn' : (n : ℝ) ≤ t := (Nat.cast_le.mpr (mem_Icc.mp hn).2).trans hfloor
      have hi : inc n ≤ 2 * √t := by
        apply (sq_le_sq₀ (inc_nonneg n) (by positivity)).mp
        rw [mul_pow, sq_sqrt ht0.le]
        linarith [inc_sq n]
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono (by
        linarith only [mul_le_mul_of_nonneg_left hi hm0.le] : m * inc n ≤ 2 * (m * √t))))
    have block (j : ℕ) : d * ‖∑ n ∈ Icc 1 ⌊t⌋₊ with idx n = j, z n‖ ≤ 21 := by
      let x (n : ℕ) := m * inc n - j
      have eq : ((Icc 1 ⌊t⌋₊).filter fun n => idx n = j) =
          ((Icc 1 ⌊t⌋₊).filter fun n => 0 ≤ x n ∧ x n < 1) := by
        apply filter_congr
        intro n _
        dsimp only [idx]
        rw [Nat.floor_eq_iff (mul_nonneg hm0.le (inc_nonneg n))]
        dsimp [x]
        constructor <;> intro h <;> constructor <;> linarith
      rw [eq]
      apply unit_block hd hd' _ z hz x _ (shifted_step m j)
      intro a b hab hb
      have hg := spacing hab ((Nat.cast_le.mpr hb).trans hfloor)
      dsimp only [x]
      rw [← hd2]
      linarith only [mul_le_mul_of_nonneg_left hg (sq_nonneg d)]
    rw [← sum_fiberwise_of_maps_to cover z]
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hd.le).trans ?_
    rw [mul_sum]
    refine (sum_le_sum (fun j _ => block j)).trans ?_
    simp only [J, sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    linarith [Nat.floor_le (show 0 ≤ 2 * (m * √t) by positivity)]
  · have trivialBound : ‖∑ n ∈ Icc 1 ⌊t⌋₊, z n‖ ≤ t := by
      refine le_trans ?_ hfloor
      simpa [hz, Nat.card_Icc] using norm_sum_le (Icc 1 ⌊t⌋₊) z
    have hdt : d ^ 2 * t = m * √t := by rw [← hd2, mul_assoc, mul_self_sqrt ht0.le]
    linarith only [mul_le_mul_of_nonneg_left trivialBound hd.le, hdt, hmt,
      mul_le_mul_of_nonneg_right (show d ≤ d ^ 2 by nlinarith) ht0.le]

private lemma sum_pos {t m : ℝ} (ht : 1 ≤ t) (hm : 1 ≤ m) :
    ‖∑ n ∈ Icc 1 ⌊t⌋₊, phase (m * root n)‖ ≤ 63 * √m * t ^ (3 / 4 : ℝ) := by
  have ht0 : 0 < t := by linarith
  have hm0 : 0 < m := by linarith
  let d := √m / t ^ (1 / 4 : ℝ)
  have hd : 0 < d := by dsimp [d]; positivity
  have h2 : d ^ 2 * √t = m := by
    dsimp [d]
    rw [div_pow, sq_sqrt hm0.le, ← rpow_mul_natCast ht0.le, sqrt_eq_rpow,
      show (1 / 4 : ℝ) * ((2 : ℕ) : ℝ) = 1 / 2 by norm_num, div_mul_cancel₀ _ (by positivity)]
  apply (mul_le_mul_iff_right₀ hd).mp
  refine (scaled_sum ht hm hd h2).trans_eq ?_
  dsimp [d]
  rw [show (3 / 4 : ℝ) = 1 / 4 + 1 / 2 by norm_num, rpow_add ht0, ← sqrt_eq_rpow]
  field_simp
  rw [sq_sqrt hm0.le]

private lemma exp_sum {t : ℝ} (ht : 1 ≤ t) {m : ℤ} (hm : m ≠ 0) :
    ‖∑ n ∈ Icc 1 ⌊t⌋₊, Complex.exp (2 * π * Complex.I * (m : ℂ) * (root n : ℂ))‖ ≤
      63 * √|(m : ℝ)| * t ^ (3 / 4 : ℝ) := by
  have h : 1 ≤ |(m : ℝ)| := by
    exact_mod_cast (show (1 : ℤ) ≤ |m| from Int.add_one_le_iff.mpr (abs_pos.mpr hm))
  refine le_trans (le_of_eq ?_) (sum_pos ht h)
  rcases le_total 0 (m : ℝ) with hp | hn
  · simp [abs_of_nonneg hp, phase, mul_assoc]
  · rw [abs_of_nonpos hn,
      ← Complex.norm_conj (∑ n ∈ Icc 1 ⌊t⌋₊, phase (-(m : ℝ) * root n)), map_sum]
    congr 1
    apply sum_congr rfl
    intro n _
    rw [phase, ← Complex.exp_conj]
    push_cast
    simp [mul_assoc, show (starRingEnd ℂ) 2 = 2 by rw [← one_add_one_eq_two, map_add, map_one]]

/-- The square-root loss in frequency still leaves a summable majorant for
Fourier coefficients with quadratic decay. -/
private lemma estimate (g : ℝ → ℝ) (c : ℤ → ℂ) (μ C : ℝ) (h0 : c 0 = μ)
    (hc : ∀ m : ℤ, m ≠ 0 → ‖c m‖ ≤ C / (m : ℝ) ^ 2)
    (hlim : TendstoUniformly (fun (H : ℕ) (u : ℝ) => ∑ m ∈ Icc (-(H : ℤ)) H,
      c m * Complex.exp (2 * π * Complex.I * (m : ℂ) * (u : ℂ)))
      (fun u => (g u : ℂ)) atTop) :
    ∃ B : ℝ, ∀ t : ℝ, 1 ≤ t →
      |∑ n ∈ Icc 1 ⌊t⌋₊, g (root n) - t * μ| ≤ B * t ^ (3 / 4 : ℝ) := by
  let w (m : ℤ) := |(m : ℝ)| ^ (-(3 / 2) : ℝ)
  have hw : Summable w := Real.summable_abs_int_rpow (by norm_num)
  have hC : 0 ≤ C := (norm_nonneg (c 1)).trans (by simpa using hc 1 one_ne_zero)
  refine ⟨(∑' m, w m) * (63 * C) + |μ|, fun t ht => ?_⟩
  have ht0 : 0 < t := by linarith
  let S := Icc 1 ⌊t⌋₊
  let F (m : ℤ) (n : ℕ) := Complex.exp (2 * π * Complex.I * (m : ℂ) * (root n : ℂ))
  let T (m : ℤ) := c m * ∑ n ∈ S, F m n
  let J (H : ℕ) := Icc (-(H : ℤ)) H
  have hT (m : ℤ) (hm : m ≠ 0) : ‖T m‖ ≤ w m * (63 * C * t ^ (3 / 4 : ℝ)) := by
    have hm' : |(m : ℝ)| ≠ 0 := abs_ne_zero.mpr (Int.cast_ne_zero.mpr hm)
    have he : w m = √|(m : ℝ)| / (m : ℝ) ^ 2 := by
      unfold w
      rw [show (-(3 / 2) : ℝ) = 1 / 2 - ((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_sub_natCast hm', ← sqrt_eq_rpow, sq_abs]
    dsimp only [T]
    rw [norm_mul, he]
    refine (mul_le_mul (hc m hm) (exp_sum ht hm) (norm_nonneg _) (by positivity)).trans_eq ?_
    ring
  have hJ (H : ℕ) : ‖∑ m ∈ (J H).erase 0, T m‖ ≤
      (∑' m, w m) * (63 * C * t ^ (3 / 4 : ℝ)) := by
    refine (norm_sum_le_of_le _ (fun m hm => hT m (mem_erase.mp hm).1)).trans ?_
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (hw.sum_le_tsum _ (fun i _ => by unfold w; positivity))
      (by positivity)
  have hsum : Tendsto (fun H => ∑ m ∈ J H, T m) atTop
      (𝓝 ((∑ n ∈ S, g (root n) : ℝ) : ℂ)) := by
    simp only [T, mul_sum, Complex.ofReal_sum]
    simp_rw [sum_comm (s := J _)]
    exact tendsto_finsetSum S (fun n _ => hlim.tendsto_at (root n))
  have hbound : |∑ n ∈ S, g (root n) - (⌊t⌋₊ : ℝ) * μ| ≤
      (∑' m, w m) * (63 * C * t ^ (3 / 4 : ℝ)) := by
    have hz : T 0 = ↑((⌊t⌋₊ : ℝ) * μ) := by simp [T, F, S, h0, Nat.card_Icc, mul_comm]
    have h := (hsum.sub_const (T 0)).norm
    rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub, ← hz]
    apply le_of_tendsto h
    filter_upwards with H
    have hm : (0 : ℤ) ∈ J H := mem_Icc.mpr ⟨by simp, by simp⟩
    change ‖∑ m ∈ J H, T m - T 0‖ ≤ _
    rw [← sum_erase_add _ T hm, add_sub_cancel_right]
    exact hJ H
  have hfloor : |(⌊t⌋₊ : ℝ) - t| ≤ t ^ (3 / 4 : ℝ) := by
    refine le_trans ?_ (one_le_rpow ht (by norm_num : (0 : ℝ) ≤ 3 / 4))
    exact abs_le.mpr ⟨by linarith [Nat.lt_floor_add_one t], by linarith [Nat.floor_le ht0.le]⟩
  change |∑ n ∈ S, g (root n) - t * μ| ≤ _
  rw [show ∑ n ∈ S, g (root n) - t * μ =
      (∑ n ∈ S, g (root n) - (⌊t⌋₊ : ℝ) * μ) + ((⌊t⌋₊ : ℝ) - t) * μ by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  exact (add_le_add hbound (mul_le_mul_of_nonneg_right hfloor (abs_nonneg μ))).trans_eq (by ring)

end
end SquarePyramidalMoments

/-- **Power sums of the distance from the square root of a square pyramidal number to the nearest
integer.** Let $P_n$ be the $n$-th square pyramidal number and write
$\|x\| = |x - \operatorname{round}(x)|$ for the distance from a real $x$ to the nearest integer.
For every positive integer $k$ there is a real constant $C_k$ such that for every real $t \ge 1$,
$$\Bigl|\sum_{1 \le n \le t} \|\sqrt{P_n}\|^k - \frac{t}{2^k (k + 1)}\Bigr| \le C_k t^{3/4},$$
that is, with $\mu_k = 1/(2^k (k + 1))$ and $G_k(t) = \sum_{1 \le n \le t} \|\sqrt{P_n}\|^k$,
one has $G_k(t) = \mu_k t + O_k(t^{3/4})$.

Here $\sqrt{P_n} = \sqrt{n(n+1)(2n+1)/6}$.

Source: Anji Dong, Katerina Saettone, Kendra Song and Alexandru Zaharescu, *An Equidistribution
Result for Differences Associated with Square Pyramidal Numbers*, Journal of Integer Sequences 29
(2026), Article 26.5.5, Lemma 11 (`jis-2026-26.5.5-lem-11`) (not read; unverified). -/
public theorem sum_dist_round_sqrt_squarePyramidal_pow (k : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℝ, ∀ t : ℝ, 1 ≤ t →
      |∑ n ∈ Finset.Icc 1 ⌊t⌋₊, |Real.sqrt (squarePyramidalNumber n) -
            round (Real.sqrt (squarePyramidalNumber n))| ^ k -
          t / (2 ^ k * ((k : ℝ) + 1))| ≤ C * t ^ (3 / 4 : ℝ) := by
  obtain ⟨h0, ⟨C, hc⟩, _, hlim, _⟩ := dist_round_pow_fourier_expansion k hk
  simpa only [SquarePyramidalMoments.root, one_div, ← div_eq_mul_inv] using
    SquarePyramidalMoments.estimate (fun u => |u - round u| ^ k) _ _ C h0 hc hlim

end MetaMathlibExt
