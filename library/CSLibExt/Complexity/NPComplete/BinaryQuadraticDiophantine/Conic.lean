/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.BinaryQuadraticDiophantine.Scale
public import CSLibExt.Complexity.NPComplete.BinaryQuadraticDiophantineDefs
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.GCongr

/-!
# Completing the square and recovering nonnegative coordinates

Large certificates use the discriminant and a norm equation. On the positive ray the sign of
the square root in the quadratic formula determines which of the two roots is used. All the
other cases have a small solution if they have any solution.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.BinaryQuadraticDiophantine

/-- The six signed coefficients in the order of `eval`. -/
structure Form where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  e : ℤ
  f : ℤ

/-- Interpret each component of the input as a signed integer. -/
def form (i : BinaryQuadraticDiophantineInstance) : Form :=
  ⟨intOf i.1, intOf i.2.1, intOf i.2.2.1, intOf i.2.2.2.1, intOf i.2.2.2.2.1, intOf i.2.2.2.2.2⟩

namespace Form

variable (p : Form)

/-- Exchange the two unknowns. -/
def swap : Form := ⟨p.c, p.b, p.a, p.e, p.d, p.f⟩

/-- Evaluate the signed form. -/
def apply (x y : ℤ) : ℤ := p.a * x ^ 2 + p.b * x * y + p.c * y ^ 2 + p.d * x + p.e * y + p.f

/-- A lower bound on the chosen height together with bounds on all six coefficients. -/
def Height (H : ℕ) : Prop := 100 ≤ H ∧ |p.a| ≤ H ∧ |p.b| ≤ H ∧ |p.c| ≤ H ∧
  |p.d| ≤ H ∧ |p.e| ≤ H ∧ |p.f| ≤ H

/-- Discriminant of the quadratic part. -/
def D := p.b ^ 2 - 4 * p.a * p.c

/-- Half the linear coefficient after completing the first square. -/
def E := p.b * p.d - 2 * p.a * p.e

/-- The constant term after completing the first square. -/
def F := p.d ^ 2 - 4 * p.a * p.f

/-- The required norm after completing both squares. -/
def N := p.E ^ 2 - p.D * p.F

/-- A common multiple of the two reconstruction denominators. -/
def M := |2 * p.a * p.D|

/-- Conditions on an oriented large point. `t` records the sign of the second coordinate
before orientation. The sign test compares the two terms of the quadratic formula. -/
def End (t u r : ℤ) : Prop :=
  p.a ≠ 0 ∧ p.c ≠ 0 ∧ 0 < p.D ∧ (t = 1 ∨ t = -1) ∧
  p.D ∣ u - p.E ∧ 2 * p.a * p.D ∣ p.D * t * r - p.b * (u - p.E) - p.d * p.D ∧
  ((0 < p.a * t ∧ (p.a * p.b ≤ 0 ∨ p.a * p.c < 0)) ∨
    (p.a * t < 0 ∧ p.a * p.b < 0 ∧ 0 < p.a * p.c))

/-- A direct witness fits in a fixed power of the height. -/
def Direct (H : ℕ) : Prop :=
  ∃ x y : ℕ, x ≤ H ^ 320 ∧ y ≤ H ^ 320 ∧ p.apply x y = 0

/-- The data required to compress a solution on an indefinite ray. -/
def Indefinite (H : ℕ) : Prop :=
  ScaleBound (H ^ 8) p.D ∧ 0 < p.M ∧ p.M ≤ (H : ℤ) ^ 8 ∧
    ∃ (t : ℤ) (w : ℤ√p.D), Large (H ^ 8) w ∧ w.norm = p.N ∧ p.End t w.re w.im

variable {p} {H : ℕ}

private theorem small_linear {a b c J x y : ℤ} (hJ : 1 ≤ J)
    (ha : |a| ≤ J) (hb : |b| ≤ J) (hc : |c| ≤ J) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (he : a * x + b * y + c = 0) :
    ∃ u v : ℤ, 0 ≤ u ∧ 0 ≤ v ∧ u ≤ 3 * J ^ 2 ∧ v ≤ 3 * J ^ 2 ∧ a * u + b * v + c = 0 := by
  classical
  have ex : ∃ m : ℕ, ∃ u v : ℤ, 0 ≤ u ∧ 0 ≤ v ∧ a * u + b * v + c = 0 ∧ u + v = m :=
    ⟨(x + y).toNat, x, y, hx, hy, he, by omega⟩
  obtain ⟨u, v, hu, hv, e, em⟩ := Nat.find_spec ex
  have small : u ≤ J ∨ v ≤ J := by
    by_contra! h
    suffices hstep : ∃ i j : ℤ, 0 ≤ i ∧ 0 ≤ j ∧ i + j < u + v ∧ a * i + b * j + c = 0 by
      obtain ⟨i, j, hi, hj, hs, he'⟩ := hstep
      exact Nat.find_min ex (m := (i + j).toNat) (by omega) ⟨i, j, hi, hj, he', by omega⟩
    have ha₀ := abs_le.mp ha
    have hb₀ := abs_le.mp hb
    rcases lt_trichotomy a 0 with ha' | ha' | ha'
    · rcases le_or_gt b 0 with hb' | hb'
      · have : a ≤ -1 := by omega
        nlinarith [abs_le.mp hc, h.1]
      · exact ⟨u - b, v + a, by omega, by omega, by omega, by linear_combination e⟩
    · exact ⟨0, v, le_rfl, hv, by omega, by simpa [ha'] using e⟩
    · rcases lt_or_ge b 0 with hb' | hb'
      · exact ⟨u + b, v - a, by omega, by omega, by omega, by linear_combination e⟩
      · have : 1 ≤ a := by omega
        nlinarith [abs_le.mp hc, h.1]
  have bound {i j A C : ℤ} (hi : 0 ≤ i) (hi' : i ≤ J) (hj : 0 ≤ j) (ha : |A| ≤ J)
      (hc' : C ≠ 0) (e : A * i + C * j + c = 0) : j ≤ 3 * J ^ 2 := by
    calc
      _ ≤ |C| * j := le_mul_of_one_le_left hj (by have := abs_pos.mpr hc'; omega)
      _ = |-(A * i + c)| := by
        rw [← abs_of_nonneg hj, ← abs_mul, show C * j = -(A * i + c) by linarith]
      _ ≤ J * J + J := by
        rw [abs_neg]
        apply (abs_add_le _ _).trans
        rw [abs_mul, abs_of_nonneg hi]
        exact add_le_add (mul_le_mul ha hi' hi (by omega)) hc
      _ ≤ _ := by nlinarith
  by_cases haz : a = 0
  · by_cases hbz : b = 0
    · exact ⟨0, 0, le_rfl, le_rfl, by positivity, by positivity, by simpa [haz, hbz] using e⟩
    · have e' : a * 0 + b * v + c = 0 := by simpa [haz] using e
      exact ⟨0, v, le_rfl, hv, by positivity, bound le_rfl (by omega) hv ha hbz e', e'⟩
  by_cases hbz : b = 0
  · have e' : b * 0 + a * u + c = 0 := by simpa [hbz] using e
    exact ⟨u, 0, hu, le_rfl, bound le_rfl (by omega) hu hb haz e', by positivity,
      by simpa [hbz] using e⟩
  refine ⟨u, v, hu, hv, ?_, ?_, e⟩
  · exact small.elim (fun h => by nlinarith) fun h => bound hv h hu hb haz (by linarith)
  · exact small.elim (fun h => bound hu h hv ha hbz e) fun h => by nlinarith

private theorem direct_of_int {x y : ℤ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (bx : x ≤ (H : ℤ) ^ 320) (by' : y ≤ (H : ℤ) ^ 320) (he : p.apply x y = 0) : p.Direct H := by
  refine ⟨x.toNat, y.toNat, ?_, ?_, by rwa [Int.toNat_of_nonneg hx, Int.toNat_of_nonneg hy]⟩
  · exact Int.toNat_le.mpr (by push_cast; exact bx)
  · exact Int.toNat_le.mpr (by push_cast; exact by')

private theorem from_linear {a b c : ℤ} (h : (100 : ℤ) ≤ H)
    (ha : |a| ≤ (H : ℤ) ^ 12) (hb : |b| ≤ (H : ℤ) ^ 12) (hc : |c| ≤ (H : ℤ) ^ 12)
    {x y : ℕ} (he : a * x + b * y + c = 0)
    (hs : ∀ u v : ℤ, a * u + b * v + c = 0 → p.apply u v = 0) : p.Direct H := by
  have h1 : (1 : ℤ) ≤ H := by omega
  obtain ⟨u,v,hu,hv,bu,bv,e⟩ := small_linear (one_le_pow₀ h1) ha hb hc
    (Nat.cast_nonneg x) (Nat.cast_nonneg y) he
  have hb' : 3 * ((H : ℤ) ^ 12) ^ 2 ≤ (H : ℤ) ^ 320 := by
    calc
      _ ≤ (H : ℤ) * ((H : ℤ) ^ 12) ^ 2 := by gcongr; omega
      _ = (H : ℤ) ^ 25 := by ring
      _ ≤ _ := pow_le_pow_right₀ h1 (by decide)
  exact direct_of_int hu hv (bu.trans hb') (bv.trans hb') (hs _ _ e)

private theorem bounds (hp : p.Height H) :
    |p.D| ≤ (H : ℤ) ^ 3 ∧ |p.E| ≤ (H : ℤ) ^ 3 ∧ |p.F| ≤ (H : ℤ) ^ 3 ∧
      |p.N| ≤ (H : ℤ) ^ 8 ∧ p.M ≤ (H : ℤ) ^ 8 := by
  obtain ⟨hh, ha, hb, hc, hd, he, hf⟩ := hp
  have h : (100 : ℤ) ≤ H := by omega
  have h1 : (1 : ℤ) ≤ H := by omega
  have hs : (H : ℤ) ^ 2 + 4 * H * H ≤ (H : ℤ) ^ 3 := by
    nlinarith only [mul_le_mul_of_nonneg_right h (sq_nonneg (H : ℤ))]
  have hD : |p.D| ≤ (H : ℤ) ^ 3 := by
    apply (abs_sub _ _).trans
    simp only [abs_mul, abs_pow, abs_of_pos (by decide : (0 : ℤ) < 4)]
    exact le_trans (by gcongr) hs
  have hE : |p.E| ≤ (H : ℤ) ^ 3 := by
    apply (abs_sub _ _).trans
    simp only [abs_mul, abs_of_pos (by decide : (0 : ℤ) < 2)]
    rw [pow_two] at hs
    exact le_trans (by gcongr; norm_num) hs
  have hF : |p.F| ≤ (H : ℤ) ^ 3 := by
    apply (abs_sub _ _).trans
    simp only [abs_mul, abs_pow, abs_of_pos (by decide : (0 : ℤ) < 4)]
    exact le_trans (by gcongr) hs
  refine ⟨hD, hE, hF, ?_, ?_⟩
  · apply (abs_sub _ _).trans
    rw [abs_pow, abs_mul]
    calc
      _ ≤ ((H : ℤ) ^ 3) ^ 2 + (H : ℤ) ^ 3 * (H : ℤ) ^ 3 := by gcongr
      _ = 2 * (H : ℤ) ^ 6 := by ring
      _ ≤ (H : ℤ) * (H : ℤ) ^ 6 := by gcongr; omega
      _ ≤ _ := by rw [← pow_succ']; exact pow_le_pow_right₀ h1 (by decide)
  · simp only [M, abs_mul, abs_of_pos (by decide : (0 : ℤ) < 2)]
    calc
      _ ≤ (H : ℤ) * H * (H : ℤ) ^ 3 := by gcongr; omega
      _ = (H : ℤ) ^ 5 := by ring
      _ ≤ _ := pow_le_pow_right₀ h1 (by decide)

private theorem mixed (hp : p.Height H) (ha : p.a = 0) (hc : p.c = 0)
    {x y : ℕ} (he : p.apply x y = 0) : p.Direct H := by
  obtain ⟨hh, _, hb, _, hd, hE, hf⟩ := hp
  have h : (100 : ℤ) ≤ H := by omega
  have h1 : (1 : ℤ) ≤ H := by omega
  have h12 : (H : ℤ) ≤ (H : ℤ) ^ 12 := le_self_pow₀ h1 (by decide)
  by_cases h₀ : p.b = 0
  · apply from_linear h (hd.trans h12) (hE.trans h12) (hf.trans h12) (x := x) (y := y)
    · simpa [apply, ha, hc, h₀] using he
    · intro u v e; simpa [apply, ha, hc, h₀] using e
  have fac (u v : ℤ) : (p.b * u + p.e) * (p.b * v + p.d) - (p.d * p.e - p.b * p.f) =
      p.b * p.apply u v := by rw [apply, ha, hc]; ring
  have eq := fac x y
  rw [he, mul_zero, sub_eq_zero] at eq
  have hbnd : |p.d * p.e - p.b * p.f| ≤ 2 * (H : ℤ) ^ 2 := by
    apply (abs_sub _ _).trans
    rw [abs_mul, abs_mul, two_mul, pow_two]
    gcongr
  have bd {u d : ℤ} (hu : 0 ≤ u) (hd : |d| ≤ H) (h' : |p.b * u + d| ≤ 2 * (H : ℤ) ^ 2) :
      u ≤ (H : ℤ) ^ 320 := by
    have hpos : 1 ≤ |p.b| := by have := abs_pos.mpr h₀; omega
    have hle := abs_sub (p.b * u + d) d
    rw [add_sub_cancel_right, abs_mul, abs_of_nonneg hu] at hle
    calc
      _ ≤ |p.b| * u := le_mul_of_one_le_left hu hpos
      _ ≤ (H : ℤ) ^ 3 := by
        nlinarith only [hle, h', hd, le_self_pow₀ h1 (by decide : (2 : ℕ) ≠ 0),
          mul_le_mul_of_nonneg_right h (sq_nonneg (H : ℤ))]
      _ ≤ _ := pow_le_pow_right₀ h1 (by decide)
  by_cases hz : p.d * p.e - p.b * p.f = 0
  · rw [hz, mul_eq_zero] at eq
    rcases eq with hu | hv
    · refine direct_of_int (Nat.cast_nonneg x) le_rfl (bd (Nat.cast_nonneg x) hE
        (by rw [hu, abs_zero]; positivity)) (by positivity) (mul_left_cancel₀ h₀ ?_)
      rw [← fac, hu, hz]; ring
    · refine direct_of_int le_rfl (Nat.cast_nonneg y) (by positivity) (bd (Nat.cast_nonneg y) hd
        (by rw [hv, abs_zero]; positivity)) (mul_left_cancel₀ h₀ ?_)
      rw [← fac, hv, hz]; ring
  refine direct_of_int (Nat.cast_nonneg x) (Nat.cast_nonneg y) (bd (Nat.cast_nonneg x) hE ?_)
    (bd (Nat.cast_nonneg y) hd ?_) he
  · exact (Int.le_abs_of_dvd hz (by rw [abs_dvd, ← eq]; exact dvd_mul_right _ _)).trans hbnd
  · exact (Int.le_abs_of_dvd hz (by rw [abs_dvd, ← eq]; exact dvd_mul_left _ _)).trans hbnd

private theorem square_identity (p : Form) (x y : ℤ) :
    (2 * p.a * x + p.b * y + p.d) ^ 2 - (p.D * y ^ 2 + 2 * p.E * y + p.F) =
      4 * p.a * p.apply x y := by
  unfold apply D E F
  ring

private theorem norm_identity (p : Form) (x y : ℤ) :
    (p.D * y + p.E) ^ 2 - p.D * (2 * p.a * x + p.b * y + p.d) ^ 2 - p.N =
      -(4 * p.a * p.D) * p.apply x y := by
  unfold N
  linear_combination -p.D * square_identity p x y

private theorem dominant {A b c r J : ℤ} (hb : |b| ≤ J) (hc : |c| ≤ J)
    (hr : 2 * J + 1 ≤ |r|) (hA : 0 < A) : 0 < A * r ^ 2 + b * r + c := by
  have hj := (abs_nonneg _).trans hb
  have he : |b * r| ≤ J * |r| := by rw [abs_mul]; gcongr
  have h1 : 1 ≤ A := by omega
  have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg r)
  have h3 := mul_le_mul_of_nonneg_right hr (abs_nonneg r)
  rw [← sq, sq_abs] at h3
  nlinarith only [hj, h2, h3, hr, (abs_le.mp he).1, (abs_le.mp hc).1]

private theorem same_sign {A b c r s J : ℤ} (hb : |b| ≤ J) (hc : |c| ≤ J)
    (hr : 2 * J + 1 ≤ |r|) (hs : 2 * J + 1 ≤ |s|) (hrs : 0 < r * s)
    (h : 0 ≤ A * r ^ 2 + b * r + c) : 0 ≤ A * s ^ 2 + b * s + c := by
  rcases lt_trichotomy A 0 with ha | ha | ha
  · have hn := dominant (b := -b) (c := -c) (by rwa [abs_neg]) (by rwa [abs_neg]) hr
      (neg_pos.mpr ha)
    linarith
  · simp only [ha, zero_mul, zero_add] at h ⊢
    by_cases hb' : b = 0
    · simpa [hb'] using h
    have h1 : 1 ≤ |b| := by have := abs_pos.mpr hb'; omega
    have hx : J < |b * r| := by
      rw [abs_mul]; exact lt_of_lt_of_le (by omega) (le_mul_of_one_le_left (abs_nonneg r) h1)
    have hy : J < |b * s| := by
      rw [abs_mul]; exact lt_of_lt_of_le (by omega) (le_mul_of_one_le_left (abs_nonneg s) h1)
    have hxy : 0 < b * r * (b * s) := by
      rw [show b * r * (b * s) = b ^ 2 * (r * s) by ring]
      exact mul_pos (sq_pos_of_ne_zero hb') hrs
    have hp : 0 < b * r := by
      rcases lt_abs.mp hx with hh | hh <;> have := abs_le.mp hc <;> omega
    rw [abs_of_pos (pos_of_mul_pos_right hxy hp.le)] at hy
    have := abs_le.mp hc
    omega
  · exact (dominant hb hc hs ha).le

private theorem shrink {r s k A b c : ℤ} {u : ℕ} (h : (100 : ℤ) ≤ H)
    (hk : k ≠ 0) (hk' : |k| ≤ (H : ℤ) ^ 10) (ha : |A| ≤ (H : ℤ) ^ 10)
    (hb : |b| ≤ (H : ℤ) ^ 10) (hc : |c| ≤ (H : ℤ) ^ 10)
    (he : A * r ^ 2 + b * r + c = k * u) (hm : r ≡ s [ZMOD k])
    (hs : |s| ≤ (H : ℤ) ^ 30) (hr : r = s ∨
      (2 * (H : ℤ) ^ 20 + 1 ≤ |r| ∧ 2 * (H : ℤ) ^ 20 + 1 ≤ |s| ∧ 0 < r * s)) :
    ∃ v : ℤ, 0 ≤ v ∧ v ≤ (H : ℤ) ^ 320 ∧ A * s ^ 2 + b * s + c = k * v := by
  have h1 : (1 : ℤ) ≤ H := by omega
  have hmod := (((hm.pow 2).mul_left A).add (hm.mul_left b)).add_right c
  obtain ⟨v, hv⟩ := hmod.dvd_iff.mp (by rw [he]; exact dvd_mul_right _ _)
  have hpos : 0 ≤ k * A * r ^ 2 + k * b * r + k * c := by
    rw [show k * A * r ^ 2 + k * b * r + k * c = k * (A * r ^ 2 + b * r + c) by ring,
      he, ← mul_assoc, ← sq]
    positivity
  have hpos' : 0 ≤ k * A * s ^ 2 + k * b * s + k * c := by
    rcases hr with rfl | ⟨hr, hs', hsign⟩
    · exact hpos
    have hm' {x : ℤ} (hx : |x| ≤ (H : ℤ) ^ 10) : |k * x| ≤ (H : ℤ) ^ 20 := by
      rw [abs_mul, show (20 : ℕ) = 10 + 10 by decide, pow_add]; gcongr
    exact same_sign (hm' hb) (hm' hc) hr hs' hsign hpos
  rw [show k * A * s ^ 2 + k * b * s + k * c = k * (A * s ^ 2 + b * s + c) by ring,
    hv, ← mul_assoc, ← sq] at hpos'
  have hv' := nonneg_of_mul_nonneg_right hpos' (sq_pos_of_ne_zero hk)
  refine ⟨v, hv', ?_, hv⟩
  calc
    _ ≤ |k| * v := le_mul_of_one_le_left hv' (by have := abs_pos.mpr hk; omega)
    _ = |A * s ^ 2 + b * s + c| := by rw [hv, abs_mul, abs_of_nonneg hv']
    _ ≤ |A * s ^ 2| + |b * s| + |c| := (abs_add_le _ _).trans (by gcongr; exact abs_add_le _ _)
    _ ≤ (H : ℤ) ^ 10 * ((H : ℤ) ^ 30) ^ 2 + (H : ℤ) ^ 10 * (H : ℤ) ^ 30 + (H : ℤ) ^ 10 := by
      rw [abs_mul, abs_pow, abs_mul]; gcongr
    _ = (H : ℤ) ^ 70 + (H : ℤ) ^ 40 + (H : ℤ) ^ 10 := by ring
    _ ≤ (H : ℤ) ^ 71 := by
      rw [pow_succ _ 70]
      linarith only [one_le_pow₀ h1 (n := 70), pow_le_pow_right₀ h1 (by decide : 40 ≤ 70),
        pow_le_pow_right₀ h1 (by decide : 10 ≤ 70),
        mul_le_mul_of_nonneg_left h (show (0 : ℤ) ≤ (H : ℤ) ^ 70 by positivity)]
    _ ≤ _ := pow_le_pow_right₀ h1 (by decide)

private theorem representative (h : (100 : ℤ) ≤ H) {k : ℤ} (hk : k ≠ 0)
    (hk' : |k| ≤ (H : ℤ) ^ 10) (r : ℤ) :
    ∃ s : ℤ, r ≡ s [ZMOD k] ∧ |s| ≤ (H : ℤ) ^ 30 ∧ (r = s ∨
      (2 * (H : ℤ) ^ 20 + 1 ≤ |r| ∧ 2 * (H : ℤ) ^ 20 + 1 ≤ |s| ∧ 0 < r * s)) := by
  let L := 2 * (H : ℤ) ^ 20 + 1
  have h1 : (1 : ℤ) ≤ H := by omega
  have hl : 0 < L := by unfold L; positivity
  have hbig : L + |k| ≤ (H : ℤ) ^ 30 := by
    apply le_trans _ (pow_le_pow_right₀ h1 (by decide : 21 ≤ 30))
    rw [pow_succ _ 20]
    unfold L
    linarith only [hk', one_le_pow₀ h1 (n := 20), pow_le_pow_right₀ h1 (by decide : 10 ≤ 20),
      mul_le_mul_of_nonneg_left h (show (0 : ℤ) ≤ (H : ℤ) ^ 20 by positivity)]
  by_cases hr : L ≤ |r|
  · let s := L + (|r| - L) % k
    have hs : L ≤ s := le_add_of_nonneg_right (Int.emod_nonneg _ hk)
    have hs' : s ≤ (H : ℤ) ^ 30 := by
      apply le_trans _ hbig
      have := Int.emod_lt (|r| - L) hk
      rw [Int.natCast_natAbs] at this
      exact add_le_add_right this.le _
    have he : |r| ≡ s [ZMOD k] := by
      simpa [s] using ((Int.mod_modEq (|r| - L) k).symm.add_left L)
    rcases le_or_gt 0 r with hpos | hneg
    · rw [abs_of_nonneg hpos] at he
      exact ⟨s, he, by rwa [abs_of_pos (hl.trans_le hs)], Or.inr ⟨hr,
        by rwa [abs_of_pos (hl.trans_le hs)], mul_pos (by rw [abs_of_nonneg hpos] at hr; omega)
          (hl.trans_le hs)⟩⟩
    · rw [abs_of_neg hneg] at he
      refine ⟨-s, by simpa using he.neg, by rwa [abs_neg, abs_of_pos (hl.trans_le hs)],
        Or.inr ⟨hr, by rwa [abs_neg, abs_of_pos (hl.trans_le hs)], ?_⟩⟩
      exact mul_pos_of_neg_of_neg hneg (neg_neg_of_pos (hl.trans_le hs))
  · exact ⟨r, Int.ModEq.refl _, by have := abs_nonneg k; omega, Or.inl rfl⟩

private theorem parabolic (hp : p.Height H) (ha : p.a ≠ 0) (hD : p.D = 0)
    {x y : ℕ} (he : p.apply x y = 0) : p.Direct H := by
  obtain ⟨_, hE, hF, _, _⟩ := bounds hp
  obtain ⟨hh, ha', hb, _, hd, _, _⟩ := hp
  have h : (100 : ℤ) ≤ H := by omega
  have h1 : (1 : ℤ) ≤ H := by omega
  have h2 : (H : ℤ) ^ 2 ≤ (H : ℤ) ^ 12 := pow_le_pow_right₀ h1 (by decide)
  have h3 : (H : ℤ) ^ 3 ≤ (H : ℤ) ^ 10 := pow_le_pow_right₀ h1 (by decide)
  have h4 : (H : ℤ) ≤ (H : ℤ) ^ 10 := le_self_pow₀ h1 (by decide)
  let r := 2 * p.a * x + p.b * y + p.d
  have hr : r ^ 2 = 2 * p.E * y + p.F := by
    have := square_identity p x y
    rw [hD, zero_mul, zero_add, he, mul_zero, sub_eq_zero] at this
    exact this
  by_cases hz : p.E = 0
  · have hr' : |r| ≤ (H : ℤ) ^ 3 := by
      rw [hz, mul_zero, zero_mul, zero_add] at hr
      rw [← hr, abs_of_nonneg (sq_nonneg _)] at hF
      have : |r| ≤ r ^ 2 := by
        rw [← sq_abs]; exact Int.le_self_sq _
      exact this.trans hF
    have hdc : |p.d - r| ≤ (H : ℤ) ^ 12 := by
      apply (abs_sub _ _).trans
      apply le_trans _ (pow_le_pow_right₀ h1 (by decide : 4 ≤ 12))
      rw [pow_succ _ 3]
      linarith only [hd, hr', le_self_pow₀ h1 (by decide : (3 : ℕ) ≠ 0),
        mul_le_mul_of_nonneg_left h (show (0 : ℤ) ≤ (H : ℤ) ^ 3 by positivity)]
    apply from_linear (a := 2 * p.a) (b := p.b) (c := p.d - r) (x := x) (y := y) h
      (by
        rw [abs_mul, abs_of_pos (by decide : (0 : ℤ) < 2)]
        apply le_trans _ h2
        rw [sq]; gcongr; omega)
      (hb.trans (le_self_pow₀ h1 (by decide))) hdc (by unfold r; ring)
    intro u v e
    apply mul_left_cancel₀ (show 4 * p.a ≠ 0 by positivity)
    rw [← square_identity, hD, hz, show 2 * p.a * u + p.b * v + p.d = r by linarith]
    rw [hz] at hr
    linear_combination hr
  let k := 4 * p.a * p.E
  have hk : k ≠ 0 := by unfold k; exact mul_ne_zero (mul_ne_zero (by decide) ha) hz
  have bk : |k| ≤ (H : ℤ) ^ 10 := by
    unfold k
    rw [abs_mul, abs_mul, abs_of_pos (by decide : (0 : ℤ) < 4)]
    calc
      _ ≤ (H : ℤ) * H * (H : ℤ) ^ 3 := by gcongr; omega
      _ = (H : ℤ) ^ 5 := by ring
      _ ≤ _ := pow_le_pow_right₀ h1 (by decide)
  have bl {a : ℤ} (hh : |a| ≤ (H : ℤ) ^ 3) : |2 * a| ≤ (H : ℤ) ^ 10 := by
    rw [abs_mul, abs_of_pos (by decide : (0 : ℤ) < 2)]
    apply le_trans _ (pow_le_pow_right₀ h1 (by decide : 4 ≤ 10))
    rw [pow_succ' _ 3]; gcongr; omega
  have bc : |p.b * p.F - 2 * p.E * p.d| ≤ (H : ℤ) ^ 10 := by
    apply (abs_sub _ _).trans
    simp only [abs_mul, abs_of_pos (by decide : (0 : ℤ) < 2)]
    calc
      _ ≤ (H : ℤ) * (H : ℤ) ^ 3 + 2 * (H : ℤ) ^ 3 * H := by gcongr
      _ = 3 * (H : ℤ) ^ 4 := by ring
      _ ≤ (H : ℤ) ^ 5 := by rw [pow_succ' _ 4]; gcongr; omega
      _ ≤ _ := pow_le_pow_right₀ h1 (by decide)
  obtain ⟨s, hm, hs, hs'⟩ := representative h hk bk r
  have hex : -p.b * r ^ 2 + 2 * p.E * r + (p.b * p.F - 2 * p.E * p.d) = k * x := by
    unfold k
    rw [hr]
    unfold r
    ring
  have hey : 1 * r ^ 2 + 0 * r + -p.F = 2 * p.E * y := by linear_combination hr
  obtain ⟨u, hu, bu, eu⟩ := shrink h hk bk (by rw [abs_neg]; exact hb.trans h4) (bl hE) bc
    hex hm hs hs'
  have hdvd : 2 * p.E ∣ k := ⟨2 * p.a, by unfold k; ring⟩
  obtain ⟨v, hv, bv, ev⟩ := shrink h (mul_ne_zero (by decide) hz) (bl hE)
    (by rw [abs_one]; exact one_le_pow₀ h1) (by rw [abs_zero]; positivity)
    (by rw [abs_neg]; exact hF.trans h3) hey (hm.of_dvd hdvd) hs hs'
  refine direct_of_int hu hv bu bv (mul_left_cancel₀ (show 4 * p.a ≠ 0 from
    mul_ne_zero (by decide) ha) ?_)
  have er : 2 * p.a * u + p.b * v + p.d = s := by
    apply mul_left_cancel₀ (show 2 * p.E ≠ 0 from mul_ne_zero (by decide) hz)
    unfold k at eu
    linear_combination -eu - p.b * ev
  rw [← square_identity, hD, er]
  linear_combination ev

-- On this ray the sign of the root can be read without evaluating a square root.
private theorem ray (hp : p.Height H) (ha : p.a ≠ 0) (hc : p.c ≠ 0) (hD : 0 < p.D)
    {t r x y : ℤ} (hy : 2 * (H : ℤ) + 1 ≤ y) (hr : 0 < r)
    (ht : t = 1 ∨ t = -1) (he : p.apply x y = 0) (her : 2 * p.a * x + p.b * y + p.d = t * r) :
    0 ≤ x ↔ ((0 < p.a * t ∧ (p.a * p.b ≤ 0 ∨ p.a * p.c < 0)) ∨
      (p.a * t < 0 ∧ p.a * p.b < 0 ∧ 0 < p.a * p.c)) := by
  obtain ⟨hh, _, _, _, hd, he', hf⟩ := hp
  let u := p.a * (t * r)
  let v := p.a * (p.b * y + p.d)
  have hy' : 2 * (H : ℤ) + 1 ≤ |y| := hy.trans (le_abs_self _)
  have hu : u = p.a * t * r := (mul_assoc _ _ _).symm
  have hu' : 0 < u ↔ 0 < p.a * t := by rw [hu, mul_pos_iff_of_pos_right hr]
  have hn : u < 0 ↔ p.a * t < 0 := by
    rw [hu, ← mul_lt_mul_iff_left₀ hr (b := p.a * t) (c := 0), zero_mul]
  have hx : 0 ≤ x ↔ v ≤ u := by
    have h : u - v = 2 * p.a ^ 2 * x := by unfold u v; rw [← her]; ring
    rw [← sub_nonneg (a := u) (b := v), h, mul_nonneg_iff_of_pos_left (by positivity)]
  have hs : u ^ 2 - v ^ 2 = -(4 * p.a ^ 2) *
      (p.a * (p.c * y ^ 2 + p.e * y + p.f)) := by
    unfold u v
    rw [← her]
    unfold apply at he
    linear_combination 4 * p.a ^ 3 * he
  have prod {c e f : ℤ} (he : |e| ≤ H) (hf : |f| ≤ H) (hc : c ≠ 0) :
      0 < c * (c * y ^ 2 + e * y + f) := by
    rcases lt_or_gt_of_ne hc with h | h
    · apply mul_pos_of_neg_of_neg h
      have := dominant (b := -e) (c := -f) (by rwa [abs_neg]) (by rwa [abs_neg]) hy'
        (neg_pos.mpr h)
      linarith
    · exact mul_pos h (dominant he hf hy' h)
  have hc' := prod he' hf hc
  have hsg := mul_pos (sq_pos_of_ne_zero ha) hc'
  have eq : (u ^ 2 - v ^ 2) * (p.a * p.c) =
      -(4 * p.a ^ 2 * (p.a ^ 2 * (p.c * (p.c * y ^ 2 + p.e * y + p.f)))) := by
    rw [hs]; ring
  have hsg' : (u ^ 2 - v ^ 2) * (p.a * p.c) < 0 := by
    rw [eq]; exact neg_neg_of_pos (mul_pos (by positivity) hsg)
  rw [hx, ← hu', ← hn]
  rcases lt_or_gt_of_ne (mul_ne_zero ha hc) with h | h
  · have ha' : |v| < |u| := sq_lt_sq.mp (sub_pos.mp (pos_of_mul_neg_left hsg' h.le))
    rcases lt_abs.mp ha' with h' | h' <;> have := abs_nonneg v <;>
      have := le_abs_self v <;> have := neg_le_abs v <;> omega
  · have ha' : |u| < |v| := sq_lt_sq.mp (sub_neg.mp (neg_of_mul_neg_left hsg' h.le))
    have hb : p.b ≠ 0 := by unfold D at hD; intro hz; rw [hz] at hD; nlinarith
    have hb'' : 0 < p.b * (p.b * y + p.d) := by
      rcases lt_or_gt_of_ne hb with hh | hh
      · apply mul_pos_of_neg_of_neg hh
        have h₁ : p.b ≤ -1 := by omega
        nlinarith only [h₁, hy, abs_le.mp hd, Nat.cast_nonneg (α := ℤ) H]
      · apply mul_pos hh
        have h₁ : 1 ≤ p.b := by omega
        nlinarith only [h₁, hy, abs_le.mp hd, Nat.cast_nonneg (α := ℤ) H]
    have hv : 0 < v * (p.a * p.b) := by
      convert mul_pos (sq_pos_of_ne_zero ha) hb'' using 1
      unfold v; ring
    have hu0 : u ≠ 0 := by rw [hu]; exact mul_ne_zero (mul_ne_zero ha (by omega)) hr.ne'
    rcases mul_pos_iff.mp hv with ⟨hv, hb⟩ | ⟨hv, hb⟩
    · rw [abs_of_pos hv] at ha'
      have := le_abs_self u
      omega
    · rw [abs_of_neg hv] at ha'
      have := neg_le_abs u
      omega

private theorem small_point (hp : p.Height H) (ha : p.a ≠ 0) (hD : p.D ≠ 0)
    {x y : ℕ} (he : p.apply x y = 0) (hu : |p.D * y + p.E| ≤ (H : ℤ) ^ 98) :
    p.Direct H := by
  obtain ⟨_, hE, _, hN, _⟩ := bounds hp
  obtain ⟨hh, _, hb, _, hd, _, _⟩ := hp
  have h : (100 : ℤ) ≤ H := by omega
  have h1 : (1 : ℤ) ≤ H := by omega
  have hy : (y : ℤ) ≤ (H : ℤ) ^ 99 := by
    calc
      _ ≤ |p.D| * y := le_mul_of_one_le_left (Nat.cast_nonneg _) (by have := abs_pos.mpr hD; omega)
      _ = |p.D * y| := by rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℤ) y)]
      _ ≤ |p.D * y + p.E| + |p.E| := by simpa using abs_sub (p.D * y + p.E) p.E
      _ ≤ _ := by
        rw [pow_succ _ 98]
        linarith only [hu, hE, pow_le_pow_right₀ h1 (by decide : 3 ≤ 98), one_le_pow₀ h1 (n := 98),
          mul_le_mul_of_nonneg_left h (show (0 : ℤ) ≤ (H : ℤ) ^ 98 by positivity)]
  let r := 2 * p.a * x + p.b * y + p.d
  have hr : |r| ≤ (H : ℤ) ^ 197 := by
    have he' : p.D * r ^ 2 = (p.D * y + p.E) ^ 2 - p.N := by
      unfold r
      have hn := norm_identity p x y
      rw [he, mul_zero] at hn
      linarith only [hn]
    calc
      _ ≤ r ^ 2 := by simpa only [sq_abs] using Int.le_self_sq |r|
      _ ≤ |p.D| * r ^ 2 := le_mul_of_one_le_left (sq_nonneg _) (by have := abs_pos.mpr hD; omega)
      _ = |(p.D * y + p.E) ^ 2 - p.N| := by rw [← he', abs_mul, abs_of_nonneg (sq_nonneg r)]
      _ ≤ |p.D * y + p.E| ^ 2 + |p.N| := by rw [← abs_pow]; exact abs_sub _ _
      _ ≤ ((H : ℤ) ^ 98) ^ 2 + (H : ℤ) ^ 8 := by gcongr
      _ ≤ _ := by
        rw [← pow_mul, show 98 * 2 = 196 by decide, pow_succ _ 196]
        linarith only [pow_le_pow_right₀ h1 (by decide : 8 ≤ 196), one_le_pow₀ h1 (n := 196),
          mul_le_mul_of_nonneg_left h (show (0 : ℤ) ≤ (H : ℤ) ^ 196 by positivity)]
  apply direct_of_int (Nat.cast_nonneg x) (Nat.cast_nonneg y) _
    (hy.trans (pow_le_pow_right₀ h1 (by decide))) he
  calc
    _ ≤ |2 * p.a| * x := le_mul_of_one_le_left (Nat.cast_nonneg _)
      (by have := abs_pos.mpr (mul_ne_zero (by decide : (2 : ℤ) ≠ 0) ha); omega)
    _ = |r - p.d - p.b * y| := by
      rw [show r - p.d - p.b * y = 2 * p.a * x by unfold r; ring,
        abs_mul (2 * p.a), abs_of_nonneg (Nat.cast_nonneg (α := ℤ) x)]
    _ ≤ |r| + |p.d| + |p.b * y| := (abs_sub _ _).trans (by gcongr; exact abs_sub _ _)
    _ ≤ (H : ℤ) ^ 197 + H + (H : ℤ) * (H : ℤ) ^ 99 := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℤ) y)]; gcongr
    _ ≤ (H : ℤ) ^ 198 := by
      rw [← pow_succ' _ 99, show 99 + 1 = 100 by decide, pow_succ _ 197]
      linarith only [pow_le_pow_right₀ h1 (by decide : 100 ≤ 197),
        le_self_pow₀ h1 (by decide : 197 ≠ 0), one_le_pow₀ h1 (n := 197),
        mul_le_mul_of_nonneg_left h (show (0 : ℤ) ≤ (H : ℤ) ^ 197 by positivity)]
    _ ≤ _ := pow_le_pow_right₀ h1 (by decide)

private theorem split_line (hp : p.Height H) (ha : p.a ≠ 0) (hD : p.D ≠ 0) (hn : p.N = 0)
    {s : ℤ} (hs : p.D = s * s) {x y : ℕ}
    (he : p.D * y + p.E = s * (2 * p.a * x + p.b * y + p.d)) : p.Direct H := by
  obtain ⟨hd, hE, _, _, _⟩ := bounds hp
  obtain ⟨hh, ha', hb, _, hd', _, _⟩ := hp
  have h : (100 : ℤ) ≤ H := by omega
  have h1 : (1 : ℤ) ≤ H := by omega
  have hs' : |s| ≤ (H : ℤ) ^ 3 := by
    apply le_trans _ hd
    rw [hs, ← sq, abs_of_nonneg (sq_nonneg s)]
    simpa only [sq_abs] using Int.le_self_sq |s|
  have hb' {a b : ℤ} (ha : |a| ≤ H) (hb : |b| ≤ (H : ℤ) ^ 3) :
      |s * a - b| ≤ (H : ℤ) ^ 12 := by
    apply (abs_sub _ _).trans
    rw [abs_mul]
    calc
      _ ≤ (H : ℤ) ^ 3 * H + (H : ℤ) ^ 3 := by gcongr
      _ ≤ (H : ℤ) ^ 5 := by
        rw [← pow_succ, show 3 + 1 = 4 by decide, pow_succ _ 4]
        linarith only [one_le_pow₀ h1 (n := 4), pow_le_pow_right₀ h1 (by decide : 3 ≤ 4),
          mul_le_mul_of_nonneg_left h (show (0 : ℤ) ≤ (H : ℤ) ^ 4 by positivity)]
      _ ≤ _ := pow_le_pow_right₀ h1 (by decide)
  have hsa : |2 * s * p.a| ≤ (H : ℤ) ^ 12 := by
    rw [abs_mul, abs_mul, abs_of_pos (by decide : (0 : ℤ) < 2)]
    calc
      _ ≤ (H : ℤ) * (H : ℤ) ^ 3 * H := by gcongr; omega
      _ = (H : ℤ) ^ 5 := by ring
      _ ≤ _ := pow_le_pow_right₀ h1 (by decide)
  apply from_linear (x := x) (y := y) h hsa (hb' hb hd) (hb' hd' hE) (by linear_combination -he)
  intro u v e
  have he' : p.D * v + p.E = s * (2 * p.a * u + p.b * v + p.d) := by linear_combination -e
  apply mul_left_cancel₀ (show -(4 * p.a * p.D) ≠ 0 from
    neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (by decide) ha) hD))
  rw [← norm_identity, hn, he', hs]
  ring

private theorem high_y (hp : p.Height H) (hd : 0 < p.D) {y : ℤ}
    (hu : (H : ℤ) ^ 8 < p.D * y + p.E) : 2 * (H : ℤ) + 1 ≤ y := by
  obtain ⟨hD, hE, _, _, _⟩ := bounds hp
  have h : (100 : ℤ) ≤ H := by have := hp.1; omega
  have h1 : (1 : ℤ) ≤ H := by omega
  by_contra! hh
  have hy : y ≤ 2 * (H : ℤ) := by omega
  have hle : p.D * y ≤ (H : ℤ) ^ 3 * (2 * H) :=
    (mul_le_mul_of_nonneg_left hy hd.le).trans (mul_le_mul_of_nonneg_right
      ((le_abs_self _).trans hD) (by positivity))
  have he := (le_abs_self _).trans hE
  apply hu.not_ge
  apply le_trans _ (pow_le_pow_right₀ h1 (by decide : 5 ≤ 8))
  linarith only [hle, he, pow_le_pow_right₀ h1 (by decide : 3 ≤ 4), one_le_pow₀ h1 (n := 4),
    mul_le_mul_of_nonneg_left h (show (0 : ℤ) ≤ (H : ℤ) ^ 4 by positivity)]

private theorem regular (hp : p.Height H) (ha : p.a ≠ 0) (hD : p.D ≠ 0)
    {x y : ℕ} (he : p.apply x y = 0) : p.Direct H ∨ p.Indefinite H := by
  let u := p.D * (y : ℤ) + p.E
  let r := 2 * p.a * (x : ℤ) + p.b * y + p.d
  have hn : u ^ 2 - p.D * r ^ 2 = p.N := by
    have := norm_identity p x y
    rwa [he, mul_zero, sub_eq_zero] at this
  by_cases hsmall : |u| ≤ (H : ℤ) ^ 98
  · exact Or.inl (small_point hp ha hD he hsmall)
  obtain ⟨hd, he', _, hN, hM⟩ := bounds hp
  have h : (100 : ℤ) ≤ H := by have := hp.1; omega
  have h1 : (1 : ℤ) ≤ H := by omega
  have hbig : (H : ℤ) ^ 8 < |u| := (pow_le_pow_right₀ h1 (by decide : 8 ≤ 98)).trans_lt
    (lt_of_not_ge hsmall)
  have hlarge : p.N < u ^ 2 := ((le_abs_self _).trans hN).trans_lt
    (hbig.trans_le (by simpa only [sq_abs] using Int.le_self_sq |u|))
  have hpos : 0 < p.D * r ^ 2 := by linarith only [hn, hlarge]
  have hd' := pos_of_mul_pos_left hpos (sq_nonneg _)
  have hr : r ≠ 0 := by intro e; rw [e] at hpos; simp at hpos
  have hu : (H : ℤ) ^ 98 < u := by
    have h₁ := (neg_le_abs p.E).trans (he'.trans (pow_le_pow_right₀ h1 (by decide : 3 ≤ 98)))
    have h₂ := mul_nonneg hd'.le (Nat.cast_nonneg (α := ℤ) y)
    rcases lt_abs.mp (lt_of_not_ge hsmall) with hh | hh
    · exact hh
    · unfold u at hh; linarith
  by_cases hsq : ∃ s : ℤ, p.D = s * s
  · obtain ⟨s, hs⟩ := hsq
    have hf : (u - s * r) * (u + s * r) = p.N := by rw [← hn, hs]; ring
    by_cases hz : p.N = 0
    · rw [hz, mul_eq_zero] at hf
      rcases hf with h' | h'
      · exact Or.inl (split_line hp ha hD hz hs (x := x) (y := y) (sub_eq_zero.mp h'))
      · exact Or.inl (split_line hp ha hD hz (s := -s) (by rw [neg_mul_neg, ← hs])
          (x := x) (y := y) (by rw [neg_mul]; exact eq_neg_of_add_eq_zero_left h'))
    have h₁ : u - s * r ≤ |p.N| := Int.le_abs_of_dvd hz (by rw [← hf]; exact dvd_mul_right _ _)
    have h₂ : u + s * r ≤ |p.N| := Int.le_abs_of_dvd hz (by rw [← hf]; exact dvd_mul_left _ _)
    exfalso
    linarith only [h₁, h₂, hu, hN, pow_le_pow_right₀ h1 (by decide : 8 ≤ 98)]
  have ns : ∀ s : ℤ, p.D ≠ s * s := fun s hs => hsq ⟨s, hs⟩
  have hc : p.c ≠ 0 := by
    intro e
    exact ns p.b (by simp [D, e, sq])
  have hs : ScaleBound (H ^ 8) p.D := by
    refine ⟨hp.1.trans (le_self_pow₀ (by omega : 1 ≤ H) (by decide)), hd', ?_, ns⟩
    rw [Int.natCast_pow]
    apply le_trans _ (pow_le_pow_right₀ h1 (by decide : 4 ≤ 8))
    linarith only [(le_abs_self _).trans hd, one_le_pow₀ h1 (n := 3),
      mul_le_mul_of_nonneg_left h (show (0 : ℤ) ≤ (H : ℤ) ^ 3 by positivity)]
  obtain ⟨t, ht, htr⟩ : ∃ t : ℤ, (t = 1 ∨ t = -1) ∧ r = t * |r| := by
    rcases le_or_gt 0 r with h' | h'
    · exact ⟨1, Or.inl rfl, by rw [one_mul, abs_of_nonneg h']⟩
    · exact ⟨-1, Or.inr rfl, by rw [abs_of_neg h']; ring⟩
  let v : ℤ√p.D := ⟨u, |r|⟩
  have hv : v.norm = p.N := by
    change u * u - p.D * |r| * |r| = p.N
    rw [mul_assoc, ← sq |r|, sq_abs, ← sq, hn]
  have hvl : Large (H ^ 8) v := by
    refine ⟨mt (Zsqrtd.norm_eq_zero ns v).mp (fun e => (abs_pos.mpr hr).ne'
      (congrArg Zsqrtd.im e)), by rw [hv, Int.natCast_pow]; exact hN, ?_⟩
    have hu' : (H : ℤ) ^ (8 * 12) ≤ u :=
      (pow_le_pow_right₀ h1 (by decide : 8 * 12 ≤ 98)).trans hu.le
    apply le_trans _ (le_add_of_nonneg_right
      (show (0 : ℝ) ≤ (|r| : ℤ) * Real.sqrt p.D by positivity) :
      (u : ℝ) ≤ value v)
    rw [Nat.cast_pow, ← pow_mul]
    exact_mod_cast hu'
  have hy := high_y hp hd' (y := (y : ℤ)) ((pow_le_pow_right₀ h1 (by decide : 8 ≤ 98)).trans_lt hu)
  refine Or.inr ⟨hs, abs_pos.mpr (mul_ne_zero (mul_ne_zero (by decide) ha) hD), hM,
    t, v, hvl, hv, ha, hc, hd', ht, ⟨y, ?_⟩, ⟨x, ?_⟩, ?_⟩
  · exact add_sub_cancel_right _ _
  · change p.D * t * |r| - p.b * (u - p.E) - p.d * p.D = _
    rw [mul_assoc, ← htr]
    unfold u r
    ring
  · exact (ray hp ha hc hd' hy (abs_pos.mpr hr) ht he htr).mp (Nat.cast_nonneg _)

/-- For a form of height at most `H ≥ 100`, a nonnegative integral solution yields either
a solution with both coordinates at most `H^320` or the data of `Indefinite H` in one of the
two orders of the variables. -/
theorem classify (hp : p.Height H) {x y : ℕ} (he : p.apply x y = 0) :
    p.Direct H ∨ p.Indefinite H ∨ p.swap.Indefinite H := by
  have main {q : Form} (hq : q.Height H) (ha : q.a ≠ 0) {u v : ℕ} (e : q.apply u v = 0) :
      q.Direct H ∨ q.Indefinite H := by
    by_cases hD : q.D = 0
    · exact Or.inl (parabolic hq ha hD e)
    · exact regular hq ha hD e
  by_cases ha : p.a = 0
  · by_cases hc : p.c = 0
    · exact Or.inl (mixed hp ha hc he)
    have hs (u v : ℤ) : p.swap.apply v u = p.apply u v := by unfold apply swap; dsimp; ring
    have hswap : p.swap.Height H := by
      obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := hp
      exact ⟨h₁, h₄, h₃, h₂, h₆, h₅, h₇⟩
    rcases main hswap hc ((hs x y).trans he) with ⟨u,v,hu,hv,e⟩ | h
    · exact Or.inl ⟨v,u,hv,hu,(hs v u).symm.trans e⟩
    · exact Or.inr (Or.inr h)
  · exact (main hp ha he).imp_right Or.inl

/-- The divisibilities in the endpoint check depend only on residues modulo `M`. -/
theorem transfer {t : ℤ} {v w : ℤ√p.D} (he : p.End t v.re v.im) (hm : Matches p.M w v) :
    p.End t w.re w.im := by
  obtain ⟨ha, hc, hd, ht, hy, hx, hs⟩ := he
  obtain ⟨hu, hr⟩ := matches_iff.mp hm
  have h₁ := (Int.modEq_iff_dvd.mpr hu).sub_right p.E
  have h₂ := (((Int.modEq_iff_dvd.mpr hr).mul_left (p.D * t)).sub
    (h₁.mul_left p.b)).sub_right (p.d * p.D)
  exact ⟨ha, hc, hd, ht,
    (Int.ModEq.of_dvd (show p.D ∣ p.M by rw [M, dvd_abs]; exact dvd_mul_left _ _) h₁).dvd_iff.mp hy,
    (Int.ModEq.of_dvd (show 2 * p.a * p.D ∣ p.M by rw [M, dvd_abs]) h₂).dvd_iff.mp hx, hs⟩

/-- For a form of height at most `H ≥ 100`, a quadratic integer of norm `p.N` and value at
least `(H^8)^12` satisfying `p.End` with sign `t` gives a nonnegative integral solution. -/
theorem recover (hp : p.Height H) {t : ℤ} {v : ℤ√p.D} (hn : v.norm = p.N)
    (hv : ((H ^ 8 : ℕ) : ℝ) ^ 12 ≤ value v) (he : p.End t v.re v.im) :
    ∃ x y : ℕ, p.apply x y = 0 := by
  obtain ⟨ha, hc, hd, ht, ⟨y, ey⟩, ⟨x, ex⟩, hs⟩ := he
  have hr : 2 * p.a * x + p.b * y + p.d = t * v.im := by
    apply mul_left_cancel₀ hd.ne'
    linear_combination -ex - p.b * ey
  have he' : p.apply x y = 0 := by
    apply mul_left_cancel₀ (show -(4 * p.a * p.D) ≠ 0 from
      neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (by decide) ha) hd.ne'))
    rw [← norm_identity, hr, show p.D * y + p.E = v.re by linarith, mul_zero, ← hn,
      Zsqrtd.norm_def]
    rcases ht with rfl | rfl <;> ring
  have h : (100 : ℝ) ≤ H := by exact_mod_cast hp.1
  have h1 : (1 : ℝ) ≤ H := by linarith
  have hb : 4 * (H : ℝ) ^ 8 ≤ value v := by
    rw [Nat.cast_pow, ← pow_mul] at hv
    calc
      _ ≤ (H : ℝ) * (H : ℝ) ^ 8 := by gcongr; linarith
      _ ≤ (H : ℝ) ^ (8 * 12) := by rw [← pow_succ']; exact pow_le_pow_right₀ h1 (by decide)
      _ ≤ _ := hv
  have h₀ := one_le_pow₀ h1 (n := 8)
  have hv1 : 1 ≤ value v := by linarith
  have hconj : |value (star v)| ≤ (H : ℝ) ^ 8 := by
    have hN : |(v.norm : ℝ)| ≤ (H : ℝ) ^ 8 := by rw [hn]; exact_mod_cast (bounds hp).2.2.2.1
    rw [← value_prod hd.le, abs_mul, abs_of_pos (zero_lt_one.trans_le hv1)] at hN
    exact (le_mul_of_one_le_left (abs_nonneg _) hv1).trans hN
  have ⟨hlo, hhi⟩ := abs_le.mp hconj
  simp only [value, Zsqrtd.im_star, Zsqrtd.re_star, Int.cast_neg, neg_mul] at hb hlo hhi
  have hu : (H : ℤ) ^ 8 < v.re := by
    exact_mod_cast (show (H : ℝ) ^ 8 < v.re by linarith only [hb, hlo, h₀])
  have hi : 0 < v.im := by
    apply (Int.cast_pos (R := ℝ)).mp
    apply pos_of_mul_pos_left _ (Real.sqrt_nonneg (p.D : ℝ))
    linarith only [hb, hhi, h₀]
  have hy := high_y hp hd (y := y) (by rwa [show p.D * y + p.E = v.re by linarith])
  have hx := (ray hp ha hc hd hy hi ht he' hr).mpr hs
  exact ⟨x.toNat, y.toNat, by rwa [Int.toNat_of_nonneg hx, Int.toNat_of_nonneg (by omega : 0 ≤ y)]⟩

end Form

end MetaMathlibExt.Complexity.NPComplete.BinaryQuadraticDiophantine
