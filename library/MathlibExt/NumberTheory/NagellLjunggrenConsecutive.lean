/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Residues of solutions to the consecutive-coefficient cubic equation

For `a = b + 1` and `b ≥ 7`, every integer solution to `a * u ^ 3 - b * v ^ 3 = 1`
has `u ≡ v` modulo three.
-/

namespace MetaMathlibExt.NagellLjunggren

private structure Radicals (a b : ℤ) (P Q : ℝ) : Prop where
  succ : a = b + 1
  large : 7 ≤ b
  pp : P ^ 2 = a * Q
  qq : Q ^ 2 = b * P
  pq : P * Q = (a : ℝ) * b
  plo : (b : ℝ) + 13 / 20 < P
  phi : P < a
  qlo : (b : ℝ) < Q
  qhi : Q < (b : ℝ) + 1 / 3

private def exceptional (a b : ℤ) (P Q t : ℝ) : Prop :=
  ∃ c p q : ℤ, t = c + p * P + q * Q ∧
    c ^ 3 + a ^ 2 * b * p ^ 3 + a * b ^ 2 * q ^ 3 - 3 * a * b * c * p * q = 1 ∧
    ¬ (3 ∣ p ∧ 3 ∣ q)

variable {a b : ℤ} {P Q t : ℝ}

private theorem radicals_exist (hab : a = b + 1) (hb : 7 ≤ b) :
    ∃ P Q, Radicals a b P Q := by
  have hbr : (7 : ℝ) ≤ b := by exact_mod_cast hb
  have har : (a : ℝ) = b + 1 := by exact_mod_cast hab
  let A := (a : ℝ) ^ (1 / 3 : ℝ)
  let B := (b : ℝ) ^ (1 / 3 : ℝ)
  have root (z : ℝ) (hz : 0 ≤ z) : (z ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = z := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hz]; norm_num
  have hA : A ^ 3 = a := root a (by linarith)
  have hB : B ^ 3 = b := root b (by linarith)
  have hP : (A ^ 2 * B) ^ 3 = (a : ℝ) ^ 2 * b := by rw [← hA, ← hB]; ring
  have hQ : (A * B ^ 2) ^ 3 = (a : ℝ) * b ^ 2 := by rw [← hA, ← hB]; ring
  refine ⟨A ^ 2 * B, A * B ^ 2, hab, hb, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hA]; ring
  · rw [← hB]; ring
  · rw [← hA, ← hB]; ring
  all_goals
    apply (by decide : Odd 3).pow_lt_pow.mp
    first | rw [hP] | rw [hQ]
    rw [har]
    nlinarith [sq_nonneg ((b : ℝ) - 7)]

private theorem norm_bound (r : Radicals a b P Q) {c p q : ℤ}
    (he : t = c + p * P + q * Q)
    (h : c ^ 3 + a ^ 2 * b * p ^ 3 + a * b ^ 2 * q ^ 3 - 3 * a * b * c * p * q = 1) :
    t * (((c : ℝ) - p * P) ^ 2 + (p * P - q * Q) ^ 2 + (q * Q - c) ^ 2) = 2 := by
  have hn := congrArg (fun z : ℤ => (z : ℝ)) h
  push_cast at hn
  have hp : P ^ 3 = (a : ℝ) ^ 2 * b := by rw [pow_succ, r.pp]; linear_combination (a : ℝ) * r.pq
  have hq : Q ^ 3 = (a : ℝ) * b ^ 2 := by rw [pow_succ, r.qq]; linear_combination (b : ℝ) * r.pq
  rw [he]
  linear_combination 2 * hn + 2 * (p : ℝ) ^ 3 * hp + 2 * (q : ℝ) ^ 3 * hq -
    6 * (c : ℝ) * p * q * r.pq

private theorem exceptional_pos (r : Radicals a b P Q) (h : exceptional a b P Q t) : 0 < t := by
  obtain ⟨c, p, q, he, hn, _⟩ := h
  have hi := norm_bound r he hn
  exact pos_of_mul_pos_left (by rw [hi]; norm_num) (by positivity)

private theorem exceptional_inv (r : Radicals a b P Q) (h : exceptional a b P Q t) :
    exceptional a b P Q t⁻¹ := by
  have ht := exceptional_pos r h
  obtain ⟨c, p, q, he, hn, hbad⟩ := h
  let C := c ^ 2 - a * b * p * q
  let U := b * q ^ 2 - c * p
  let V := a * p ^ 2 - c * q
  refine ⟨C, U, V, ?_, ?_, ?_⟩
  · apply inv_eq_of_mul_eq_one_right
    have hi := norm_bound r he hn
    have hD : (C : ℝ) + U * P + V * Q =
        (((c : ℝ) - p * P) ^ 2 + (p * P - q * Q) ^ 2 + (q * Q - c) ^ 2) / 2 := by
      unfold C U V
      push_cast
      linear_combination -(p : ℝ) ^ 2 * r.pp - (q : ℝ) ^ 2 * r.qq + (p : ℝ) * q * r.pq
    rw [hD]; linarith
  · unfold C U V
    rw [← one_pow 2, ← hn]; ring
  · rintro ⟨hu, hv⟩
    have hp : p = b * V ^ 2 - C * U := by unfold C U V; linear_combination -p * hn
    have hq : q = a * U ^ 2 - C * V := by unfold C U V; linear_combination -q * hn
    apply hbad
    constructor
    · rw [hp]
      exact dvd_sub (dvd_mul_of_dvd_right (dvd_pow hv (by decide : 2 ≠ 0)) _)
        (dvd_mul_of_dvd_right hu _)
    · rw [hq]
      exact dvd_sub (dvd_mul_of_dvd_right (dvd_pow hu (by decide : 2 ≠ 0)) _)
        (dvd_mul_of_dvd_right hv _)

private theorem exceptional_step (r : Radicals a b P Q) (h : exceptional a b P Q t) :
    exceptional a b P Q (t * (1 - 3 * P + 3 * Q)) := by
  obtain ⟨c, p, q, he, hn, hbad⟩ := h
  refine ⟨c + 3 * a * b * (p - q), p + 3 * (b * q - c), q + 3 * (c - a * p), ?_, ?_, ?_⟩
  · rw [he]; push_cast
    linear_combination -3 * (p : ℝ) * r.pp + 3 * (q : ℝ) * r.qq + 3 * ((p : ℝ) - q) * r.pq
  · have hab := r.succ
    rw [hab] at hn ⊢
    linear_combination hn
  · rintro ⟨hu, hv⟩
    exact hbad ⟨(dvd_add_left (dvd_mul_right _ _)).mp hu, (dvd_add_left (dvd_mul_right _ _)).mp hv⟩

private theorem exceptional_small (r : Radicals a b P Q) (h : exceptional a b P Q t)
    (ht : 1 ≤ t) (ht' : t ^ 2 ≤ 32 * (a : ℝ) ^ 2) : False := by
  obtain ⟨c, p, q, he, hn, hbad⟩ := h
  have hi := norm_bound r he hn
  have hb : (7 : ℝ) ≤ b := by exact_mod_cast r.large
  have ha : (a : ℝ) = b + 1 := by exact_mod_cast r.succ
  have hP : (b : ℝ) + 13 / 20 < P := r.plo
  have hQ : (b : ℝ) < Q := r.qlo
  let X := (p : ℝ) * P
  let Y := (q : ℝ) * Q
  let Z := (c : ℝ)
  change t = Z + X + Y at he
  change t * ((Z - X) ^ 2 + (X - Y) ^ 2 + (Y - Z) ^ 2) = 2 at hi
  have small : (Z - X) ^ 2 + (X - Y) ^ 2 + (Y - Z) ^ 2 ≤ 2 := by
    exact (le_mul_of_one_le_left (by positivity) ht).trans hi.le
  have hzx : -3 / 2 < Z - X ∧ Z - X < 3 / 2 := by
    constructor <;> nlinarith [sq_nonneg (X - Y), sq_nonneg (Y - Z)]
  have hxy : -3 / 2 < X - Y ∧ X - Y < 3 / 2 := by
    constructor <;> nlinarith [sq_nonneg (Z - X), sq_nonneg (Y - Z)]
  have hp : 1 ≤ p := by
    by_contra! hnp
    have hpx : X ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast (by omega : p ≤ 0))
      (by linarith)
    have hp0 : p = 0 := by
      by_contra hne
      have h1 : (p : ℝ) ≤ -1 := by exact_mod_cast (by omega : p ≤ -1)
      have : X ≤ -P := by unfold X; nlinarith
      linarith
    have hx0 : X = 0 := by simp [X, hp0]
    have hq0 : q = 0 := by
      rcases lt_trichotomy q 0 with hq | hq | hq
      · have h1 : (q : ℝ) ≤ -1 := by exact_mod_cast (by omega : q ≤ -1)
        unfold Y at hxy; nlinarith
      · exact hq
      · have h1 : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
        unfold Y at hxy; nlinarith
    exact hbad (by simp [hp0, hq0])
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hX : P ≤ X := le_mul_of_one_le_left (by linarith) hp'
  have hq : 1 ≤ q := by
    by_contra! hne
    have : Y ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast (by omega : q ≤ 0))
      (by linarith)
    linarith
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hY : Q ≤ Y := le_mul_of_one_le_left (by linarith) hq'
  have hc : (b : ℝ) ≤ Z := by
    have h1 : (b : ℝ) - 1 < c := by change _ < Z; linarith
    have : b - 1 < c := by exact_mod_cast h1
    unfold Z
    exact_mod_cast (by omega : b ≤ c)
  have ht21 : 21 ≤ t := by linarith
  have ht7 : t < 7 * (b : ℝ) := by
    rw [ha] at ht'
    nlinarith only [ht', ht, hb, sq_nonneg ((b : ℝ) - 7)]
  have hp5 : (p : ℝ) ≤ 5 := by
    apply le_of_mul_le_mul_right _ (show (0 : ℝ) < b by linarith)
    unfold X at he
    linarith only [hY, hQ, hc, ht7, he, mul_le_mul_of_nonneg_left
      (show (b : ℝ) ≤ P by linarith) (show (0 : ℝ) ≤ p by linarith)]
  have gap : 19 / 60 ≤ X - Y ∨ 19 / 60 ≤ Y - X := by
    rcases le_or_gt q p with hqp | hqp
    · left
      have hqp' : (q : ℝ) ≤ p := by exact_mod_cast hqp
      unfold X Y
      linarith only [hq', mul_le_mul_of_nonneg_right hqp' (by linarith : 0 ≤ P),
        mul_le_mul_of_nonneg_left (show 19 / 60 ≤ P - Q by linarith [r.qhi])
          (show (0 : ℝ) ≤ q by linarith)]
    · right
      have hpq : (p : ℝ) + 1 ≤ q := by exact_mod_cast (by omega : p + 1 ≤ q)
      unfold X Y
      linarith only [hp5, hQ, hb, mul_le_mul_of_nonneg_right hpq (by linarith : 0 ≤ Q),
        mul_le_mul_of_nonneg_left (show P - Q ≤ 1 by linarith [r.phi])
          (show (0 : ℝ) ≤ p by linarith)]
  have hl : (19 / 60 : ℝ) ^ 2 ≤ (X - Y) ^ 2 := by
    rcases gap with hg | hg <;> nlinarith only [hg]
  have hu := mul_le_mul_of_nonneg_left
    (show (19 / 60 : ℝ) ^ 2 ≤ (Z - X) ^ 2 + (X - Y) ^ 2 + (Y - Z) ^ 2 by
      linarith [sq_nonneg (Z - X), sq_nonneg (Y - Z)]) (show 0 ≤ t by linarith)
  linarith

private theorem no_exceptional (r : Radicals a b P Q) (h : exceptional a b P Q t) : False := by
  let s := 1 - 3 * P + 3 * Q
  have hb : (7 : ℝ) ≤ b := by exact_mod_cast r.large
  have ha : (a : ℝ) = b + 1 := by exact_mod_cast r.succ
  have hS := norm_bound (t := s) (c := 1) (p := -3) (q := 3) r
    (by unfold s; norm_num; ring) (by rw [r.succ]; ring)
  norm_num at hS
  have hs : 0 < s := pos_of_mul_pos_left (by rw [hS]; norm_num) (by positivity)
  have hs1 : s < 1 := by unfold s; linarith [r.plo, r.qhi]
  have hcap : 1 ≤ 32 * (a : ℝ) ^ 2 * s := by
    have hsq (z w : ℝ) (h1 : -w ≤ z) (h2 : z ≤ w) : z ^ 2 ≤ w ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr h2) (show 0 ≤ w + z by linarith)]
    have h1 := hsq (1 - -3 * P) (4 * a) (by linarith [r.plo]) (by linarith [r.phi])
    have h2 := hsq (-3 * P - 3 * Q) (6 * a) (by linarith [r.phi, r.qhi])
      (by linarith [r.plo, r.qlo])
    have h3 := hsq (3 * Q - 1) (3 * a) (by linarith [r.qlo]) (by linarith [r.qhi])
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add (add_le_add h1 h2) h3) hs.le,
      mul_nonneg (sq_nonneg (a : ℝ)) hs.le]
  have aux {w : ℝ} (hw : exceptional a b P Q w) (hw1 : 1 ≤ w) : False := by
    have hw0 : 0 < w := by linarith
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (inv_pos.mpr hw0) hs1
    have him : w * s ^ m < 1 := by
      simpa only [mul_inv_cancel₀ hw0.ne'] using mul_lt_mul_of_pos_left hm hw0
    clear hm
    induction m generalizing w with
    | zero => simp [not_lt.mpr hw1] at him
    | succ m ih =>
      have hx : exceptional a b P Q (w * s) := exceptional_step r hw
      have hws : 0 < w * s := by positivity
      rcases le_or_gt 1 (w * s) with hge | hlt
      · rw [pow_succ', ← mul_assoc] at him
        exact ih hx hge hws him
      have hy := exceptional_inv r hx
      have hy1 : 1 ≤ (w * s)⁻¹ := (one_le_inv₀ hws).2 hlt.le
      have hp : w * (w * s)⁻¹ ≤ 32 * (a : ℝ) ^ 2 := by
        rw [← div_eq_mul_inv, div_le_iff₀ hws]
        nlinarith [mul_le_mul_of_nonneg_left hcap hw0.le]
      rcases le_total w (w * s)⁻¹ with hle | hle
      · exact exceptional_small r hw hw1 (by nlinarith [mul_le_mul_of_nonneg_left hle hw0.le])
      · exact exceptional_small r hy hy1
          (by nlinarith [mul_le_mul_of_nonneg_right hle (inv_pos.mpr hws).le])
  rcases le_or_gt 1 t with ht | ht
  · exact aux h ht
  · exact aux (exceptional_inv r h) ((one_le_inv₀ (exceptional_pos r h)).2 ht.le)

public theorem consecutive_cubic_mod_three {u v : ℤ} (hab : a = b + 1) (hb : 7 ≤ b)
    (h : a * u ^ 3 - b * v ^ 3 = 1) : 3 ∣ u - v := by
  obtain ⟨P, Q, hr⟩ := radicals_exist hab hb
  by_contra hd
  apply no_exceptional hr (t := ((a * u - b * v : ℤ) : ℝ) + (↑(u - v) : ℝ) * P + (↑(u - v) : ℝ) * Q)
  refine ⟨a * u - b * v, u - v, u - v, rfl, ?_, fun e => hd e.1⟩
  rw [hab] at h ⊢
  linear_combination h

end MetaMathlibExt.NagellLjunggren
