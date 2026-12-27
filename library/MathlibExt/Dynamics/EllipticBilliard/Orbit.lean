/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Dynamics.EllipticBilliard.Basic
import MathlibExt.Dynamics.EllipticBilliard.Slope
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Directed half-steps along a Poncelet orbit

The tangent equation gives the same weighted pairing at the two ends of a side.
On an arc of length at most π, expanding at its midpoint shows that a suitable lift
of the contact parameter lies strictly between the endpoint parameters.

An arc longer than π would give two forward half-steps along the complementary
arc in the opposite direction. The next side is short enough for the forward
construction. Uniqueness would make the two paths end at the same lifted vertex,
contradicting the strict ordering of three consecutive vertices in one turn.
-/

open Real
open MathlibExt.Dynamics.EllipticBilliardPonceletShared

namespace MathlibExt.Dynamics.EllipticBilliard

variable {a b lam A B p q s t u : ℝ} {N : ℕ}

private lemma centered_angle {x y : ℝ} (h : x ^ 2 + y ^ 2 = 1) (m : ℝ) :
    ∃ u : ℝ, |u - m| ≤ π ∧ cos u = x ∧ sin u = y := by
  let z : ℂ := ⟨x * cos m + y * sin m, y * cos m - x * sin m⟩
  have he : z.re * z.re + z.im * z.im = (x ^ 2 + y ^ 2) * (sin m ^ 2 + cos m ^ 2) := by
    dsimp only [z]
    ring
  have hz : ‖z‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_apply, he, h, sin_sq_add_cos_sq, one_mul, sqrt_one]
  have hn : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; exact one_ne_zero)
  refine ⟨m + z.arg, by rw [add_sub_cancel_left]; exact Complex.abs_arg_le_pi _, ?_, ?_⟩
  · rw [cos_add, Complex.cos_arg hn, Complex.sin_arg, hz, div_one, div_one]
    calc
      _ = x * (sin m ^ 2 + cos m ^ 2) := by dsimp only [z]; ring
      _ = x := by rw [sin_sq_add_cos_sq, mul_one]
  · rw [sin_add, Complex.cos_arg hn, Complex.sin_arg, hz, div_one, div_one]
    calc
      _ = y * (sin m ^ 2 + cos m ^ 2) := by dsimp only [z]; ring
      _ = y := by rw [sin_sq_add_cos_sq, mul_one]

private lemma tangent_values (O : PonceletOrbit a b lam N) (i : ℕ)
    (hA : 0 < A) (hB : 0 < B) (hA2 : A ^ 2 = a ^ 2 - lam) (hB2 : B ^ 2 = b ^ 2 - lam)
    (hu : O.contact i = ellipsePoint A B u) :
    pairing (a / A) (b / B) (O.anomaly i) u = 1 ∧
      pairing (a / A) (b / B) (O.anomaly (i + 1)) u = 1 := by
  let L (w : ℝ × ℝ) := (O.contact i).1 / (a ^ 2 - lam) * w.1 +
    (O.contact i).2 / (b ^ 2 - lam) * w.2
  have hself : L (O.contact i) = 1 := by
    dsimp only [L]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← sq, ← sq]
    exact O.contact_onCaustic i
  have he : L (O.vertex (i + 1)) = L (O.vertex i) := by
    have h := O.side_tangent i
    dsimp only [L, PonceletOrbit.vertex]
    linarith only [h]
  have hmem : O.contact i ∈ openSegment ℝ (O.vertex i) (O.vertex (i + 1)) :=
    O.contact_mem_side i
  obtain ⟨r, v, _, _, hsum, hmix⟩ := hmem
  have hv : L (O.vertex i) = 1 := by
    calc
      _ = r * L (O.vertex i) + v * L (O.vertex (i + 1)) := by
        rw [he, ← add_mul, hsum, one_mul]
      _ = L (r • O.vertex i + v • O.vertex (i + 1)) := by
        simp [L]
        ring
      _ = 1 := by rw [hmix, hself]
  have hp (j : ℕ) : L (O.vertex j) = pairing (a / A) (b / B) (O.anomaly j) u := by
    dsimp only [L, PonceletOrbit.vertex]
    rw [hu, ← hA2, ← hB2]
    dsimp only [ellipsePoint, pairing]
    field_simp
  rw [← hp, ← hp, he, hv]
  exact ⟨rfl, rfl⟩

private lemma contact_lift (O : PonceletOrbit a b lam N) (i : ℕ) (m : ℝ)
    (hA : 0 < A) (hB : 0 < B) (hA2 : A ^ 2 = a ^ 2 - lam) (hB2 : B ^ 2 = b ^ 2 - lam) :
    ∃ u, |u - m| ≤ π ∧ O.contact i = ellipsePoint A B u ∧
      pairing (a / A) (b / B) (O.anomaly i) u = 1 ∧
      pairing (a / A) (b / B) (O.anomaly (i + 1)) u = 1 := by
  have h : ((O.contact i).1 / A) ^ 2 + ((O.contact i).2 / B) ^ 2 = 1 := by
    rw [div_pow, div_pow, hA2, hB2]
    exact O.contact_onCaustic i
  obtain ⟨v, hv, hx, hy⟩ := centered_angle h m
  have he : O.contact i = ellipsePoint A B v := by
    apply Prod.ext
    · change _ = A * cos v
      rw [hx, mul_div_cancel₀ _ hA.ne']
    · change _ = B * sin v
      rw [hy, mul_div_cancel₀ _ hB.ne']
  exact ⟨v, hv, he, tangent_values O i hA hB hA2 hB2 he⟩

private lemma short_links (hp : 1 < p) (hq : 1 < q) (hst : s < t) (ht : t ≤ s + π)
    (hu : |u - (s + t) / 2| ≤ π) (hsu : pairing p q s u = 1) (htu : pairing p q t u = 1) :
    Link p q s u ∧ Link p q u t := by
  let m := (s + t) / 2
  let d := (t - s) / 2
  have hd : 0 < d := half_pos (sub_pos.mpr hst)
  have hd' : d ≤ π / 2 := by unfold d; linarith only [ht]
  have hsin : 0 < sin d := sin_pos_of_pos_of_lt_pi hd (by linarith only [hd', pi_pos])
  have h₁ := pairing_sub_left p q m u d
  rw [show m - d = s by unfold m d; ring, hsu] at h₁
  have h₂ := pairing_sub_left p q m u (-d)
  rw [show m - -d = t by unfold m d; ring, htu, cos_neg, sin_neg, mul_neg, sub_neg_eq_add] at h₂
  have hc : pairing p q m u * cos d = 1 := by linarith only [h₁, h₂]
  have hz : slope p q m u = 0 :=
    (mul_eq_zero.mp (show slope p q m u * sin d = 0 by linarith only [h₁, h₂])).resolve_right
      hsin.ne'
  have hcos : 0 < cos d := by
    have h := cos_nonneg_of_mem_Icc (x := d) ⟨by linarith only [hd, pi_pos], hd'⟩
    exact lt_of_le_of_ne h fun he => by rw [← he, mul_zero] at hc; exact zero_ne_one hc
  have hrel : cos (m - u) = pairing p q u u * cos d := by
    have h := pairing_sub_left p q m u (m - u)
    rw [sub_sub_cancel, hz, zero_mul, sub_zero] at h
    rw [h, mul_right_comm, hc, one_mul]
  have hstrict : cos d < cos (m - u) := by
    rw [hrel]
    exact lt_mul_of_one_lt_left hcos (pairing_self_gt_one hp hq u)
  have hclose : |u - m| < d := by
    by_contra! h
    have hle := cos_le_cos_of_nonneg_of_le_pi hd.le hu h
    have ha : cos |u - m| = cos (m - u) := by
      rw [abs_sub_comm]
      rcases le_total 0 (m - u) with h' | h'
      · rw [abs_of_nonneg h']
      · rw [abs_of_nonpos h', cos_neg]
    exact hstrict.not_ge (ha.symm.le.trans hle)
  obtain ⟨hl, hr⟩ := abs_lt.mp hclose
  unfold m d at hl hr
  have hus : s < u := by linarith only [hl]
  have hut : u < t := by linarith only [hr]
  have husym : pairing p q u t = 1 := by
    unfold pairing at htu ⊢
    linarith only [htu]
  exact ⟨⟨hus, hut.trans_le ht, hsu⟩, hut, by linarith only [ht, hus], husym⟩

private lemma side_links (O : PonceletOrbit a b lam N) (i : ℕ)
    (hA : 0 < A) (hB : 0 < B) (hA2 : A ^ 2 = a ^ 2 - lam) (hB2 : B ^ 2 = b ^ 2 - lam)
    (hp : 1 < a / A) (hq : 1 < b / B)
    (hshort : O.anomaly (i + 1) ≤ O.anomaly i + π) :
    ∃ u, Link (a / A) (b / B) (O.anomaly i) u ∧
      Link (a / A) (b / B) u (O.anomaly (i + 1)) ∧ O.contact i = ellipsePoint A B u := by
  obtain ⟨v, hv, he, hs, ht⟩ :=
    contact_lift O i ((O.anomaly i + O.anomaly (i + 1)) / 2) hA hB hA2 hB2
  have h := short_links hp hq (O.anomaly_strictMono (Nat.lt_succ_self i)) hshort hv hs ht
  exact ⟨v, h.1, h.2, he⟩

/-- In a turning-number-one Poncelet orbit of period at least three, every side
factors into two forward links through its actual contact point. The table has
positive semiaxes `b < a`, the inner semiaxes `A, B` are positive and the squared
axes decrease by the same positive parameter. The directed link must be the graph
of a function. Derived here by the tangent equation and the order of the anomalies. -/
public theorem orbit_links (O : PonceletOrbit a b lam N) (hN : 3 ≤ N) (hb : 0 < b)
    (hab : b < a) (hl : 0 < lam) (hA : 0 < A) (hB : 0 < B)
    (hA2 : A ^ 2 = a ^ 2 - lam) (hB2 : B ^ 2 = b ^ 2 - lam)
    {F : ℝ → ℝ} (hF : ∀ t u, Link (a / A) (b / B) t u ↔ u = F t) :
    ∀ i, ∃ u, Link (a / A) (b / B) (O.anomaly i) u ∧
      Link (a / A) (b / B) u (O.anomaly (i + 1)) ∧ O.contact i = ellipsePoint A B u := by
  have hp : 1 < a / A := (one_lt_div hA).mpr
    ((sq_lt_sq₀ hA.le (hb.trans hab).le).mp (by linarith only [hA2, hl]))
  have hq : 1 < b / B := (one_lt_div hB).mpr
    ((sq_lt_sq₀ hB.le hb.le).mp (by linarith only [hB2, hl]))
  intro i
  apply side_links O i hA hB hA2 hB2 hp hq
  by_contra! hlong
  have hnext := O.anomaly_strictMono (Nat.lt_succ_self (i + 1))
  have hturn : O.anomaly (i + 1 + 1) < O.anomaly i + 2 * π := by
    rw [← O.anomaly_add_period]
    exact O.anomaly_strictMono (by omega)
  obtain ⟨v, hv, _, hs, ht⟩ :=
    contact_lift O i ((O.anomaly (i + 1) + (O.anomaly i + 2 * π)) / 2) hA hB hA2 hB2
  have hs' : pairing (a / A) (b / B) (O.anomaly i + 2 * π) v = 1 := by
    simpa only [pairing, cos_add_two_pi, sin_add_two_pi] using hs
  obtain ⟨h₁, h₂⟩ := short_links hp hq (hnext.trans hturn)
    (by linarith only [hlong]) hv ht hs'
  obtain ⟨w, h₃, h₄, _⟩ := side_links O (i + 1) hA hB hA2 hB2 hp hq
    (by linarith only [hlong, hturn])
  have he : v = w := ((hF _ _).mp h₁).trans ((hF _ _).mp h₃).symm
  rw [he] at h₂
  exact hturn.ne (((hF _ _).mp h₄).trans ((hF _ _).mp h₂).symm)

end MathlibExt.Dynamics.EllipticBilliard
