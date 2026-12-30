/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite differences of reciprocal products

A positive linear combination of products of shifted reciprocals has a useful
measure of size, the sum of its coefficients. Taking a difference of step `h`
increases the number of factors by one and multiplies this sum by `d * h`,
where `d` is the original number of factors. All identities are on the positive
half-line, so the values assigned at poles do not matter.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.SquarefreeBinomial

/-- On positive inputs, a sum of products of `d` factors `1 / (x + b)` with
`0 ≤ b ≤ D`, nonnegative coefficients and total coefficient `m`. -/
inductive ReciprocalForm (D : ℝ) : ℕ → ℝ → (ℝ → ℝ) → Prop
  | zero (d : ℕ) : ReciprocalForm D d 0 (fun _ => 0)
  | const {m} (hm : 0 ≤ m) : ReciprocalForm D 0 m (fun _ => m)
  | factor {d m f b} (p : ReciprocalForm D d m f) (hb : 0 ≤ b) (hb' : b ≤ D) :
      ReciprocalForm D (d + 1) m (fun x => f x / (x + b))
  | add {d m n f g} (p : ReciprocalForm D d m f) (q : ReciprocalForm D d n g) :
      ReciprocalForm D d (m + n) (fun x => f x + g x)
  | congr {d m f g} (p : ReciprocalForm D d m f) (he : ∀ x, 0 < x → f x = g x) :
      ReciprocalForm D d m g

namespace ReciprocalForm

variable {D E m h : ℝ} {d : ℕ} {f : ℝ → ℝ}

/-- For `0 ≤ D`, a single reciprocal power with nonnegative coefficient and shift zero. -/
theorem power (hD : 0 ≤ D) (hm : 0 ≤ m) (d : ℕ) :
    ReciprocalForm D d m (fun x => m / x ^ d) := by
  induction d with
  | zero => simpa using (const hm : ReciprocalForm D 0 m _)
  | succ d ih =>
    exact (ih.factor le_rfl hD).congr fun x _ => by simp [pow_succ, div_div]

private lemma translate (p : ReciprocalForm D d m f) (hh : 0 ≤ h)
    (he : D + h ≤ E) {a : ℝ} (ha : 0 ≤ a) :
    ReciprocalForm E d (a * m) (fun x => a * f (x + h)) := by
  induction p with
  | zero d => simpa using zero (D := E) d
  | const hm => exact const (mul_nonneg ha hm)
  | @factor d m f b p hb hb' ih =>
    exact (ih.factor (add_nonneg hh hb) (by linarith : h + b ≤ E)).congr
      fun x _ => by simp only [add_assoc, mul_div_assoc]
  | add p q ih jh =>
    rw [mul_add]
    exact (ih.add jh).congr fun _ _ => (mul_add _ _ _).symm
  | congr p eq ih => exact ih.congr fun x hx => by rw [eq (x + h) (by positivity)]

/-- For a degree-`d` form of mass `m` and shift bound `D`, and `h ≥ 0`,
the difference `f x - f (x+h)` has degree `d+1`, mass `d h m`, and can be
represented with any shift bound `E ≥ D+h`. -/
theorem difference (p : ReciprocalForm D d m f) (hh : 0 ≤ h) (he : D + h ≤ E) :
    ReciprocalForm E (d + 1) (d * h * m) (fun x => f x - f (x + h)) := by
  induction p with
  | zero d => simpa using zero (D := E) (d + 1)
  | const => simpa using zero (D := E) 1
  | @factor d m f b p hb hb' ih =>
    have hbE : b ≤ E := by linarith
    have q := ((p.translate hh he hh).factor hb hbE).factor
      (add_nonneg hh hb) (by linarith : h + b ≤ E)
    rw [Nat.cast_add, Nat.cast_one, show (d + 1 : ℝ) * h * m = d * h * m + h * m by ring]
    exact ((ih.factor hb hbE).add q).congr fun x hx => by
      simp only [add_assoc x h b]
      field_simp
      ring
  | add p q ih jh =>
    rw [mul_add]
    exact (ih.add jh).congr fun _ _ => by ring
  | congr p eq ih => exact ih.congr fun x hx => by rw [eq x hx, eq (x + h) (by positivity)]

/-- If `f` is a reciprocal form and `0 < x ≤ y`, then `0 ≤ f y ≤ f x`. -/
theorem decreasing (p : ReciprocalForm D d m f) {x y : ℝ} (hx : 0 < x) (hy : x ≤ y) :
    0 ≤ f y ∧ f y ≤ f x := by
  have hy' := hx.trans_le hy
  induction p with
  | zero => exact ⟨le_rfl, le_rfl⟩
  | const hm => exact ⟨hm, le_rfl⟩
  | factor _ hb _ ih =>
    exact ⟨div_nonneg ih.1 (by positivity),
      div_le_div₀ (ih.1.trans ih.2) ih.2 (by positivity) (add_le_add_left hy _)⟩
  | add _ _ ih jh => exact ⟨add_nonneg ih.1 jh.1, add_le_add ih.2 jh.2⟩
  | congr _ eq ih => rwa [← eq x hx, ← eq y hy']

/-- For a reciprocal form `f` of degree `d`, mass `m`, and shift bound `D`,
if `0 < Y ≤ x` and `x + D ≤ U`, then `m / U^d ≤ f x ≤ m / Y^d`. -/
theorem bounds (p : ReciprocalForm D d m f) {x Y U : ℝ} (hY : 0 < Y) (hx : Y ≤ x)
    (hU : x + D ≤ U) : m / U ^ d ≤ f x ∧ f x ≤ m / Y ^ d := by
  have hxp := hY.trans_le hx
  induction p with
  | zero => simp
  | const => simp
  | @factor d m f b p hb hb' ih =>
    have hf := (p.decreasing hxp le_rfl).1
    rw [pow_succ, pow_succ, ← div_div, ← div_div]
    exact ⟨div_le_div₀ hf ih.1 (by positivity) (by linarith),
      div_le_div₀ (hf.trans ih.2) ih.2 hY (by linarith)⟩
  | add _ _ ih jh =>
    rw [add_div, add_div]
    exact ⟨add_le_add ih.1 jh.1, add_le_add ih.2 jh.2⟩
  | congr _ eq ih => rwa [← eq x hxp]

end ReciprocalForm

end MathlibExt.NumberTheory.SquarefreeBinomial
