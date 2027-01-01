/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Combinatorics.RandomThreeSat.Internal.Boundary
public import CSLibExt.Combinatorics.RandomThreeSat.Internal.Witness
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# From the projective variable of the certificate to a unit interval
-/

@[expose] public section

namespace MathlibExt.Combinatorics.RandomThreeSatWanted.Internal.Rates

noncomputable section

private def Moments.dilate (v : Moments ℝ) (c : ℝ) (n : ℕ) : Moments ℝ :=
  ⟨c ^ n * v.size, c ^ n * v.same, c ^ n * v.mixed, c ^ (n + 1) * v.pos,
    c ^ (n + 1) * v.neg⟩

private theorem curve_hom (u : Curve) (c x z : ℝ) :
    u.eval (c * x) (c * z) = c ^ 4 * u.eval x z := by
  unfold Curve.eval
  ring

private theorem rate_hom (s : Slab) (i j : ℕ) (c x z : ℝ) :
    s.rate i j (c * x) (c * z) = c ^ 5 * s.rate i j x z := by
  unfold Slab.rate
  ring

private theorem diagonal_hom (s : Slab) (x z c : ℝ) (d l : ℕ) :
    diagonal s (c*x) (c*z) d l = (diagonal s x z d l).dilate c 4 := by
  induction l with
  | zero => simp [diagonal, Moments.dilate]
  | succ l ih =>
    simp only [diagonal, ih, curve_hom, rate_hom]
    split
    · rfl
    · simp only [addCell, Moments.dilate]
      congr 1 <;> ring

private theorem total_hom (s : Slab) (x z p r c : ℝ) (k : ℕ) :
    total s (c*x) (c*z) (c^2*p) (c^2*r) k = (total s x z p r k).dilate c (4+2*k) := by
  induction k with
  | zero => simp only [total, diagonal_hom, mul_zero, add_zero]
  | succ k ih =>
    simp only [total, ih, diagonal_hom, combine, Moments.dilate]
    congr 1 <;> ring

private def Test.dilate (v : Test ℝ) (c : ℝ) (n : ℕ) : Test ℝ :=
  ⟨c^n * v.lhs, c^n * v.rhs⟩

private def Conditions.dilate (v : Conditions ℝ) (c : ℝ) : Conditions ℝ :=
  ⟨v.reserve.dilate c 66, v.positive.dilate c 67, v.negative.dilate c 67,
    v.terminal.dilate c 65⟩

private theorem conditions_hom (s : Slab) (x z c : ℝ) :
    conditions s (c*x) (c*z) = (conditions s x z).dilate c := by
  let A := (s.a : ℝ)*x+(s.b : ℝ)*z
  let Y := (s.y : ℝ)*x+(s.w : ℝ)*z
  let X := ((s.a-s.y : ℕ) : ℝ)*x+((s.b-s.w : ℕ) : ℝ)*z
  let f := x+z
  have h₀ : c*x+c*z = c*f := by unfold f; ring
  have h₁ : (s.a : ℝ)*(c*x)+(s.b : ℝ)*(c*z) = c*A := by unfold A; ring
  have h₂ : (s.y : ℝ)*(c*x)+(s.w : ℝ)*(c*z) = c*Y := by unfold Y; ring
  have h₃ : ((s.a-s.y : ℕ) : ℝ)*(c*x)+((s.b-s.w : ℕ) : ℝ)*(c*z) = c*X := by unfold X; ring
  have h₄ : c*X*(c*A+c*Y) = c^2*(X*(A+Y)) := by ring
  have h₅ : ((clock : ℝ)*(c*f))^2 = c^2*((clock : ℝ)*f)^2 := by ring
  simp only [conditions, h₀, h₁, h₂, h₃, h₄, h₅, total_hom, Conditions.dilate, Test.dilate,
    Moments.dilate]
  ext <;> ring

-- A good slab satisfies all three interval inequalities whenever `x > 0` and `z ≥ 0`.
theorem Good.at_point {s : Slab} (h : Good s) {x z : ℝ} (hx : 0 < x) (hz : 0 ≤ z) :
    let c := conditions s x z
    c.reserve.lhs ≤ c.reserve.rhs ∧ c.positive.lhs ≤ c.positive.rhs ∧
      c.negative.lhs ≤ c.negative.rhs := by
  obtain ⟨hr, hp, hn⟩ := h.2.2.2.2.2 (z / x) (div_nonneg hz hx.le)
  have he := conditions_hom s 1 (z/x) x
  rw [mul_one, mul_div_cancel₀ _ hx.ne'] at he
  rw [he]
  exact ⟨mul_le_mul_of_nonneg_left hr (pow_nonneg hx.le _),
    mul_le_mul_of_nonneg_left hp (pow_nonneg hx.le _),
    mul_le_mul_of_nonneg_left hn (pow_nonneg hx.le _)⟩

-- On a good slab, the scaled polynomial bounds the profile on `[0,1]` for `max i j > 16`.
theorem Good.boundary {s : Slab} (h : Good s) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1)
    {i j : ℕ} (hij : 16 < max i j) :
    uncut ((1-u)*time s.a + u*time s.b) i j ≤
      (s.entry i j).eval (1-u) u / scale := by
  have hc := clock_pos
  have hb : 1 / 4 ≤ time s.b := by
    rw [time, le_div_iff₀ hc]
    have hb' : (clock : ℝ) ≤ 4 * (s.b : ℝ) := by exact_mod_cast h.2.2.2.2.1
    linarith
  have hba : time s.b ≤ time s.a := by
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr h.1.le) hc.le
  exact uncut_le_entry (hb.trans hba) hb (sub_nonneg.mpr hu.2) hu.1 (sub_add_cancel _ _) hij

end

end MathlibExt.Combinatorics.RandomThreeSatWanted.Internal.Rates
