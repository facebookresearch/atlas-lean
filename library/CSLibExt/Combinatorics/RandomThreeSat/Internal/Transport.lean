/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Combinatorics.RandomThreeSat.Internal.Homogeneous
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A differential inequality for the unscaled mixed-degree envelope

Each rate is measured per unit of local interval time. Taking the positive part of each
coefficient bounds the positive part of the polynomial on nonnegative arguments.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.RandomThreeSatWanted.Internal.Rates

noncomputable section

private def Curve.slope (p : Curve) (x z : ℝ) : ℝ :=
  ((p.u₁ : ℝ) - 4 * p.u₀) * x ^ 3 + (2 * (p.u₂ : ℝ) - 3 * p.u₁) * x ^ 2 * z +
  (3 * (p.u₃ : ℝ) - 2 * p.u₂) * x * z ^ 2 + (4 * (p.u₄ : ℝ) - p.u₃) * z ^ 3

private theorem Curve.hasDerivAt_eval (p : Curve) (u : ℝ) :
    HasDerivAt (fun v : ℝ => p.eval (1 - v) v) (p.slope (1 - u) u) u := by
  have hz := hasDerivAt_id' u
  have hx := hz.const_sub 1
  have h₁ := (hz.const_mul (p.u₄ : ℝ)).add (hx.const_mul (p.u₃ : ℝ))
  have h₂ := (h₁.mul hz).add ((hx.pow 2).const_mul (p.u₂ : ℝ))
  have h₃ := (h₂.mul hz).add ((hx.pow 3).const_mul (p.u₁ : ℝ))
  have h₄ := (h₃.mul hz).add ((hx.pow 4).const_mul (p.u₀ : ℝ))
  convert h₄ using 1
  · rfl
  · simp only [Curve.slope, Pi.pow_apply, Pi.add_apply, Pi.mul_apply]
    ring

private theorem clipped (a b : ℕ) : (a : ℝ) - b ≤ ((a - b : ℕ) : ℝ) := by
  rw [sub_le_iff_le_add]
  exact_mod_cast (show a ≤ (a - b) + b by omega)

private def poly5 (a b c d e f x z : ℝ) : ℝ :=
  ((((f * z + e * x) * z + d * x ^ 2) * z + c * x ^ 3) * z + b * x ^ 4) * z + a * x ^ 5

private theorem clip5 (a b c d e f g h i j k l : ℕ) {x z : ℝ} (hx : 0 ≤ x) (hz : 0 ≤ z) :
    poly5 ((a : ℝ) - b) ((c : ℝ) - d) ((e : ℝ) - f) ((g : ℝ) - h)
      ((i : ℝ) - j) ((k : ℝ) - l) x z ≤
    poly5 (a-b : ℕ) (c-d : ℕ) (e-f : ℕ) (g-h : ℕ) (i-j : ℕ) (k-l : ℕ) x z := by
  unfold poly5
  gcongr <;> apply clipped

private theorem raw_transport (s : Slab) (i j : ℕ) {x z : ℝ} (hx : 0 ≤ x) (hz : 0 ≤ z)
    (hxz : x + z = 1) :
    2 * ((s.a - s.b : ℕ) : ℝ) * (s.a * x + s.b * z) *
      (((i+1 : ℕ) : ℝ) * (s.entry (i+1) j).eval x z +
        ((j+1 : ℕ) : ℝ) * (s.entry i (j+1)).eval x z) ≤
      (clock : ℝ) ^ 2 * (s.entry i j).slope x z + s.rate i j x z := by
  rw [← sub_le_iff_le_add']
  unfold Slab.rate
  refine le_trans ?_ (clip5 _ _ _ _ _ _ _ _ _ _ _ _ hx hz)
  apply le_of_eq
  conv_lhs =>
    rhs
    rw [← mul_one (_ * _), ← one_pow 2, ← hxz]
  unfold poly5 Curve.slope Curve.eval
  push_cast
  ring

/-- Decrement of the first clock, truncated at zero and divided by `clock`. -/
def Slab.dt (s : Slab) : ℝ := time (s.a - s.b)

/-- Increment of the second clock, truncated at zero and divided by `clock`. -/
def Slab.dy (s : Slab) : ℝ := time (s.w - s.y)

/-- Interpolated value of the first clock at local time `u`. -/
def Slab.A (s : Slab) (u : ℝ) : ℝ := (1 - u) * time s.a + u * time s.b

/-- Value of the second clock at local time `u`. -/
def Slab.Y (s : Slab) (u : ℝ) : ℝ := (1 - u) * time s.y + u * time s.w

/-- Common density rescaling factor for one occurrence. -/
def Slab.B (s : Slab) (u : ℝ) : ℝ := (s.A u - s.Y u) * (s.A u + s.Y u)

/-- Unscaled degree envelope combining the finite table and its tail. -/
def Slab.U (s : Slab) (u : ℝ) (i j : ℕ) : ℝ :=
  if 16 < max i j then uncut (s.A u) i j else (s.entry i j).eval (1-u) u / scale

/-- Unscaled free action rate, zero outside the stored square. -/
def Slab.R (s : Slab) (u : ℝ) (i j : ℕ) : ℝ :=
  if 16 < max i j then 0 else s.rate i j (1-u) u / (scale * (clock : ℝ) ^ 2)

-- On a good slab the first clock has positive decrement.
theorem Good.dt_pos {s : Slab} (hs : Good s) : 0 < s.dt :=
  div_pos (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hs.1)) clock_pos

-- On a good slab the second clock has positive increment.
theorem Good.dy_pos {s : Slab} (hs : Good s) : 0 < s.dy :=
  div_pos (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hs.2.2.1)) clock_pos

-- On a good slab the first clock has derivative `-s.dt`.
theorem Good.hasDerivAt_A {s : Slab} (hs : Good s) (u : ℝ) : HasDerivAt s.A (-s.dt) u := by
  have hz := hasDerivAt_id' u
  convert ((hz.const_sub 1).mul_const (time s.a)).add (hz.mul_const (time s.b)) using 1
  · rfl
  · unfold Slab.dt time
    rw [Nat.cast_sub hs.1.le]
    ring

-- On a good slab the second clock has derivative `s.dy`.
theorem Good.hasDerivAt_Y {s : Slab} (hs : Good s) (u : ℝ) : HasDerivAt s.Y s.dy u := by
  have hz := hasDerivAt_id' u
  convert ((hz.const_sub 1).mul_const (time s.y)).add (hz.mul_const (time s.w)) using 1
  · rfl
  · unfold Slab.dy time
    rw [Nat.cast_sub hs.2.2.1.le]
    ring

-- The second clock is nonnegative for `u ∈ [0,1]` on any slab.
theorem Slab.Y_nonneg (s : Slab) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ s.Y u := by
  have h₁ := sub_nonneg.mpr hu.2
  have h₀ := hu.1
  unfold Slab.Y time
  positivity

-- On a good slab the second clock stays below the first for `u ∈ [0,1]`.
theorem Good.Y_lt_A {s : Slab} (hs : Good s) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    s.Y u < s.A u := by
  have hb : time s.w < time s.b :=
    div_lt_div_of_pos_right (Nat.cast_lt.mpr hs.2.2.2.1) clock_pos
  have hay : time s.y < time s.a := div_lt_div_of_pos_right
    (Nat.cast_lt.mpr (hs.2.2.1.trans (hs.2.2.2.1.trans hs.1))) clock_pos
  unfold Slab.A Slab.Y
  rcases hu.1.eq_or_lt with he | h
  · simpa [← he] using hay
  · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hay.le (sub_nonneg.mpr hu.2))
      (mul_lt_mul_of_pos_left hb h)

-- On a good slab the first clock is positive for `u ∈ [0,1]`.
theorem Good.A_pos {s : Slab} (hs : Good s) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    0 < s.A u := (s.Y_nonneg hu).trans_lt (hs.Y_lt_A hu)

-- On a good slab the density rescaling is positive for `u ∈ [0,1]`.
theorem Good.B_pos {s : Slab} (hs : Good s) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    0 < s.B u := mul_pos (sub_pos.mpr (hs.Y_lt_A hu))
      (add_pos_of_pos_of_nonneg (hs.A_pos hu) (s.Y_nonneg hu))

private theorem Good.U_le {s : Slab} (hs : Good s) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) (i j : ℕ) :
    s.U u i j ≤ (s.entry i j).eval (1-u) u / scale := by
  unfold Slab.U
  split
  · exact hs.boundary hu ‹_›
  · exact le_rfl

private theorem factor_incoming (i j : ℕ) :
    ((i+1 : ℕ) : ℝ) * factor (i+1) j + ((j+1 : ℕ) : ℝ) * factor i (j+1) = q * factor i j := by
  have hi : 0 < (i.factorial : ℝ) := by positivity
  have hj : 0 < (j.factorial : ℝ) := by positivity
  unfold factor
  rw [q_eq, Nat.factorial_succ, Nat.factorial_succ, Nat.add_right_comm i 1 j,
    ← Nat.add_assoc i j 1, pow_succ]
  push_cast
  field_simp
  ring

-- Differential comparison for the unscaled degree envelope of a good slab on `[0,1]`.
theorem Good.transport {s : Slab} (hs : Good s) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1)
    (i j : ℕ) :
    ∃ d : ℝ, HasDerivAt (fun v => s.U v i j) d u ∧
      2 * s.dt * s.A u * (((i+1 : ℕ) : ℝ) * s.U u (i+1) j +
        ((j+1 : ℕ) : ℝ) * s.U u i (j+1)) ≤ d + s.R u i j := by
  by_cases hij : 16 < max i j
  · have hi : 16 < max (i+1) j := by omega
    have hj : 16 < max i (j+1) := by omega
    simp only [Slab.U, Slab.R, hij, hi, hj, ↓reduceIte, uncut]
    refine ⟨_, ((hasDerivAt_gaussian _).comp u (hs.hasDerivAt_A u)).mul_const (factor i j), ?_⟩
    apply le_of_eq
    linear_combination 2 * s.dt * s.A u * gaussian (s.A u) * factor_incoming i j
  · have hp : HasDerivAt (fun v => s.U v i j)
        ((s.entry i j).slope (1-u) u / scale) u := by
      simp only [Slab.U, hij, ↓reduceIte]
      exact ((s.entry i j).hasDerivAt_eval _).div_const _
    refine ⟨_, hp, ?_⟩
    have ht := hs.dt_pos
    have ha := hs.A_pos hu
    have hsc := scale_pos
    have hc := clock_pos
    refine (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left (hs.U_le hu (i+1) j) (Nat.cast_nonneg (i+1)))
      (mul_le_mul_of_nonneg_left (hs.U_le hu i (j+1)) (Nat.cast_nonneg (j+1))))
      (by positivity : 0 ≤ 2 * s.dt * s.A u)).trans ?_
    simp only [Slab.R, hij, ↓reduceIte, Slab.dt, Slab.A, time]
    have ht' := raw_transport s i j (sub_nonneg.mpr hu.2) hu.1 (sub_add_cancel _ _)
    field_simp
    linarith only [ht']

end

end MathlibExt.Combinatorics.RandomThreeSatWanted.Internal.Rates
