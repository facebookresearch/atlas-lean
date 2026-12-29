/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.BoundedTernary.Cylinders
public import MathlibExt.NumberTheory.BoundedTernary.RootPair
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Odd values on neighboring columns

The form modulo two is a nonzero linear functional. Replacing the columns
`(u,v)` by `(u+v,u)` twice therefore gives three pairs, at least one with both
values odd. If all three have small values of opposite signs, the determinant
identity expresses the parameter as a square plus a product of small odd factors.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.BoundedTernary

/-- A decomposition `n = k² + hj` with both factors odd and their squares at most `n`. -/
def OddSplit (n : ℕ) : Prop :=
  ∃ h j k : ℕ, n = k ^ 2 + h * j ∧ h ^ 2 ≤ n ∧ j ^ 2 ≤ n ∧ h % 2 = 1 ∧ j % 2 = 1

/-- An odd split gives a bounded representation with the exact difference of squares. -/
theorem OddSplit.represent {n : ℕ} (hn : OddSplit n) :
    ∃ x y z : ℕ, x ^ 2 + y ^ 2 = n + z ^ 2 ∧ x ^ 2 ≤ n ∧ y ^ 2 ≤ n ∧ z ^ 2 ≤ n := by
  obtain ⟨h, j, k, hk, hh, hj, hp, hq⟩ := hn
  let u := (h + j) / 2
  let v := (max h j - min h j) / 2
  have h₁ : u + v = max h j := by unfold u v; omega
  have h₂ : u = min h j + v := by unfold u v; omega
  have h₃ : max h j * min h j = h * j := by
    rcases le_total h j with h' | h'
    · rw [max_eq_right h', min_eq_left h', mul_comm]
    · rw [max_eq_left h', min_eq_right h']
  have hm : max h j ^ 2 ≤ n := by rw [max_pow]; exact max_le hh hj
  refine ⟨k, u, v, ?_, by omega, (Nat.pow_le_pow_left (by omega) 2).trans hm,
    (Nat.pow_le_pow_left (by omega) 2).trans hm⟩
  rw [hk, ← h₃, ← h₁, h₂]
  ring

namespace RootDatum

variable {n : ℕ} (p : RootDatum n) (M : Cylinder)

/-- The integral quadratic form with coefficients `a, 2b, c`. -/
def form (s t : ℤ) : ℤ := p.a * s ^ 2 + 2 * p.b * s * t + p.c * t ^ 2

/-- The two column values have nonpositive product and squares at most `n`. -/
def Small : Prop :=
  p.form M.A M.C * p.form M.B M.D ≤ 0 ∧
    p.form M.A M.C ^ 2 ≤ n ∧ p.form M.B M.D ^ 2 ≤ n

private lemma of_odd (hs : p.Small M)
    (ha : p.form M.A M.C % 2 = 1) (hb : p.form M.B M.D % 2 = 1) : OddSplit n := by
  let k : ℤ := p.a * M.A * M.B + p.b * (M.A * M.D + M.B * M.C) + p.c * M.C * M.D
  have he : (n : ℤ) = k ^ 2 - p.form M.A M.C * p.form M.B M.D := by
    have hd : (M.A * M.D - M.B * M.C) ^ 2 = 1 := by rw [← sq_abs, M.det, one_pow]
    rw [← p.disc]
    unfold k form
    linear_combination -((p.b : ℤ) ^ 2 - p.a * p.c) * hd
  obtain ⟨h, hx, hy⟩ := hs
  refine ⟨(p.form M.A M.C).natAbs, (p.form M.B M.D).natAbs, k.natAbs, ?_, ?_, ?_,
    by omega, by omega⟩
  · rw [← Int.ofNat_inj, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Int.natCast_natAbs,
      Int.natCast_natAbs, Int.natCast_natAbs, sq_abs, ← abs_mul, abs_of_nonpos h, ← sub_eq_add_neg]
    exact he
  · rwa [← Int.ofNat_le, Nat.cast_pow, Int.natCast_natAbs, sq_abs]
  · rwa [← Int.ofNat_le, Nat.cast_pow, Int.natCast_natAbs, sq_abs]

private lemma some_odd : p.form M.A M.C % 2 = 1 ∨ p.form M.B M.D % 2 = 1 := by
  have hd : (M.A * M.D - M.B * M.C) ^ 2 = 1 := by rw [← sq_abs, M.det, one_pow]
  have h : (p.a : ℤ) = p.form M.A M.C * M.D ^ 2 + p.form M.B M.D * M.C ^ 2 -
      2 * (M.C * M.D * (p.a * M.A * M.B + p.b * (M.A * M.D + M.B * M.C) +
        p.c * M.C * M.D)) := by
    unfold form
    linear_combination -(p.a : ℤ) * hd
  by_contra! he
  obtain ⟨u, hu⟩ : 2 ∣ p.form M.A M.C := Int.dvd_of_emod_eq_zero (by omega)
  obtain ⟨v, hv⟩ : 2 ∣ p.form M.B M.D := Int.dvd_of_emod_eq_zero (by omega)
  rw [hu, hv, mul_assoc 2 u, mul_assoc 2 v,
    ← mul_add, ← mul_sub] at h
  obtain ⟨s, t, hs⟩ := p.cop
  rw [h, mul_left_comm, mul_left_comm t, ← mul_add] at hs
  omega

private lemma step :
    p.form (M.child 0).A (M.child 0).C % 2 =
      (p.form M.A M.C + p.form M.B M.D) % 2 := by
  have h : p.form (M.child 0).A (M.child 0).C =
      p.form M.A M.C + p.form M.B M.D +
        2 * (p.a * M.A * M.B + p.b * (M.A * M.D + M.B * M.C) + p.c * M.C * M.D) := by
    simp [Cylinder.child, form]
    ring
  rw [h]
  omega

/-- Small column values at a cylinder and its next two successive digit-one
children yield an odd split of `n`. -/
theorem oddSplit_of_small (h : p.Small M) (h₁ : p.Small (M.child 0))
    (h₂ : p.Small ((M.child 0).child 0)) : OddSplit n := by
  have ht := p.some_odd M
  have hu := p.step M
  have hv := p.step (M.child 0)
  change _ = (p.form (M.child 0).A (M.child 0).C + p.form M.A M.C) % 2 at hv
  by_cases ha : p.form M.A M.C % 2 = 1
  · by_cases hb : p.form M.B M.D % 2 = 1
    · exact p.of_odd M h ha hb
    · exact p.of_odd _ h₁ (by omega) ha
  have hw : p.form (M.child 0).A (M.child 0).C % 2 = 1 := by omega
  exact p.of_odd _ h₂ (by omega) hw

end RootDatum
end MathlibExt.NumberTheory.BoundedTernary
