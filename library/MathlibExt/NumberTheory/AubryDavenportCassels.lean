/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.Data.Rat.Cast.Order
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Aubry–Davenport–Cassels descent for an integral-valued quadratic form

Start with a rational representation of an integer and clear denominators. Unless the point
is already integral, approximate it by an integral vector. Polarization supplies a new
representation whose denominator is strictly smaller in absolute value.

## References

* P. L. Clark, *Euclidean quadratic forms and ADC-forms: I*, Theorem 1, p. 1, and Theorem 8,
  pp. 7–8, <https://web.archive.org/web/20210313123009id_/http://alpha.math.uga.edu/~pete/ADCFormsI.pdf>.
-/

namespace MathlibExt.NumberTheory

open QuadraticMap

private abbrev liftZ {ι : Type*} (z : ι → ℤ) : ι → ℚ := fun i ↦ z i

private lemma clear {ι : Type*} [Finite ι] (x : ι → ℚ) :
    ∃ (t : ℤ) (u : ι → ℤ), t ≠ 0 ∧ liftZ u = (t : ℚ) • x := by
  obtain ⟨t, ht⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) x
  choose u hu using ht
  refine ⟨t.val, u, mem_nonZeroDivisors_iff_ne_zero.mp t.prop, funext fun i ↦ ?_⟩
  simpa [liftZ, zsmul_eq_mul] using hu i

/-- **Aubry–Davenport–Cassels descent over the integers.**
Let $Q$ be a rational quadratic form integral-valued on the integer lattice. Suppose each
nonintegral rational point $x$ admits a lattice point $y$ with $0<Q(x-y)<1$. Then every
integer represented by $Q$ over the rationals is represented on the integer lattice.

Source: P. L. Clark, *Euclidean quadratic forms and ADC-forms: I*, Theorem 1, p. 1, and
Theorem 8, pp. 7–8, <https://web.archive.org/web/20210313123009id_/http://alpha.math.uga.edu/~pete/ADCFormsI.pdf>. The formulation using
only lattice-integrality and the positive approximation inequality is derived here. -/
public theorem aubry_davenport_cassels {ι : Type*} [Finite ι] (Q : QuadraticForm ℚ (ι → ℚ))
    (hint : ∀ z : ι → ℤ, ∃ k : ℤ, Q (fun i ↦ (z i : ℚ)) = k)
    (hnear : ∀ x : ι → ℚ, (¬∃ z : ι → ℤ, x = fun i ↦ (z i : ℚ)) →
      ∃ y : ι → ℤ, 0 < Q (x - fun i ↦ (y i : ℚ)) ∧ Q (x - fun i ↦ (y i : ℚ)) < 1)
    {d : ℤ} (hd : ∃ x, Q x = d) : ∃ z : ι → ℤ, Q (fun i ↦ (z i : ℚ)) = d := by
  classical
  obtain ⟨x₀, hx₀⟩ := hd
  obtain ⟨t₀,u₀,ht₀,hu₀⟩ := clear x₀
  suffices h : ∀ n : ℕ, ∀ (t : ℤ) (u : ι → ℤ), t.natAbs = n → t ≠ 0 →
      Q (liftZ u) = (t : ℚ)^2*d → ∃ z : ι → ℤ, Q (liftZ z) = d by
    apply h _ t₀ u₀ rfl ht₀; rw [hu₀,Q.map_smul,hx₀]; ring
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro t u ht ht₁ hu
    have hn : (t : ℚ) ≠ 0 := Int.cast_ne_zero.mpr ht₁
    let x := (t : ℚ)⁻¹ • liftZ u
    have hux : liftZ u = (t : ℚ) • x := by simp [x, smul_smul, hn]
    have hx : Q x = d := by
      dsimp only [x]; rw [Q.map_smul, hu, smul_eq_mul]; field_simp
    by_cases hi : ∃ z : ι → ℤ, x = liftZ z
    · obtain ⟨z, hz⟩ := hi; exact ⟨z, hz ▸ hx⟩
    obtain ⟨y, hy₁, hy₂⟩ := hnear x hi
    obtain ⟨v, hv⟩ := hint y
    obtain ⟨c, hc⟩ := hint (u+y)
    obtain ⟨s, hs⟩ := hint u
    have hsum : liftZ (u+y) = liftZ u + liftZ y := by ext i; simp [liftZ]
    change Q (liftZ (u+y)) = c at hc; rw [hsum] at hc
    let a := v-d
    let b := 2*d*t - (c-s-v)
    let T := a*t+b
    let U := a • u + b • y
    have hp : polar Q (liftZ u) (liftZ y) = ((c-s-v : ℤ) : ℚ) := by
      rw [polar,hc,hs,hv]; push_cast; ring
    have hT : (T : ℚ) = (t : ℚ) * Q (x - liftZ y) := by
      rw [sub_eq_add_neg, QuadraticMap.map_add Q, Q.map_neg, Q.polar_neg_right, hx, hv]
      rw [hux, Q.polar_smul_left, smul_eq_mul] at hp
      dsimp [T,a,b]; push_cast at hp ⊢; linear_combination hp
    have hdec : T.natAbs < n := by
      rw [← ht]; have h : |(T : ℚ)| < |(t : ℚ)| := by
        rw [hT, abs_mul, abs_of_pos hy₁]; exact mul_lt_of_lt_one_right (abs_pos.mpr hn) hy₂
      exact_mod_cast (show (T.natAbs : ℚ) < t.natAbs by simpa using h)
    have ht₂ : T ≠ 0 := by
      intro hz; rw [hz, Int.cast_zero] at hT; exact (mul_ne_zero hn hy₁.ne') hT.symm
    apply ih _ hdec T U rfl ht₂
    have hU : liftZ U = (a : ℚ) • liftZ u + (b : ℚ) • liftZ y := by
      ext i; simp [liftZ, U, zsmul_eq_mul]
    rw [hU, QuadraticMap.map_add Q, Q.map_smul, Q.map_smul, Q.polar_smul_left,
      Q.polar_smul_right, hp, hv, hu]
    dsimp [T,a,b]; push_cast; ring

end MathlibExt.NumberTheory
