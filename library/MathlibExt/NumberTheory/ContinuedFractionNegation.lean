/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.ContinuedFractions.Computation.Translations
public import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Algebra.ContinuedFractions.Translations
import Mathlib.Data.Seq.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Negating an infinite regular continued fraction

## References

* Keith Conrad, [*Negation and inversion of continued fractions*](https://kconrad.math.uconn.edu/blurbs/ugradnumthy/contfrac-neg-invert.pdf),
  February 2019 version, p. 1, negation formulas.
-/

namespace GenContFract

open Int
open GenContFract (of)
private noncomputable abbrev D (x : ℝ) (n : ℕ) := (of x).partDens.get? n

private theorem den_zero {x : ℝ} (hx : fract x ≠ 0) : D x 0 = some (⌊(fract x)⁻¹⌋ : ℝ) := by
  have h : (of x).s.get? 0 = some _ := of_s_head hx
  exact partDen_eq_s_b h

private theorem den_succ (x : ℝ) (n : ℕ) : D x (n + 1) = D (fract x)⁻¹ n := by
  simp only [D, partDens, Stream'.Seq.map_get?, of_s_succ]

private theorem den_eq_of_fract_eq {v w : ℝ} (h : fract v = fract w) (hv : fract v ≠ 0) (n : ℕ) :
    D v n = D w n := by
  cases n with
  | zero => rw [den_zero hv, den_zero (h ▸ hv), h]
  | succ n => rw [den_succ, den_succ, h]

/-- **Negation of an infinite regular continued fraction.** Let the irrational real number $x$
have digits $[a_0;a_1,a_2,\ldots]$. If $a_1\ge2$, the digits of $-x$ are
$[-a_0-1;1,a_1-1,a_2,a_3,\ldots]$. If $a_1=1$, they are $[-a_0-1;a_2+1,a_3,a_4,\ldots]$.

Source: Keith Conrad, [*Negation and inversion of continued fractions*](https://kconrad.math.uconn.edu/blurbs/ugradnumthy/contfrac-neg-invert.pdf),
p. 1, negation formulas, restricted to the infinite expansions. -/
public theorem of_neg_digits {x : ℝ} (hx : Irrational x) :
    (of (-x)).h = -(of x).h - 1 ∧
    (∀ a : ℝ, (of x).partDens.get? 0 = some a → 2 ≤ a →
      (of (-x)).partDens.get? 0 = some 1 ∧ (of (-x)).partDens.get? 1 = some (a - 1) ∧
      ∀ n, (of (-x)).partDens.get? (n + 2) = (of x).partDens.get? (n + 1)) ∧
    ((of x).partDens.get? 0 = some 1 →
      (of (-x)).partDens.get? 0 = ((of x).partDens.get? 1).map (· + 1) ∧
      ∀ n, (of (-x)).partDens.get? (n + 1) = (of x).partDens.get? (n + 2)) := by
  let y := (fract x)⁻¹
  let z := (fract (-x))⁻¹
  have hf : 0 < fract x := fract_pos.mpr (hx.ne_int _)
  have hf' : fract (-x) ≠ 0 := fract_neg_eq_zero.not.mpr hf.ne'
  have hy : 1 < y := (one_lt_inv₀ hf).mpr (fract_lt_one _)
  have hyirr : Irrational y := (hx.sub_intCast ⌊x⌋).inv
  have hfy := (fract_pos.mpr (hyirr.ne_int _)).ne'
  have hz : z = (y - 1)⁻¹ + 1 := by
    dsimp [z, y]
    rw [fract_neg hf.ne']; field_simp [hf.ne', (sub_pos.mpr (fract_lt_one x)).ne']; ring
  have hhead : (of (-x)).h = -(of x).h - 1 := by
    rw [of_h_eq_floor, of_h_eq_floor, floor_neg,
      (ceil_eq_floor_add_one_iff_notMem x).mpr (fract_eq_zero_iff.not.mp hf.ne')]
    push_cast; ring
  refine ⟨hhead, ?_, ?_⟩
  · intro a hₐ h₂
    have ha : (⌊y⌋ : ℝ) = a := Option.some.inj ((den_zero hf.ne').symm.trans hₐ)
    have hgt : 2 < y := lt_of_le_of_lt (h₂.trans_eq ha.symm)
      (lt_of_le_of_ne (floor_le _) (hyirr.ne_int _).symm)
    have hmin : 1 < y - 1 := by linarith
    have hzi : ⌊z⌋ = 1 := floor_eq_iff.mpr (by
      rw [hz]; push_cast; constructor <;> linarith [inv_pos.mpr (zero_lt_one.trans hmin),
        inv_lt_one_of_one_lt₀ hmin])
    have hzfr : fract z = (y - 1)⁻¹ := by rw [fract, hzi, hz]; push_cast; ring
    have hz₀ : fract z ≠ 0 := hzfr ▸ inv_ne_zero (sub_pos.mpr hy).ne'
    have hznext : (fract z)⁻¹ = y - 1 := by rw [hzfr, inv_inv]
    change D (-x) 0 = _ ∧ D (-x) 1 = _ ∧ ∀ n, D (-x) (n + 2) = D x (n + 1)
    refine ⟨?_, ?_, fun n ↦ ?_⟩
    · rw [den_zero hf']; change some (⌊z⌋ : ℝ) = _; rw [hzi]; norm_num
    · rw [den_succ, den_zero hz₀, hznext, floor_sub_one]; push_cast; rw [ha]
    · rw [den_succ, den_succ z, den_succ x, hznext]
      exact den_eq_of_fract_eq (fract_sub_one y) (by simpa using hfy) n
  · intro h₁
    have ha : ⌊y⌋ = 1 := by
      exact_mod_cast Option.some.inj ((den_zero hf.ne').symm.trans h₁)
    have hz' : z = (fract y)⁻¹ + 1 := by simpa [fract, ha] using hz
    have hy₂irr : Irrational (fract y)⁻¹ := (hyirr.sub_intCast ⌊y⌋).inv
    have hzfr : fract z = fract (fract y)⁻¹ := by rw [hz', fract_add_one]
    change D (-x) 0 = (D x 1).map _ ∧ ∀ n, D (-x) (n + 1) = D x (n + 2)
    constructor
    · rw [den_zero hf', den_succ x, den_zero hfy]
      change some (⌊z⌋ : ℝ) = _; rw [hz', floor_add_one]; simp
    · intro n
      rw [den_succ, den_succ x, den_succ y]
      exact den_eq_of_fract_eq hzfr (hzfr ▸ (fract_pos.mpr (hy₂irr.ne_int _)).ne') n

end GenContFract
