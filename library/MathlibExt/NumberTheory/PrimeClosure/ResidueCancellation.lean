/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.PrimeClosure.ProgressionMass
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.NumberTheory.Primorial
import MathlibExt.NumberTheory.RamanujanSum.Identities
import Mathlib.Tactic

/-!
# Rational frequencies on a primorial progression

Let `W` be the primorial through `w ≥ 1` and let the character frequency be a unit modulo
`q > 0`. If `W` is a nonunit modulo `q`, a nonzero annihilator gives a translation fixing all
residue weights and changing the character. If `W` is a unit, the complete sum reduces to a
Ramanujan sum.
-/

open Finset MetaMathlibExt

namespace MathlibExt.NumberTheory.PrimeClosure

variable {q : ℕ} [NeZero q]

private theorem nonunit_sum (a b t : ZMod q) (ha : ¬IsUnit a) (ht : IsUnit t)
    (f : ZMod q → ℂ) :
    ∑ x : ZMod q, f (a * x + b) * ZMod.stdAddChar (t * x) = 0 := by
  have hn : ¬Function.Injective (a * ·) := by
    intro hin
    obtain ⟨y, hy⟩ := (Finite.injective_iff_surjective.mp hin) 1
    exact ha (isUnit_iff_exists_inv.mpr ⟨y, hy⟩)
  obtain ⟨x, y, he, hne⟩ := Function.not_injective_iff.mp hn
  let d := x - y
  have hd : a * d = 0 := by rw [show a * d = a * x - a * y from mul_sub .., he, sub_self]
  have hc : ZMod.stdAddChar (t * d) ≠ 1 := by
    intro h
    have h₀ := ZMod.injective_stdAddChar (h.trans (AddChar.map_zero_eq_one _).symm)
    exact hne (sub_eq_zero.mp (ht.mul_right_eq_zero.mp h₀))
  let g (x : ZMod q) := f (a * x + b) * ZMod.stdAddChar (t * x)
  have h : (∑ x, g x) * ZMod.stdAddChar (t * d) = ∑ x, g x := by
    rw [sum_mul]
    refine (sum_congr rfl ?_).trans (Equiv.sum_comp (Equiv.addRight d) g)
    intro i _
    simp [g, mul_add, hd, AddChar.map_add_eq_mul, mul_assoc]
  exact (mul_eq_zero.mp (show (∑ x, g x) * (ZMod.stdAddChar (t * d) - 1) = 0 by
    rw [mul_sub, mul_one, h, sub_self])).resolve_right (sub_ne_zero.mpr hc)

private theorem unit_sum (a t : (ZMod q)ˣ) (b : ZMod q) :
    ‖∑ x : ZMod q with IsUnit ((a : ZMod q) * x + b),
      ZMod.stdAddChar ((t : ZMod q) * x)‖ ≤ 1 := by
  let d := t * a⁻¹
  have he : (∑ x : ZMod q with IsUnit ((a : ZMod q) * x + b),
      ZMod.stdAddChar ((t : ZMod q) * x)) =
      (∑ u : (ZMod q)ˣ, ZMod.stdAddChar (u : ZMod q)) *
        ZMod.stdAddChar (-((d : ZMod q) * b)) := by
    rw [sum_mul]
    symm
    refine sum_bij (fun u _ => (t⁻¹ : (ZMod q)ˣ).val * (u.val - d.val * b))
      ?_ ?_ ?_ ?_
    · intro u _
      have hu := (d⁻¹ * u).isUnit
      rw [mem_filter]
      refine ⟨mem_univ _, ?_⟩
      have hd : a.val * (t⁻¹ : (ZMod q)ˣ).val = (d⁻¹ : (ZMod q)ˣ).val := by simp [d]
      rw [← mul_assoc, hd, mul_sub, ← mul_assoc, Units.inv_mul, one_mul, sub_add_cancel]
      exact hu
    · intro u _ v _ h
      exact Units.ext (sub_left_inj.mp ((t⁻¹).isUnit.mul_right_inj.mp h))
    · intro x hx
      obtain ⟨v, hv⟩ := (mem_filter.mp hx).2
      refine ⟨d * v, mem_univ _, ?_⟩
      have hd : d.val * a.val = t.val := by simp [d, mul_assoc]
      rw [Units.val_mul, hv, mul_add, add_sub_cancel_right, ← mul_assoc d.val, hd, ← mul_assoc,
        Units.inv_mul, one_mul]
    · intro u _
      rw [← mul_assoc t.val, Units.mul_inv, one_mul, ← AddChar.map_add_eq_mul, sub_eq_add_neg]
  have h := norm_ramanujanSum_le_gcd (n := q) 1
  rw [he, norm_mul, AddChar.norm_apply, mul_one]
  simpa [ramanujanSum, Int.gcd_eq_natAbs] using h

/-- For `W` the primorial through `w ≥ 1`, any natural `b`
and a unit `t` modulo any positive `q`, the complete
weighted character sum differs from the constant-frequency contribution
(one for `q = 1`, zero otherwise) by at most `1/w`. -/
public theorem residue_cancellation {w : ℕ} (hw : 1 ≤ w) (b : ℕ)
    (t : ZMod q) (ht : IsUnit t) :
    ‖(∑ x : ZMod q, (residueMass (primorial w) b x : ℂ) * ZMod.stdAddChar (t * x)) -
      (if q = 1 then 1 else 0)‖ ≤ 1 / (w : ℝ) := by
  let W := primorial w
  have hw₀ : 0 < W := primorial_pos w
  have ht₀ : (0 : ℝ) < W.totient := by exact_mod_cast Nat.totient_pos.mpr hw₀
  by_cases hq : q = 1
  · subst q
    have h₁ (x : ZMod 1) : residueMass W b x = 1 := by
      simp [residueMass, Subsingleton.elim (_ : ZMod 1) 0, div_self ht₀.ne']
    change ‖(∑ x : ZMod 1, (residueMass W b x : ℂ) * ZMod.stdAddChar (t * x)) - _‖ ≤ _
    simp [h₁, Subsingleton.elim (_ : ZMod 1) 0]
  rw [ite_eq_right hq, sub_zero]
  by_cases ha : W.Coprime q
  · obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd hq
    have hw' : w < p := lt_of_not_ge fun h =>
      hp.coprime_iff_not_dvd.mp ((ha.coprime_dvd_right hd).coprime_dvd_left
        (hp.dvd_primorial_iff.mpr h)) (dvd_refl _)
    have hh := Nat.le_of_dvd (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q)))
      (Nat.totient_dvd_of_dvd hd)
    rw [Nat.totient_prime hp] at hh
    have hφ : (w : ℝ) ≤ q.totient := by exact_mod_cast (show w ≤ q.totient by omega)
    have hφ₀ : (0 : ℝ) < q.totient := by
      exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
    obtain ⟨a, h₁⟩ := (ZMod.isUnit_iff_coprime W q).mpr ha
    obtain ⟨u, rfl⟩ := ht
    have he (x : ZMod q) : residueMass W b x =
        if IsUnit ((a : ZMod q) * x + b) then 1 / (q.totient : ℝ) else 0 := by
      rw [residueMass, h₁, Nat.totient_mul ha, Nat.cast_mul]
      split_ifs <;> field_simp
    change ‖∑ x : ZMod q, (residueMass W b x : ℂ) * _‖ ≤ _
    simp only [he, apply_ite Complex.ofReal, Complex.ofReal_zero, ite_mul, zero_mul,
      ← sum_filter, ← mul_sum, norm_mul, Complex.norm_real, Real.norm_of_nonneg
        (by positivity : 0 ≤ 1 / (q.totient : ℝ))]
    exact (mul_le_of_le_one_right (by positivity) (unit_sum a u b)).trans
      (one_div_le_one_div_of_le (by exact_mod_cast (show 0 < w from hw)) hφ)
  · let f (y : ZMod q) : ℂ := Complex.ofReal (if IsUnit y then
      W.totient / ((W * q).totient : ℝ) else 0)
    have hh := nonunit_sum (W : ZMod q) (b : ZMod q) t
      (mt (ZMod.isUnit_iff_coprime W q).mp ha) ht f
    change ‖∑ x : ZMod q, (residueMass W b x : ℂ) * ZMod.stdAddChar (t * x)‖ ≤ _
    simp only [f] at hh
    simp only [residueMass, hh, norm_zero]
    positivity

end MathlibExt.NumberTheory.PrimeClosure
