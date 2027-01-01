/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Additive.PowerSums.WeylInverse
public import MathlibExt.Combinatorics.Additive.PowerSums.PowerProgression
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Algebra.Polynomial.Div
import MathlibExt.Data.Finset.PeriodicCount
import Mathlib.Tactic.Ring

/-!
# Complete rational periods on the power progression
-/

open Finset Polynomial

namespace MathlibExt.Combinatorics.Additive.PowerSums

@[expose] public noncomputable section

variable {k D M N : ℕ}

private theorem perm {R : Type} [CommRing R] [Finite R] (d : R) (hd : IsNilpotent d) (f : R[X]) :
    Function.Bijective (fun x => x + d * f.eval x) := by
  suffices h : Function.Injective (fun x => x + d * f.eval x) from
    ⟨h, Finite.injective_iff_surjective.mp h⟩
  intro x y h
  obtain ⟨b, hb⟩ := Polynomial.sub_dvd_eval_sub x y f
  have hu := ((Commute.all d b).isNilpotent_mul_right hd).isUnit_one_add
  apply sub_eq_zero.mp
  apply hu.mul_left_cancel
  rw [mul_zero, show (1 + d * b) * (x - y) = x + d * f.eval x - (y + d * f.eval y) by
    rw [add_sub_add_comm, ← mul_sub, hb]; ring]
  exact sub_eq_zero.mpr h

/-- For `N > 0`, integer `a` and natural `x`, the phase at `a x / N` equals the standard
character on the residue of `x a`, by `Real.fourierChar_apply` and `ZMod.stdAddChar_coe`. -/
theorem phase_rat [NeZero N] (a : ℤ) (x : ℕ) :
    phase ((a : ℝ) / N * x) = ZMod.stdAddChar ((x : ZMod N) * (a : ZMod N)) := by
  rw [show (x : ZMod N) * (a : ZMod N) = ((x * a : ℤ) : ZMod N) by
    push_cast; rfl, ZMod.stdAddChar_coe, show phase _ = _ from
      Real.fourierChar_apply ((a : ℝ) / N * x)]
  congr 1
  push_cast
  ring

open Fin.CommRing in
/-- By `AddChar.sum_mulShift`, permuting a complete aligned period preserves its sum. -/
private theorem period_sum [NeZero M] (f : ℕ → ℕ) (a : ℤ) (g : ZMod M → ZMod M)
    (hg : Function.Bijective g) (hf : ∀ n, (f n : ZMod M) = g n)
    {b : ℕ} (hb : M ∣ b) :
    ∑ j ∈ Ico b (b + M), phase ((a : ℝ) / M * f j) =
      (M : ℂ) * (if (a : ZMod M) = 0 then 1 else 0) := by
  rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel_left, ← Fin.sum_univ_eq_sum_range]
  have hp : (b : ZMod M) = 0 := (ZMod.natCast_eq_zero_iff b M).mpr hb
  let e := (ZMod.finEquiv M).toEquiv.trans (Equiv.ofBijective g hg)
  trans ∑ j : ZMod M, ZMod.stdAddChar (j * (a : ZMod M))
  · apply Fintype.sum_equiv e
    intro i
    rw [phase_rat, hf, Nat.cast_add, hp, zero_add]
    have h : (i.val : ZMod M) = ZMod.finEquiv M i := by
      rw [← map_natCast (ZMod.finEquiv M), Fin.cast_val_eq_self]
    rw [h]
    rfl
  · rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar M), ZMod.card]
    split <;> simp

/-- For `M > 0`, natural `x ≤ y` both divisible by `M`, and integer `a`, the sum at
frequency `a / M` over `[x,y)` is `y - x` if `M` divides `a` and zero otherwise, by
`ModularCurve.CupPairing.OrbitSum.sum_range_mul_of_periodic`. -/
theorem interval_sum [NeZero M] {x y : ℕ} (hx : M ∣ x) (hy : M ∣ y) (hxy : x ≤ y) (a : ℤ) :
    ∑ j ∈ Ico x y, phase ((a : ℝ) / M * j) =
      ((y - x : ℕ) : ℂ) * (if (a : ZMod M) = 0 then 1 else 0) := by
  obtain ⟨q, hq⟩ := Nat.dvd_sub hy hx
  let F := fun j : ℕ => phase ((a : ℝ) / M * (x + j : ℕ))
  have hp (j : ℕ) : F (j + M) = F j := by
    unfold F
    rw [phase_rat, phase_rat]
    simp
  have he : (∑ j ∈ range M, F j) = (M : ℂ) * (if (a : ZMod M) = 0 then 1 else 0) := by
    simpa only [sum_Ico_eq_sum_range, Nat.add_sub_cancel_left, id_eq, F] using
      period_sum id a id Function.bijective_id (fun _ => rfl) hx
  have hy' : y = x + M * q := by rw [← hq, Nat.add_sub_of_le hxy]
  rw [hy', sum_Ico_eq_sum_range, Nat.add_sub_cancel_left,
    ModularCurve.CupPairing.OrbitSum.sum_range_mul_of_periodic F M hp, he, nsmul_eq_mul,
    Nat.cast_mul, mul_comm (M : ℂ) (q : ℂ), mul_assoc]

/-- For all natural `k` and `Q`, `k Q` is nilpotent modulo `Q * top k (k * Q)`. -/
theorem nilpotent (k Q : ℕ) :
    IsNilpotent ((k * Q : ℕ) : ZMod (Q * top k (k * Q))) := by
  let D := k * Q
  have h₁ : Q ∣ D := dvd_mul_left ..
  have h₂ : k ∣ D := dvd_mul_right ..
  refine ⟨1 + ((k - 2) + (k - 1)), ?_⟩
  rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff, pow_add, pow_one, pow_add]
  exact Nat.mul_dvd_mul h₁ (Nat.mul_dvd_mul (pow_dvd_pow_of_dvd h₂ _) dvd_rfl)

/-- The progression preserves divisibility by `M` at multiples of `M`. -/
theorem dvd_prog {n : ℕ} (h : M ∣ n) (k D : ℕ) : M ∣ prog k D n := by
  apply dvd_add h
  apply dvd_sum
  intro j hj
  exact dvd_mul_of_dvd_right (dvd_pow h (by have := (mem_Icc.mp hj).1; omega)) _

/-- Suppose `D` is nilpotent modulo a positive `M` and `M` divides `b`. For integer `a`,
the sum at frequency `a / M` over progression values with indices in `[b,b+M)` is `M`
if `M` divides `a` and zero otherwise. -/
theorem progression_sum [NeZero M] (k : ℕ) (hd : IsNilpotent (D : ZMod M))
    {b : ℕ} (hb : M ∣ b) (a : ℤ) :
    ∑ j ∈ Ico b (b + M), phase ((a : ℝ) / M * prog k D j) =
      (M : ℂ) * (if (a : ZMod M) = 0 then 1 else 0) := by
  let f := (auxPoly k D).map (Nat.castRingHom (ZMod M))
  refine period_sum (prog k D) a _ (perm _ hd f) ?_ hb
  intro n
  rw [← eval_poly, poly, eval_add, eval_mul, eval_X, eval_C, Nat.cast_add, Nat.cast_mul]
  have h := Polynomial.eval_map_apply (p := auxPoly k D) (Nat.castRingHom (ZMod M)) n
  exact congrArg (fun z => (n : ZMod M) + D * z) h.symm

end

end MathlibExt.Combinatorics.Additive.PowerSums
