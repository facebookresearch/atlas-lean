/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Rat.Floor
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic

/-!
# A generalized Pell equation with no integral solution

Two rational points with coprime denominators give solutions modulo all moduli. Multiplication
by the inverse of the norm-one unit $163+18\sqrt{82}$ reduces the second integral coordinate.

## References

* Brian Conrad, Math 154, *Generalized Pell equation*, Example 3.2, p. 4,
  <https://math.stanford.edu/~conrad/154Page/handouts/genpell.pdf>.
-/

namespace MathlibExt.NumberTheory

private lemma noPoint (x y : ℕ) (h : (x : ℤ) ^ 2 - 82 * (y : ℤ) ^ 2 = 31) : False := by
  induction y using Nat.strong_induction_on generalizing x with | ind y ih =>
    by_cases small : y ≤ 5
    · have bound : x ≤ 46 := by
        by_contra! g
        have y2 := Nat.pow_le_pow_left small 2
        have x2 := Nat.pow_le_pow_left g 2; zify at *; nlinarith
      interval_cases y <;> interval_cases x <;> norm_num at h
    let a : ℤ := 163*x-1476*y; let b : ℤ := 163*y-18*x
    have H : a^2-82*b^2=31 := by dsimp [a,b]; linear_combination h
    have up : 18*(x:ℤ)<164*y := by
      by_contra! g; have t := mul_self_le_mul_self (by positivity : (0:ℤ) ≤ 164*y) g
      have lo : (36:ℤ)≤(y:ℤ)^2 := by exact_mod_cast (Nat.pow_le_pow_left (by omega : 6≤y) 2)
      nlinarith only [t,h,lo]
    have down : 162*(y:ℤ)<18*x := by
      by_contra! g; have t := mul_self_le_mul_self (by positivity : (0:ℤ)≤18*x) g
      nlinarith only [t,h,sq_nonneg (y:ℤ)]
    have lt : b.natAbs < y := by dsimp [b]; omega
    exact ih b.natAbs lt a.natAbs (by simpa [Int.natCast_natAbs,sq_abs] using H)

private lemma modular (m : ℕ) (hm : 0 < m) : ∃ x y : ZMod m, x^2-82*y^2=31 := by
  have lift (k d u v : ℕ) (hu : u^2+0=82*v^2+31*d^2) (hc : d.Coprime k) :
      ∃ x y : ZMod k, x^2-82*y^2=31 := by
    obtain ⟨z,hz⟩ := (ZMod.isUnit_iff_coprime d k).mpr hc
    refine ⟨(u:ZMod k)*↑z⁻¹,(v:ZMod k)*↑z⁻¹,?_⟩
    have E : (u:ZMod k)^2=82*(v:ZMod k)^2+31*(d:ZMod k)^2 := by
      have H := congrArg (fun n : ℕ ↦ (n:ZMod k)) hu
      simpa only [Nat.cast_add,Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_zero,
        add_zero] using H
    rw [← hz] at E
    have U := congrArg (fun v : ZMod k ↦ v^2) z.mul_inv
    change ((z:ZMod k)*↑z⁻¹)^2=1^2 at U
    linear_combination (↑z⁻¹ : ZMod k)^2 * E + 31*U
  obtain ⟨k,t,h,e⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm.ne' 3 (by decide)
  subst m
  obtain ⟨u,v,hu⟩ := lift (3^k) 11 149 15 (by decide) ((by decide : Nat.Coprime 11 3).pow_right k)
  obtain ⟨s,t',hs⟩ := lift t 3 101 11 (by decide) (Nat.prime_three.coprime_iff_not_dvd.mpr h)
  let f := ZMod.chineseRemainder ((Nat.prime_three.coprime_iff_not_dvd.mpr h).pow_left k)
  refine ⟨f.symm (u,s), f.symm (v,t'), f.injective ?_⟩
  simp only [map_sub,map_pow,map_mul,map_ofNat,RingEquiv.apply_symm_apply]; exact Prod.ext hu hs

/-- **$x^2-82y^2=31$ is solvable over $\mathbb Q$ and modulo every positive integer, but not over
$\mathbb Z$.**
The equation $x^2-82y^2=31$ has the rational points $(101/3,11/3)$ and $(149/11,15/11)$.
It has solutions modulo every positive integer, but it has no solution over the integers.

Source: Brian Conrad, Math 154, *Generalized Pell equation*, Example 3.2, p. 4,
<https://math.stanford.edu/~conrad/154Page/handouts/genpell.pdf>. -/
public theorem pell_eighty_two_norm_thirty_one_locally_solvable_not_integral :
    (101/3 : ℚ)^2-82*(11/3)^2=31 ∧ (149/11 : ℚ)^2-82*(15/11)^2=31 ∧
    (∀ m : ℕ, 0 < m → ∃ x y : ZMod m, x^2-82*y^2=31) ∧
    ∀ x y : ℤ, x^2-82*y^2≠31 := by
  refine ⟨by norm_num,by norm_num,modular,fun x y h ↦ noPoint x.natAbs y.natAbs ?_⟩
  simpa [Int.natCast_natAbs,sq_abs] using h

end MathlibExt.NumberTheory
