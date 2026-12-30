/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# The signed degree and moment equations at a quaternion axis

When an order-four section gives four signed characters, evaluation at the identity, the
involution, and the square of the involution class sum yields three moment equations. This
file treats the arithmetic separately from the construction of the characters. In the case
with two negative terms, restriction to the quaternion group supplies two further congruences.
-/

namespace MathlibExt.GroupTheory.SimpleGroupQuaternionSylow

private theorem mod_eight_descent (m : ℕ) (hm : (m : ZMod 8) = 5) (y x : ℕ)
    (h : x ^ 2 = m * y ^ 2) : y = 0 := by
  induction y using Nat.strong_induction_on generalizing x with
  | ind y ih =>
    by_contra hne
    have h8 : (x : ZMod 8) ^ 2 = 5 * (y : ZMod 8) ^ 2 := by
      simpa only [Nat.cast_pow, Nat.cast_mul, hm] using congrArg (Nat.cast (R := ZMod 8)) h
    have hboth := (by decide : ∀ a b : ZMod 8, a ^ 2 = 5 * b ^ 2 →
      a.val % 2 = 0 ∧ b.val % 2 = 0) _ _ h8
    simp only [ZMod.val_natCast] at hboth
    have hx : Even x := Nat.even_iff.mpr (by omega)
    have hy : Even y := Nat.even_iff.mpr (by omega)
    obtain ⟨c, hc⟩ := hx
    obtain ⟨d, hd⟩ := hy
    have he : c ^ 2 = m * d ^ 2 := by rw [hc, hd] at h; nlinarith only [h]
    have hz := ih d (by omega) c he
    omega

/-- **Two negative terms in the quaternion moment equations.** Suppose nonnegative integers
$a,b,c,u,v$ satisfy $a+1=b+c$ and $bc(u+v)^2=a(cu^2+bv^2)$. Assume $b=4j+2u+3$ and
$c=4k+2v+3$ for some nonnegative $j,k$. Then $u=v=0$. The identities are polynomial, so the
assertion does not divide by a possibly zero degree. This arithmetic deduction uses reduction
modulo four and the fact that five modulo eight is not an odd rational square.

Source: [E. C. Dade, *Character Theory Pertaining to Finite Simple Groups*
(§14, signed degrees and class-square moments, pp. 322–323)][dade1971simple]. -/
public theorem quaternion_two_negative_moment (a b c u v j k : ℕ) (ha : a + 1 = b + c)
    (hb : b = 4 * j + 2 * u + 3) (hc : c = 4 * k + 2 * v + 3)
    (hm : b * c * (u + v) ^ 2 = a * (c * u ^ 2 + b * v ^ 2)) : u = 0 ∧ v = 0 := by
  have hcast (n : ℕ) : (a : ZMod n) + 1 = b + c := by
    simpa only [Nat.cast_add, Nat.cast_one] using congrArg (Nat.cast (R := ZMod n)) ha
  have ha4 := hcast 4
  have hb4 : (b : ZMod 4) = 2 * u + 3 := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, show (4 : ZMod 4) = 0 by decide,
      zero_mul, zero_add] using congrArg (Nat.cast (R := ZMod 4)) hb
  have hc4 : (c : ZMod 4) = 2 * v + 3 := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, show (4 : ZMod 4) = 0 by decide,
      zero_mul, zero_add] using congrArg (Nat.cast (R := ZMod 4)) hc
  have hm4 : (b : ZMod 4) * c * ((u : ZMod 4) + v) ^ 2 = a * (c * u ^ 2 + b * v ^ 2) := by
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_add] using congrArg (Nat.cast (R := ZMod 4)) hm
  have hd := (by decide : ∀ a b c u v : ZMod 4, a + 1 = b + c → b = 2 * u + 3 →
    c = 2 * v + 3 → b * c * (u + v) ^ 2 = a * (c * u ^ 2 + b * v ^ 2) → b = 3 ∧ c = 3)
    _ _ _ _ _ ha4 hb4 hc4 hm4
  have hbres := congrArg ZMod.val hd.1
  have hcres := congrArg ZMod.val hd.2
  simp only [ZMod.val_natCast, show (3 : ZMod 4).val = 3 by decide] at hbres hcres
  have h8 : ((a * b * c : ℕ) : ZMod 8) = 5 := by
    have hres := (by decide : ∀ a b c : ZMod 8, a + 1 = b + c → b.val % 4 = 3 →
      c.val % 4 = 3 → a * b * c = 5) (a : ZMod 8) b c (hcast 8)
    push_cast
    apply hres <;> rw [ZMod.val_natCast] <;> omega
  have haZ : (a : ℤ) + 1 = b + c := by exact_mod_cast ha
  have hmZ : (b : ℤ) * c * ((u : ℤ) + v) ^ 2 = a * (c * u ^ 2 + b * v ^ 2) := by
    exact_mod_cast hm
  let z : ℤ := a * (b * (v : ℤ) - c * (u : ℤ))
  have hz : z ^ 2 = (a * b * c : ℕ) * ((u + v : ℕ) : ℤ) ^ 2 := by
    dsimp only [z]
    push_cast
    linear_combination - (a : ℤ) * ((b : ℤ) + c) * hmZ -
      (a : ℤ) * ((b : ℤ) * c) * ((u : ℤ) + v) ^ 2 * haZ
  have hnat : z.natAbs ^ 2 = (a * b * c) * (u + v) ^ 2 := by
    simpa only [Int.natAbs_pow, Int.natAbs_mul, Int.natAbs_natCast] using congrArg Int.natAbs hz
  have hn := mod_eight_descent _ h8 _ _ hnat
  omega

/-- **One negative term in the quaternion moment equations.** Let $a,b$ be positive degrees,
$c=1+a+b$, and $u,v$ nonnegative integers. If $c(bu^2+av^2)=ab(u+v)^2$, then $u=v=0$. The
extra one in the degree sum is essential: subtracting gives a sum of nonnegative terms including
$bu^2+av^2$ itself.

Source: [E. C. Dade, *Character Theory Pertaining to Finite Simple Groups*
(§14, signed degrees and class-square moments, pp. 322–323)][dade1971simple]. -/
public theorem quaternion_one_negative_moment (a b c u v : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hc : c = 1 + a + b) (hm : c * (b * u ^ 2 + a * v ^ 2) = a * b * (u + v) ^ 2) :
    u = 0 ∧ v = 0 := by
  subst c
  have h : (1 + (a : ℤ) + b) * (b * (u : ℤ) ^ 2 + a * (v : ℤ) ^ 2) =
      a * b * ((u : ℤ) + v) ^ 2 := by exact_mod_cast hm
  have hz : ((b : ℤ) * u - a * v) ^ 2 + b * (u : ℤ) ^ 2 + a * (v : ℤ) ^ 2 = 0 := by
    linear_combination h
  have hzero : b * u ^ 2 + a * v ^ 2 = 0 := by
    apply Int.natCast_inj.mp
    push_cast
    nlinarith only [hz, sq_nonneg ((b : ℤ) * u - a * v),
      mul_nonneg (Int.natCast_nonneg b) (sq_nonneg (u : ℤ)),
      mul_nonneg (Int.natCast_nonneg a) (sq_nonneg (v : ℤ))]
  simpa [ha.ne', hb.ne'] using hzero

end MathlibExt.GroupTheory.SimpleGroupQuaternionSylow
