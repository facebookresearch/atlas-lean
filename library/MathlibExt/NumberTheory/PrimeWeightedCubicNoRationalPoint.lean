/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Prime.Int
public import Mathlib.Algebra.Field.Rat
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A prime-weighted diagonal cubic without rational projective points

## References

* P. L. Clark, [*Supplementary Lecture Notes on Elliptic Curves*](https://web.archive.org/web/20210107203142id_/http://math.uga.edu/~pete/8430Elliptic_Curves.pdf),
  Example 1.2, p. 4.
-/

namespace MetaMathlibExt
private lemma rotate (p : ℕ) (hp : p.Prime) (x y z : ℤ)
    (h : x ^ 3 + p * y ^ 3 + (p : ℤ) ^ 2 * z ^ 3 = 0) :
    ∃ t : ℤ, x=p*t ∧ y^3+p*z^3+(p:ℤ)^2*t^3=0 := by
  have pi : Prime (p:ℤ) := Int.prime_iff_natAbs_prime.mpr hp
  have hd : (p:ℤ) ∣ x^3 := ⟨-(y^3+p*z^3),by linear_combination h⟩
  obtain ⟨t,ht⟩ := pi.dvd_of_dvd_pow hd; refine ⟨t,ht,?_⟩
  rw [ht] at h; apply (mul_left_cancel₀ pi.ne_zero (b := _) (c := 0)); rw [mul_zero]
  linear_combination h

private lemma integral (p : ℕ) (hp : p.Prime) (m : ℕ) : ∀ x y z : ℤ,
    x.natAbs+y.natAbs+z.natAbs=m → x^3+p*y^3+(p:ℤ)^2*z^3=0 → x=0 ∧ y=0 ∧ z=0 := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro x y z hsize he
    obtain ⟨a,ha,ea⟩ := rotate p hp x y z he
    obtain ⟨b,hb,eb⟩ := rotate p hp y z a ea
    obtain ⟨c,hc,ec⟩ := rotate p hp z a b eb
    subst x; subst y; subst z; simp only [Int.natAbs_mul,Int.natAbs_natCast] at hsize
    let k := a.natAbs+b.natAbs+c.natAbs
    have hpk : p*k=m := by dsimp [k]; simpa only [Nat.mul_add] using hsize
    by_cases hk : k=0
    · have : a=0 ∧ b=0 ∧ c=0 := by dsimp [k] at hk; omega
      simp [this.1,this.2.1,this.2.2]
    · have lt : k<m := by
        rw [← hpk]; simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt (Nat.pos_of_ne_zero hk)
      have H := ih k lt a b c rfl ec
      simp [H.1,H.2.1,H.2.2]

/-- **The prime-weighted diagonal cubic has no rational projective point.**
For a rational prime $p$, the only rational triple $(x,y,z)$ satisfying
$x^3+py^3+p^2z^3=0$ is the zero triple. Hence this homogeneous equation has no point in
the rational projective plane.

Source: P. L. Clark, [*Supplementary Lecture Notes on Elliptic Curves*](https://web.archive.org/web/20210107203142id_/http://math.uga.edu/~pete/8430Elliptic_Curves.pdf),
Example 1.2, p. 4, states and proves the rational obstruction. -/
public theorem prime_weighted_diagonal_cubic_no_rational_point (p : ℕ) (hp : p.Prime)
    (x y z : ℚ) : x^3+p*y^3+(p:ℚ)^2*z^3=0 ↔ x=0 ∧ y=0 ∧ z=0 := by
  constructor
  · intro h
    let D : ℚ := x.den*y.den*z.den
    have hd : D≠0 := by dsimp [D]; positivity
    have clear (a b c : ℚ) : (a.num*(b.den:ℤ)*(c.den:ℤ):ℤ) = a*(a.den*b.den*c.den) := by
      push_cast; have H := Rat.num_div_den a
      have hh := (div_eq_iff (by positivity : (a.den:ℚ)≠0)).mp H
      rw [hh]; ring
    let a : ℤ := x.num*y.den*z.den; let b : ℤ := y.num*x.den*z.den
    let c : ℤ := z.num*x.den*y.den
    have ha : (a:ℚ)=x*D := clear x y z
    have hb : (b:ℚ)=y*D := by dsimp [b,D]; rw [clear y x z]; ring
    have hc : (c:ℚ)=z*D := by dsimp [c,D]; rw [clear z x y]; ring
    have he : a^3+p*b^3+(p:ℤ)^2*c^3=0 := by
      exact_mod_cast (show (a:ℚ)^3+p*(b:ℚ)^3+(p:ℚ)^2*(c:ℚ)^3=0 by
        rw [ha,hb,hc]; linear_combination D^3*h)
    obtain ⟨A,B,C⟩ := integral p hp _ a b c rfl he
    simp [A] at ha; simp [B] at hb; simp [C] at hc; aesop
  · rintro ⟨rfl,rfl,rfl⟩; simp

end MetaMathlibExt
