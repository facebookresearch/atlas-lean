/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Rat.Cast.Order
import MathlibExt.NumberTheory.QuadraticForms.LegendreThreeSquare
import MathlibExt.NumberTheory.QuadraticForms.LegendreThreeSquareConverse
import Mathlib.Tactic

/-!
# A unit vector adapted to a given rational triple

Clearing an odd square from the three-square obstruction preserves its residue modulo eight;
a power of four only changes its exponent. An integral representative of the length can
therefore be reflected onto the given rational vector, carrying a coordinate axis with it.
-/

namespace MetaMathlibExt
private lemma obstruct_scale {n : ℕ} (h : ∃ a b : ℕ, n = 4 ^ a * (8 * b + 7)) {d : ℕ} (hd : d ≠ 0) :
    ∃ a b : ℕ, d^2*n = 4 ^ a * (8 * b + 7) := by
  obtain ⟨a,b,rfl⟩ := h
  obtain ⟨k,u,hu,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd hd 2 (by decide)
  have odd : u%2=1 := by omega
  have mod8 : u^2%8=1 := by
    have h₈ := Nat.mod_lt u (by decide : 0<8)
    have h₂ : (u%8)%2=1 := by rwa [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 8)]
    have eq : u^2%8=(u%8)^2%8 := (Nat.pow_mod ..)
    rw [eq]; interval_cases h : u%8 <;> omega
  have m : (u^2*(8*b+7))%8=7 := by rw [Nat.mul_mod]; simp [mod8,Nat.add_mod]
  refine ⟨k+a,u^2*(8*b+7)/8,?_⟩
  have H := Nat.mod_add_div (u^2*(8*b+7)) 8
  rw [m] at H; rw [he,mul_pow,pow_add]
  rw [show ((2:ℕ)^k)^2=4^k by rw [←pow_mul,mul_comm, pow_mul]; norm_num]
  calc _ = 4^k * 4^a * (u^2*(8*b+7)) := by ring
       _ = _ := by congr 1; omega

private lemma intRep (x y z : ℚ) {n : ℕ} (h : x ^ 2 + y ^ 2 + z ^ 2 = n) :
    ∃ a b c : ℤ, (a:ℚ)^2+b^2+c^2=n := by
  have N : ¬∃ e k : ℕ, n=4^e*(8*k+7) := by
    intro bad
    let d := x.den*y.den*z.den
    have dn : d≠0 := mul_ne_zero (mul_ne_zero x.den_ne_zero y.den_ne_zero) z.den_ne_zero
    let A : ℤ := x.num*y.den*z.den
    let B : ℤ := y.num*x.den*z.den
    let C : ℤ := z.num*x.den*y.den
    have ax : (A:ℚ) = d*x := by dsimp [A,d]; push_cast; rw [←Rat.mul_den_eq_num]; ring
    have by' : (B:ℚ) = d*y := by dsimp [B,d]; push_cast; rw [←Rat.mul_den_eq_num]; ring
    have cz : (C:ℚ) = d*z := by dsimp [C,d]; push_cast; rw [←Rat.mul_den_eq_num]; ring
    have Z : A^2+B^2+C^2 = (d:ℤ)^2*n := by
      exact_mod_cast (show (A:ℚ)^2+B^2+C^2 = (d:ℚ)^2*n by rw [ax,by',cz,←h]; ring)
    have R : ∃ a b c : ℕ, a^2+b^2+c^2=d^2*n := by
      refine ⟨A.natAbs,B.natAbs,C.natAbs,?_⟩
      exact_mod_cast (show (A.natAbs:ℤ)^2+(B.natAbs:ℤ)^2+(C.natAbs:ℤ)^2=(d:ℤ)^2*n by
        simpa only [Int.natCast_natAbs,sq_abs] using Z)
    exact Nat.not_exists_four_pow_mul_eight_mul_add_seven_of_exists_three_squares _ R
      (obstruct_scale bad dn)
  obtain ⟨a,b,c,H⟩ := Nat.exists_three_squares_of_not_four_pow_mul_eight_mul_add_seven n N
  exact ⟨a,b,c,by exact_mod_cast H⟩

/-- **A rational triple of integral squared length pairs integrally with a rational unit vector.**
The integral pairing is with the prescribed triple, not merely some point of the same norm.

Source: Pete L. Clark, *Geometry of Numbers with Applications to Number Theory*, §15.8,
Lemma 15.32, p. 96,
<https://web.archive.org/web/20210407160157id_/http://alpha.math.uga.edu/~pete/geometryofnumbers.pdf>.
The reflection proof using the integer three-square theorem is derived here. -/
public theorem integral_three_square_norm_has_rational_unit_vector_with_integral_pairing
    (x y z : ℚ) (hn : ∃ n : ℤ, x ^ 2 + y ^ 2 + z ^ 2 = n) :
    ∃ a b c : ℚ, a ^ 2 + b ^ 2 + c ^ 2 = 1 ∧ ∃ k : ℤ, a*x + b*y + c*z = k := by
  obtain ⟨n,hn⟩ := hn
  have n0 : 0 ≤ n := by exact_mod_cast (show (0:ℚ) ≤ n by rw [←hn]; positivity)
  have H : x^2+y^2+z^2 = n.toNat := by rw [hn]; exact_mod_cast (Int.toNat_of_nonneg n0).symm
  obtain ⟨u,v,w,rep⟩ := intRep x y z H
  let X := x-u; let Y := y-v; let Z := z-w
  let D := X^2+Y^2+Z^2
  by_cases d : D=0
  · have e : X=0 := by dsimp [D] at d; nlinarith [sq_nonneg X,sq_nonneg Y,sq_nonneg Z]
    exact ⟨1,0,0,by norm_num,u,by simpa using sub_eq_zero.mp e⟩
  have dot : 2*(X*x+Y*y+Z*z)=D := by
    dsimp [D,X,Y,Z]; linear_combination H - rep
  refine ⟨1-2*X*X/D,-2*X*Y/D,-2*X*Z/D,?_,u,?_⟩
  · field_simp; dsimp [D]; ring
  · field_simp; linear_combination (norm := (dsimp [X]; ring)) -X*dot

end MetaMathlibExt
