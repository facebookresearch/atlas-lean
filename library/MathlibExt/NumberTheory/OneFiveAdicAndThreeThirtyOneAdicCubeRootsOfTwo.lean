/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.Tactic

/-! # A cube with one local root at five and three at thirty-one -/

namespace MetaMathlibExt
open PadicInt Polynomial
local instance cubeRootsTwoFivePrime : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance cubeRootsTwoThirtyOnePrime : Fact (Nat.Prime 31) := ⟨by decide⟩
private lemma small {p : ℕ} [Fact p.Prime] (x : ℤ_[p]) : ‖x‖<1 ↔ toZMod x=0 := by
  rw [norm_lt_one_iff_dvd,← Ideal.mem_span_singleton,← maximalIdeal_eq_span_p,← ker_toZMod]; rfl
private lemma root {p : ℕ} [Fact p.Prime] (R c : ℕ) (H : (R : ZMod p) ^ 3 = c)
    (D : (3 : ZMod p) * R ^ 2 ≠ 0) : ∃! a : ℤ_[p], a^3=c ∧ toZMod a=R := by
  let f : ℤ[X] := X^3-C (c:ℤ)
  have E (x : ℤ_[p]) : aeval x f=x^3-c := by simp [f]
  have der (x : ℤ_[p]) : aeval x f.derivative=3*x^2 := by simp [f,map_ofNat]
  have N : ‖(3:ℤ_[p])*(R:ℤ_[p])^2‖=1 := le_antisymm (norm_le_one _) (le_of_not_gt fun h ↦
    D (by simpa only [map_mul,map_pow,map_natCast,map_ofNat] using (small _).mp h))
  have L : ‖(R:ℤ_[p])^3-c‖<1 := (small _).mpr (by simpa using sub_eq_zero.mpr H)
  obtain ⟨a,A,B,_,U⟩ := hensels_lemma (F:=f) (a:=(R:ℤ_[p])) (by rwa [E,der,N,one_pow])
  rw [E,sub_eq_zero] at A; rw [der,N,small,map_sub,map_natCast,sub_eq_zero] at B
  refine ⟨a,⟨A,B⟩,?_⟩; rintro b ⟨hb,h⟩; apply U
  · rw [E,hb,sub_self]
  · rw [der,N,small,map_sub,map_natCast,h,sub_self]
private lemma digits {p : ℕ} [Fact p.Prime] (r n : ℕ) (a : ℤ_[p]) (e : a ^ 3 = 2)
    (h : toZMod a = r) (non : (3 : ZMod p) * r ^ 2 ≠ 0)
    (z : (r : ZMod (p ^ n)) ^ 3 = 2) : toZModPow n a=r := by
  have U : IsUnit (a^2+a*r+(r:ℤ_[p])^2) := by
    apply PadicInt.isUnit_iff.mpr; apply le_antisymm (norm_le_one _); apply le_of_not_gt
    intro S; apply non; have s := (small _).mp S
    simp only [map_add,map_mul,map_pow,map_natCast,h] at s
    linear_combination s
  have P := U.map (toZModPow n); simp only [map_add,map_pow,map_natCast,map_mul] at P
  have A := congrArg (toZModPow n) e; rw [map_pow,map_ofNat] at A
  apply sub_eq_zero.mp; apply P.mul_left_inj.mp; rw [zero_mul]; linear_combination A-z

/-- **Two has one five-adic cube root and three thirty-one-adic cube roots.**
The last three form a cycle under multiplication by the cube root of unity above 25.

Source: K. Conrad, [*Hensel’s lemma*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/hensel.pdf),
Example 2.5, p. 3. The final extra digit in each branch, the fact that the five-adic cube root is
the only one, and the cycle are derived here. -/
public theorem one_five_adic_and_three_thirty_one_adic_cube_roots_of_two :
    letI : Fact (Nat.Prime 5) := ⟨by decide⟩
    letI : Fact (Nat.Prime 31) := ⟨by decide⟩
    (∃ a : ℤ_[5], (∀ x : ℤ_[5], x^3=2 ↔ x=a) ∧ toZMod a=3 ∧
      toZModPow 4 a=303 ∧ toZModPow 5 a=2178) ∧
    ∃ a b c w : ℤ_[31], (∀ x : ℤ_[31], x^3=2 ↔ x=a ∨ x=b ∨ x=c) ∧
      toZMod a=4 ∧ toZMod b=7 ∧ toZMod c=20 ∧
      toZModPow 3 a=4127 ∧ toZModPow 3 b=28279 ∧ toZModPow 3 c=27176 ∧
      toZModPow 4 a=242455 ∧ toZModPow 4 b=355980 ∧ toZModPow 4 c=325086 ∧
      (∀ u : ℤ_[31], u^3=1 ∧ toZMod u=25 ↔ u=w) ∧ w*a=b ∧ w*b=c ∧ w*c=a := by
  constructor
  · obtain ⟨a,⟨A,B⟩,U⟩ := root (p:=5) 3 2 (by decide) (by decide)
    refine ⟨a,?_,B,?_,?_⟩
    · intro x; constructor
      · intro X; have Z := congrArg toZMod X; rw [map_pow,map_ofNat] at Z
        exact U x ⟨X,(by decide : ∀ y : ZMod 5, y^3=2 → y=3) _ Z⟩
      · rintro rfl; exact A
    · exact digits 303 4 a A (B.trans (by decide))
        (by decide) (by decide)
    · exact digits 2178 5 a A (B.trans (by decide))
        (by decide) (by decide)
  · obtain ⟨a,⟨A,R⟩,ua⟩ := root (p:=31) 4 2 (by decide) (by decide)
    obtain ⟨b,⟨B,S⟩,ub⟩ := root (p:=31) 7 2 (by decide) (by decide)
    obtain ⟨c,⟨C,T⟩,uc⟩ := root (p:=31) 20 2 (by decide) (by decide)
    obtain ⟨w,⟨W,V⟩,uw⟩ := root (p:=31) 25 1 (by decide) (by decide)
    refine ⟨a,b,c,w,?_,R,S,T,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · intro x; constructor
      · intro X; have Z := congrArg toZMod X; rw [map_pow,map_ofNat] at Z
        rcases (by decide : ∀ y : ZMod 31, y^3=2 → y=4 ∨ y=7 ∨ y=20) _ Z with r|r|r
        · exact Or.inl (ua x ⟨X,r⟩)
        · exact Or.inr (Or.inl (ub x ⟨X,r⟩))
        · exact Or.inr (Or.inr (uc x ⟨X,r⟩))
      · rintro (rfl|rfl|rfl) <;> assumption
    · exact digits 4127 3 a A R (by decide +kernel) (by decide +kernel)
    · exact digits 28279 3 b B S (by decide +kernel) (by decide +kernel)
    · exact digits 27176 3 c C T (by decide +kernel) (by decide +kernel)
    · exact digits 242455 4 a A R (by decide +kernel) (by decide +kernel)
    · exact digits 355980 4 b B S (by decide +kernel) (by decide +kernel)
    · exact digits 325086 4 c C T (by decide +kernel) (by decide +kernel)
    · intro u; constructor
      · exact uw u
      · rintro rfl; exact ⟨W,V⟩
    · apply ub; exact ⟨by rw [mul_pow,W,A,Nat.cast_one,one_mul],by rw [map_mul,V,R]; decide⟩
    · apply uc; exact ⟨by rw [mul_pow,W,B,Nat.cast_one,one_mul],by rw [map_mul,V,S]; decide⟩
    · apply ua; exact ⟨by rw [mul_pow,W,C,Nat.cast_one,one_mul],by rw [map_mul,V,T]; decide⟩

end MetaMathlibExt
