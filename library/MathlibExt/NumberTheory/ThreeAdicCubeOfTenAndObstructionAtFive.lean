/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Singular cubic roots over the three-adic field -/

namespace MetaMathlibExt
open Polynomial PadicInt

/-- **Ten has exactly one three-adic cube root and five has none.**
The cube root of $10$ lies above $4$ modulo $9$. Modulo $81$ there are three solutions,
$13,40,67$, but only the first residue class lifts to a solution modulo $243$.

Source: K. Conrad, [*Hensel’s lemma*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/hensel.pdf),
Examples 4.3 and 5.5, pp. 7 and 12. Global uniqueness and the mod-$243$ check are derived here. -/
public theorem three_adic_cube_of_ten_and_obstruction_at_five :
    (∃ a : ℤ_[3], a^3=10 ∧ toZModPow 2 a=4 ∧ toZModPow 4 a=13 ∧
      ∀ x : ℚ_[3], x^3=10 ↔ x=(a:ℚ_[3])) ∧ (¬∃ x : ℚ_[3], x^3=5) ∧
    (∀ u : ZMod 81, u^3=10 ↔ u=13 ∨ u=40 ∨ u=67) ∧
    (∀ u : ZMod 243, u^3=10 → (u.cast:ZMod 81)=13) := by
  let f : ℤ[X] := X^3-10
  have E (x : ℤ_[3]) : f.aeval x=x^3-10 := by simp [f,map_ofNat]
  have D : f.derivative.aeval (4:ℤ_[3])=3*4^2 := by norm_num [f,map_ofNat]
  have N : ‖(3:ℤ_[3])‖=1/3 := by simpa using norm_p (p:=3)
  have d : ‖f.derivative.aeval (4:ℤ_[3])‖=1/3 := by
    rw [D,norm_mul,norm_pow,N,show ‖(4:ℤ_[3])‖=1 from norm_natCast_eq_one_iff.mpr (by decide)]; ring
  obtain ⟨a,ha,_,_,uniq⟩ := hensels_lemma (F:=f) (a:=4) (by
    rw [E,show (4:ℤ_[3])^3-10=3^3*2 by norm_num,norm_mul,norm_pow,N,d,
      show ‖(2:ℤ_[3])‖=1 from norm_natCast_eq_one_iff.mpr (by decide)]; norm_num)
  rw [E,sub_eq_zero] at ha
  have lift (x : ℤ_[3]) (h : x^3=10) : toZModPow 2 x=4 ∧ toZModPow 4 x=13 := by
    have q := congrArg (toZModPow (p:=3) 5) h; rw [map_pow,map_ofNat] at q
    have t := (by decide +kernel : ∀ u : ZMod 243, u^3=10 →
      (u.cast:ZMod 9)=4 ∧ (u.cast:ZMod 81)=13) _ q
    rwa [cast_toZModPow 2 5 (by decide),cast_toZModPow 4 5 (by decide)] at t
  have integral (x : ℚ_[3]) (n : ℕ) (h : x^3=n) : ‖x‖≤1 := by
    have J := congrArg norm h; rw [norm_pow] at J
    have I : ‖(n:ℚ_[3])‖≤1 := by exact_mod_cast Padic.norm_int_le_one (p:=3) (n:ℤ)
    by_contra! K
    have B : (1:ℝ)<‖x‖^3 := one_lt_pow₀ K (by decide)
    linarith
  refine ⟨⟨a,ha,(lift a ha).1,(lift a ha).2,?_⟩,?_,by decide +kernel,by decide +kernel⟩
  · intro x; constructor
    · intro h; let z : ℤ_[3] := ⟨x,integral x 10 h⟩
      have Z : z^3=10 := by apply Subtype.ext; exact h
      have L := (lift z Z).1
      have T : toZModPow 2 (z-4)=0 := by rw [map_sub,map_ofNat,L,sub_self]
      change z-4∈RingHom.ker (toZModPow 2) at T; rw [ker_toZModPow] at T
      have J := (norm_le_pow_iff_mem_span_pow _ 2).mpr T
      have K := (norm_le_pow_iff_norm_lt_pow_add_one (z-4) (-2)).mp J
      have eq := uniq z (by rw [E,Z,sub_self]) (by rw [d]; norm_num at K; exact K)
      exact congrArg Subtype.val eq
    · rintro rfl; exact_mod_cast congrArg Subtype.val ha
  · rintro ⟨x,h⟩; let z : ℤ_[3] := ⟨x,integral x 5 h⟩
    have Z : z^3=5 := by apply Subtype.ext; exact h
    have L := congrArg (toZModPow (p:=3) 2) Z; rw [map_pow,map_ofNat] at L
    exact (by decide : ∀ u : ZMod 9, u^3≠5) _ L

end MetaMathlibExt
