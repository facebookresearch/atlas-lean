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

/-! # Two three-adic lifts of a double root of a quartic -/

namespace MetaMathlibExt
open Polynomial PadicInt

private abbrev f {R : Type*} [Ring R] (x : R) := x^4-7*x^3+2*x^2+2*x+1
private abbrev df {R : Type*} [Ring R] (x : R) := 4*x^3-21*x^2+4*x+2

private lemma window (x a : ℤ_[3]) : toZModPow 2 x=toZModPow 2 a ↔ ‖x-a‖ < 1/3 := by
  rw [← sub_eq_zero,← map_sub,← RingHom.mem_ker,ker_toZModPow,← norm_le_pow_iff_mem_span_pow]
  have H := norm_le_pow_iff_norm_lt_pow_add_one (x-a) (-2)
  norm_num at H ⊢; exact H

/-- **A double residue root splits into exactly two three-adic roots.**
The polynomial $f(X)=X^4-7X^3+2X^2+2X+1$ has exactly two roots in $\mathbb Z_3$.
One reduces to 2 modulo 9 and the other to 5 modulo 9, so both lift 2 modulo 3.

Source: K. Conrad, [*Hensel’s lemma*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/hensel.pdf),
Example 4.2, p. 7. The exclusion of the remaining branch by reduction modulo 27 is derived here. -/
public theorem three_adic_double_residue_quartic_two_lifts :
    let F (x : ℤ_[3]) := x ^ 4 - 7 * x ^ 3 + 2 * x ^ 2 + 2 * x + 1
    ∃ a b : ℤ_[3], a ≠ b ∧ toZModPow 2 a = 2 ∧ toZModPow 2 b = 5 ∧
      ∀ x, F x = 0 ↔ x = a ∨ x = b := by
  let P : ℤ[X] := X^4-7*X^3+2*X^2+2*X+1
  have E (x : ℤ_[3]) : P.aeval x=f x := by simp [P,f,map_ofNat]
  have D (x : ℤ_[3]) : P.derivative.aeval x=df x := by simp [P,df,map_ofNat]; ring
  have three : ‖(3:ℤ_[3])‖=1/3 := by simpa using PadicInt.norm_p (p:=3)
  have U (n : ℕ) (h : Nat.Coprime 3 n) : ‖(n:ℤ_[3])‖=1 := norm_natCast_eq_one_iff.mpr h
  have sol (a : ℤ_[3]) (F : ‖f a‖=1/27) (G : ‖df a‖=1/3) :
      ∃ z, f z=0 ∧ toZModPow 2 z=toZModPow 2 a ∧
        ∀ y, f y=0 → toZModPow 2 y=toZModPow 2 a → y=z := by
    obtain ⟨z,Z,L,_,un⟩ := hensels_lemma (F:=P) (a:=a) (by rw [E,D,F,G]; norm_num)
    refine ⟨z,(E _ ▸ Z), (window ..).mpr (by rwa [D,G] at L),?_⟩
    intro y Y M; exact un y (by rwa [E]) (by rw [D,G]; exact (window ..).mp M)
  have u14 : ‖(14:ℤ_[3])‖=1 := U 14 (by decide)
  have u7 : ‖(7:ℤ_[3])‖=1 := U 7 (by decide)
  have A := sol 2
    (by rw [show f (2:ℤ_[3])= -(3^3) by norm_num [f],norm_neg,norm_pow,three]; norm_num)
    (by rw [show df (2:ℤ_[3])= -(3*14) by norm_num [df],norm_neg,norm_mul,three,u14]; ring)
  have B := sol 5
    (by rw [show f (5:ℤ_[3])= -(3^3*7) by norm_num [f],norm_neg,norm_mul,
      norm_pow,three,u7]; norm_num)
    (by rw [show df (5:ℤ_[3])= -(3*1) by norm_num [df],norm_neg,norm_mul,three,norm_one]; ring)
  obtain ⟨a,ha,ma,ua⟩ := A; obtain ⟨b,hb,mb,ub⟩ := B
  norm_num only [map_ofNat] at ma mb ua ub
  refine ⟨a,b,fun H ↦ (by decide : (2 : ZMod 9) ≠ 5) (ma ▸ (H ▸ mb)),ma,mb,?_⟩
  intro x; constructor
  · intro H
    change f x=0 at H
    have J := congrArg (toZModPow (p:=3) 3) H
    simp only [f,map_add,map_sub,map_pow,map_mul,map_ofNat,map_one,map_zero] at J
    have M := (show ∀ z : ZMod 27, f z=0 → (z.cast:ZMod 9)=2 ∨ (z.cast:ZMod 9)=5 by decide +kernel)
      (toZModPow 3 x) J
    rw [cast_toZModPow 2 3 (by decide) x] at M
    exact M.elim (fun l ↦ Or.inl (ua x H l)) (fun l ↦ Or.inr (ub x H l))
  · rintro (rfl|rfl) <;> assumption

end MetaMathlibExt
