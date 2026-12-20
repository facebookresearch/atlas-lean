/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Characterize all prime reductions admitting a seventh real cyclotomic root

## References

* P. Garrett, [*Algebraic Number Theory exercises/discussion 01*](https://www-users.cse.umn.edu/~garrett/m/number_theory/exercises/noth-disc-09-14-2011.pdf), exercise 01.3 and discussion, p. 1.
-/

namespace Polynomial

private abbrev trC {K : Type*} [Field K] (x : K) := x^3+x^2-2*x-1
private abbrev phi {K : Type*} [Field K] (z : K) := z^6+z^5+z^4+z^3+z^2+z+1

private lemma trace_relation {K : Type*} [Field K] {z : K} (hz : z ≠ 0) :
    trC (z+z⁻¹)*z^3 = phi z := by unfold trC phi; field_simp; ring

private lemma seven_order {p : ℕ} [hp : Fact p.Prime] {K : Type*} [Field K] [CharP K p]
    (h : p ≠ 7) {z : K} (hz : phi z = 0) : orderOf z = 7 := by
  have h7 : (7 : K) ≠ 0 := by
    intro H; have hd := (CharP.cast_eq_zero_iff K p 7).mp H
    exact h ((Nat.prime_dvd_prime_iff_eq hp.out (by decide)).mp hd)
  have ne : z ≠ 1 := by intro e; apply h7; rw [e] at hz; norm_num [phi] at hz; exact hz
  have z7 : z^7 = 1 := by unfold phi at hz; linear_combination (z-1)*hz
  exact ((Nat.dvd_prime (by decide : Nat.Prime 7)).mp (orderOf_dvd_of_pow_eq_one z7)).resolve_left
    (fun e ↦ ne (orderOf_eq_one_iff.mp e))

private lemma pth_trace {K : Type*} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]
    (z : K) : (z+z⁻¹)^p = z^p + (z^p)⁻¹ := by rw [add_pow_char,inv_pow]

/-- **The real seventh cyclotomic cubic modulo a prime.** The polynomial
$x^3+x^2-2x-1$ has a root modulo $p$ precisely for $p=7$ or $p\equiv\pm1\pmod7$.
At $p=7$ its only root is $2$, with multiplicity three.

Source: P. Garrett, [*Algebraic Number Theory exercises/discussion 01*](https://www-users.cse.umn.edu/~garrett/m/number_theory/exercises/noth-disc-09-14-2011.pdf), exercise 01.3 and discussion, p. 1. The ramified case $p=7$ is derived here separately. -/
public theorem seventh_real_cubic_root_iff (p : ℕ) [hp : Fact p.Prime] :
    ((∃ x : ZMod p, x^3+x^2-2*x-1=0) ↔ p=7 ∨ p%7=1 ∨ p%7=6) ∧
    ((X : (ZMod 7)[X])^3+X^2-2*X-1 = (X-2)^3) := by
  have hram : ((X : (ZMod 7)[X])^3+X^2-2*X-1) = (X-2)^3 := by
    have ch : (7 : (ZMod 7)[X]) = 0 := CharP.cast_eq_zero _ 7
    linear_combination (X^2-2*X+1)*ch
  refine ⟨?_,hram⟩
  by_cases he : p = 7
  · subst p; exact iff_of_true ⟨2,by norm_num; rfl⟩ (.inl rfl)
  let K := AlgebraicClosure (ZMod p)
  let f := algebraMap (ZMod p) K
  have eqPow (z : K) (o : orderOf z = 7) : z^p = z^(p%7) := by rw [← o,pow_mod_orderOf]
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨z,hz⟩ := IsAlgClosed.exists_root (X^2-C (f x)*X+1 : K[X]) (by
      rw [show (X^2-C (f x)*X+1 : K[X]).degree = 2 by compute_degree!]; decide)
    change eval z _ = 0 at hz
    simp only [eval_add,eval_sub,eval_pow,eval_X,eval_mul,eval_C,eval_one] at hz
    have nz : z ≠ 0 := by intro H; simp [H] at hz
    have tr : f x = z+z⁻¹ := by field_simp; linear_combination -hz
    have tt : trC (f x) = 0 := by
      simpa only [trC,map_sub,map_add,map_mul,map_pow,map_ofNat,map_one,map_zero]
        using congrArg f hx
    rw [tr] at tt
    have hzphi : phi z = 0 := by rw [← trace_relation nz,tt,zero_mul]
    have o := seven_order he hzphi
    have fix : (f x)^p = f x := by rw [← map_pow,ZMod.pow_card]
    rw [tr,pth_trace] at fix
    have nw := pow_ne_zero p nz
    have eq : (z^p-z)*(z^p-z⁻¹) = 0 := by
      field_simp [nz,nw] at fix ⊢; linear_combination fix
    have root := mul_eq_zero.mp eq
    rcases root with e | e
    · have ee : z^p=z^1 := by simpa using sub_eq_zero.mp e
      have ho : IsOfFinOrder z := orderOf_pos_iff.mp (by omega)
      have hm := ho.pow_eq_pow_iff_modEq.mp ee
      rw [o] at hm; exact .inr (.inl hm)
    · have ee : z^(p+1)=1 := by rw [pow_succ,sub_eq_zero.mp e,inv_mul_cancel₀ nz]
      have hd := orderOf_dvd_of_pow_eq_one ee; rw [o] at hd; exact .inr (.inr (by omega))
  · intro hc
    have h := hc.resolve_left he
    obtain ⟨z,hz⟩ := IsAlgClosed.exists_root (X^6+X^5+X^4+X^3+X^2+X+1 : K[X]) (by
      rw [show (X^6+X^5+X^4+X^3+X^2+X+1 : K[X]).degree = 6 by compute_degree!]; decide)
    change eval z _ = 0 at hz
    have hzphi : phi z = 0 := by simpa [phi] using hz
    have nz : z ≠ 0 := by intro H; simp [H,phi] at hzphi
    have o := seven_order he hzphi
    have z7 : z^7=1 := o ▸ pow_orderOf_eq_one z
    have inv : z^6=z⁻¹ := by
      apply (mul_left_inj' nz).mp; rw [← pow_succ,inv_mul_cancel₀ nz]; exact z7
    have fx : (z+z⁻¹)^p = z+z⁻¹ := by
      rw [pth_trace,eqPow z o]; rcases h with h | h <;> simp [h,inv,add_comm]
    have mem := (Subfield.mem_bot_iff_pow_eq_self (F := K) (p := p)).mpr fx
    obtain ⟨a,ha⟩ := (mem_bot_iff_intCast p K).mp mem
    refine ⟨(a : ZMod p), f.injective ?_⟩
    have hh : trC (z+z⁻¹)=0 := (mul_eq_zero.mp ((trace_relation nz).trans hzphi)).resolve_right
      (pow_ne_zero 3 nz)
    simpa only [map_sub,map_pow,map_add,map_mul,map_ofNat,map_intCast,map_one,map_zero,ha]
      using hh

end Polynomial
