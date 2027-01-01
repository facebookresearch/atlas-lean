/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Pell
public import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Linarith
import MathlibExt.NumberTheory.PellTwicePrimeFactorSplit

/-!
# Negative Pell at twice a prime congruent to five modulo eight

## References

* F. Lemmermeyer, [*Algebraic Number Theory*, Homework 3 solutions](http://www.fen.bilkent.edu.tr/~franz/ant/hw03a.pdf),
  Fall 2005, problem 1, p. 1.
-/

namespace MetaMathlibExt

/-- **Solvability of negative Pell for twice a prime congruent to five modulo eight.**
For every rational prime $p\equiv5\pmod8$, the equation $x^2-2py^2=-1$ has an integer solution.

Source: F. Lemmermeyer, [*Algebraic Number Theory*, Homework 3 solutions](http://www.fen.bilkent.edu.tr/~franz/ant/hw03a.pdf),
problem 1, p. 1, proves integral solvability for these primes. -/
public theorem negative_pell_twice_prime_five_mod_eight {p : ℕ} (hp : p.Prime) (hm : p % 8 = 5) :
    ∃ x y : ℤ, x^2-2*p*y^2= -1 := by
  have hp0 := hp.pos
  have hp8 : (p:ZMod 8)=5 := ZMod.val_injective 8 (by rw [ZMod.val_natCast,hm]; decide)
  have hp4 : (p:ZMod 4)=1 := ZMod.val_injective 4 (by rw [ZMod.val_natCast]; change p%4=1; omega)
  let D : ℤ := 2*p
  have nd : ¬IsSquare D := by
    rintro ⟨z,hz⟩; have h := congrArg (fun n : ℤ ↦ (n:ZMod 4)) hz
    dsimp [D] at h; push_cast at h; rw [hp4,mul_one] at h
    exact (show ∀ v : ZMod 4, 2≠v*v by decide) z h
  obtain ⟨u,ht,hy,hmin⟩ := Pell.IsFundamental.exists_of_not_isSquare
    (show 0<D by dsimp [D]; positivity) nd
  let t := u.x.toNat; let y := u.y.toNat
  have ht' : (t:ℤ)=u.x := Int.toNat_of_nonneg (by omega)
  have hy' : (y:ℤ)=u.y := Int.toNat_of_nonneg hy.le
  have he : t^2=1+2*p*y^2 := by
    have h := u.prop; change u.x^2-2*p*u.y^2=1 at h
    exact_mod_cast (show (t:ℤ)^2=1+2*(p:ℤ)*(y:ℤ)^2 by rw [ht',hy']; linarith)
  have h := congrArg (fun n : ℕ ↦ (n:ZMod 4)) he; push_cast at h; rw [hp4,mul_one] at h
  have H := (show ∀ v w : ZMod 4, v^2=1+2*w^2 → v.val%2=1 ∧ w.val%2=0 by decide) t y h
  simp only [ZMod.val_natCast] at H
  let m := t/2; let k := y/2
  have ht2 : t=2*m+1 := by dsimp [m]; omega
  have hy2 : y=2*k := by dsimp [k]; omega
  have hh : m*(m+1)=2*p*k^2 := by rw [ht2,hy2] at he; nlinarith
  obtain ⟨r,s,H|H|H|H⟩ := factor_split hp
    (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right m)) hh
  · refine ⟨r,s,?_⟩; obtain ⟨h₁,h₂⟩ := H; exact_mod_cast (show (r:ℤ)^2-2*p*(s:ℤ)^2= -1 by
      have A : (m:ℤ)=(r:ℤ)^2 := by exact_mod_cast h₁
      have B : (m:ℤ)+1=2*p*(s:ℤ)^2 := by exact_mod_cast h₂
      linarith)
  · have hh : p*s^2=2*r^2+1 := by omega
    have h := congrArg (fun n : ℕ ↦ (n:ZMod 8)) hh; push_cast at h; rw [hp8] at h
    exact False.elim ((show ∀ v w : ZMod 8, 5*w^2≠2*v^2+1 by decide) r s h)
  · have hh : 2*s^2=p*r^2+1 := by omega
    have h := congrArg (fun n : ℕ ↦ (n:ZMod 8)) hh; push_cast at h; rw [hp8] at h
    exact False.elim ((show ∀ v w : ZMod 8, 2*w^2≠5*v^2+1 by decide) r s h)
  · obtain ⟨h₁,h₂⟩ := H; have hS : (s:ℤ)^2-D*(r:ℤ)^2=1 := by
      dsimp [D]; have h : s^2=1+2*p*r^2 := by omega
      have H : (s:ℤ)^2=1+2*p*(r:ℤ)^2 := by exact_mod_cast h
      linarith
    have hs : 1<(s:ℤ) := by
      by_contra! h; have h01 : s=1 ∨ s=0 := by omega
      rcases h01 with rfl|rfl <;> norm_num at h₂; omega
    have hsmall := hmin (b := Pell.Solution₁.mk s r hS) (by exact hs)
    change u.x≤(s:ℤ) at hsmall
    have Hs : s≤s^2 := Nat.le_self_pow (by decide) s
    omega

end MetaMathlibExt
