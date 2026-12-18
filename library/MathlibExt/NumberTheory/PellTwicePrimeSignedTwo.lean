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
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The solvable sign of two in a family of Pell equations

## References

* F. Lemmermeyer, [*Algebraic Number Theory*, Midterm I solutions](http://www.fen.bilkent.edu.tr/~franz/ant/m1a.pdf),
  Fall 2005, problem 3, pp. 1–2.
-/

namespace MetaMathlibExt
private lemma factor_split {p A B k : ℕ} (hp : p.Prime) (hc : A.Coprime B)
    (hh : A * B = 2 * p * k ^ 2) : ∃ r s : ℕ,
    (A=r^2 ∧ B=2*p*s^2) ∨ (A=2*r^2 ∧ B=p*s^2) ∨
    (A=p*r^2 ∧ B=2*s^2) ∨ (A=2*p*r^2 ∧ B=s^2) := by
  obtain ⟨d,e,hd,he,hde⟩ := Nat.dvd_mul.mp (show 2*p ∣ A*B from ⟨_,hh⟩)
  obtain ⟨a,ha⟩ := hd; obtain ⟨b,hb⟩ := he
  have hab : a*b=k^2 := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (by decide : 0 < 2) hp.pos)
    calc 2*p*(a*b) = (d*a)*(e*b) := by rw [← hde]; ring
         _ = _ := by rw [← ha,← hb,hh]
  have hcop : a.Coprime b := Nat.Coprime.of_dvd_left (ha ▸ dvd_mul_left ..)
    (Nat.Coprime.of_dvd_right (hb ▸ dvd_mul_left ..) hc)
  have extSq {a b : ℕ} (H : a.Coprime b) (h : a*b=k^2) : ∃ t : ℕ, a=t^2 := by
    apply exists_eq_pow_of_mul_eq_pow _ h; change IsUnit (Nat.gcd a b); rw [H.gcd_eq_one]; simp
  obtain ⟨r,hr⟩ := extSq hcop hab; obtain ⟨s,hs⟩ := extSq hcop.symm (mul_comm a b ▸ hab)
  rw [hr] at ha; rw [hs] at hb; refine ⟨r,s,?_⟩
  obtain ⟨i,j,hi,hj,hij⟩ := Nat.dvd_mul.mp (show d ∣ 2*p from ⟨e,hde.symm⟩)
  rcases (Nat.dvd_prime Nat.prime_two).mp hi with h|h <;> subst i <;>
    rcases (Nat.dvd_prime hp).mp hj with h|h <;> subst j <;> subst d
  · simp only [one_mul] at hde ha; rw [hde] at hb; exact Or.inl ⟨ha,hb⟩
  · simp only [one_mul] at hde ha
    have E : e=2 := Nat.eq_of_mul_eq_mul_left hp.pos (hde.trans (mul_comm ..))
    exact Or.inr (Or.inr (Or.inl ⟨ha,E ▸ hb⟩))
  · simp only [mul_one] at hde ha
    have E : e=p := Nat.eq_of_mul_eq_mul_left (by decide : 0<2) hde
    exact Or.inr (Or.inl ⟨ha,E ▸ hb⟩)
  · have E : e=1 := Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (by decide : 0<2) hp.pos)
      (by simpa using hde)
    exact Or.inr (Or.inr (Or.inr ⟨ha,by simpa [E] using hb⟩))

private lemma one_sign {p : ℕ} (hp : p.Prime) (hm : p % 4 = 3) :
    (∃ x y : ℤ, x^2-2*p*y^2=2) ∨ ∃ x y : ℤ, x^2-2*p*y^2= -2 := by
  have hp0 := hp.pos
  have hp4 : (p:ZMod 4)=3 := ZMod.val_injective 4 (by rw [ZMod.val_natCast,hm]; decide)
  let D : ℤ := 2*p
  have nd : ¬IsSquare D := by
    rintro ⟨z,hz⟩; have h := congrArg (fun n : ℤ ↦ (n:ZMod 4)) hz
    dsimp [D] at h; push_cast at h; rw [hp4] at h
    exact (show ∀ v : ZMod 4, 2*3≠v*v by decide) z h
  obtain ⟨u,ht,hy,hmin⟩ := Pell.IsFundamental.exists_of_not_isSquare
    (show 0<D by dsimp [D]; positivity) nd
  let t := u.x.toNat; let y := u.y.toNat
  have ht' : (t:ℤ)=u.x := Int.toNat_of_nonneg (by omega)
  have hy' : (y:ℤ)=u.y := Int.toNat_of_nonneg hy.le
  have he : t^2=1+2*p*y^2 := by
    have h := u.prop; change u.x^2-2*p*u.y^2=1 at h
    exact_mod_cast (show (t:ℤ)^2=1+2*(p:ℤ)*(y:ℤ)^2 by rw [ht',hy']; linarith)
  have h := congrArg (fun n : ℕ ↦ (n:ZMod 4)) he; push_cast at h; rw [hp4] at h
  have H := (show ∀ v w : ZMod 4, v^2=1+2*3*w^2 → v.val%2=1 ∧ w.val%2=0 by decide) t y h
  simp only [ZMod.val_natCast] at H
  let m := t/2; let k := y/2
  have ht2 : t=2*m+1 := by dsimp [m]; omega
  have hy2 : y=2*k := by dsimp [k]; omega
  have hh : m*(m+1)=2*p*k^2 := by rw [ht2,hy2] at he; nlinarith
  obtain ⟨r,s,H|H|H|H⟩ := factor_split hp
    (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right m)) hh
  · have hh : r^2+1=2*p*s^2 := by omega
    have he := congrArg (fun z : ℕ ↦ (z:ZMod 8)) hh; push_cast at he
    have H : ∀ a b c : ZMod 8, c.val%4=3 → a^2+1≠2*c*b^2 := by decide +kernel
    exact False.elim (H r s p (by rw [ZMod.val_natCast]; omega) he)
  · right; refine ⟨2*r,s,?_⟩; have hh : 2*r^2+1=p*s^2 := by omega
    have he : 2*(r:ℤ)^2+1=p*(s:ℤ)^2 := by exact_mod_cast hh
    linear_combination 2*he
  · left; refine ⟨2*s,r,?_⟩; have hh : p*r^2+1=2*s^2 := by omega
    have he : p*(r:ℤ)^2+1=2*(s:ℤ)^2 := by exact_mod_cast hh
    linear_combination -2*he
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

/-- **The solvable sign of two in Pell equations for twice a prime three modulo four.**
For a prime $p$ congruent to $3$ modulo $4$, the equation $a^2-2pb^2=2$ has an integral
solution exactly when $p$ is $7$ modulo $8$. With right-hand side $-2$, integral solutions
exist exactly when $p$ is $3$ modulo $8$.

Source: F. Lemmermeyer, [*Algebraic Number Theory*, Midterm I solutions](http://www.fen.bilkent.edu.tr/~franz/ant/m1a.pdf),
problem 3, pp. 1–2, proves that exactly one sign occurs and identifies its residue class. -/
public theorem pell_twice_prime_signed_two {p : ℕ} (hp : p.Prime) (hm : p % 4 = 3) :
    ((∃ a b : ℤ, a^2-2*p*b^2=2) ↔ p%8=7) ∧ ((∃ a b : ℤ, a^2-2*p*b^2= -2) ↔ p%8=3) := by
  have pos (h : ∃ a b : ℤ, a^2-2*p*b^2=2) : p%8=7 := by
    obtain ⟨a,b,h⟩ := h; have H := congrArg (fun z : ℤ ↦ (z:ZMod 16)) h; push_cast at H
    have tab : ∀ u v t : ZMod 16, t.val%4=3 → u^2-2*t*v^2=2 → t.val%8=7 := by decide +kernel
    have E := tab a b p (by rw [ZMod.val_natCast]; omega) H; rw [ZMod.val_natCast] at E; omega
  have neg (h : ∃ a b : ℤ, a^2-2*p*b^2= -2) : p%8=3 := by
    obtain ⟨a,b,h⟩ := h; have H := congrArg (fun z : ℤ ↦ (z:ZMod 16)) h; push_cast at H
    have tab : ∀ u v t : ZMod 16, t.val%4=3 → u^2-2*t*v^2= -2 → t.val%8=3 := by decide +kernel
    have E := tab a b p (by rw [ZMod.val_natCast]; omega) H; rw [ZMod.val_natCast] at E; omega
  rcases one_sign hp hm with h|h
  · exact ⟨⟨pos,fun _ ↦ h⟩,⟨neg,fun hh ↦ False.elim (by have := pos h; omega)⟩⟩
  · exact ⟨⟨pos,fun hh ↦ False.elim (by have := neg h; omega)⟩,⟨neg,fun _ ↦ h⟩⟩

end MetaMathlibExt
