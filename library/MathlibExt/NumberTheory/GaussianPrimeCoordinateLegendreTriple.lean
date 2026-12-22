/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-! # Quadratic characters of Gaussian prime coordinates -/

namespace MetaMathlibExt

private lemma same {r s : ℤ} {n : ℕ} (h : (n : ℤ) ∣ s - r) : jacobiSym r n = jacobiSym s n :=
  jacobiSym.mod_left' (Int.modEq_iff_dvd.mpr h).eq

/-- **Three residue symbols of the positive coordinates of a Gaussian prime.**
For an odd prime $p=a^2+b^2$ with natural numbers $a,b>0$ and $a$ odd, the Legendre symbol of
$a$ modulo $p$ is one, the symbol of $b$ equals that of two, and the symbol of $a+b$ equals the
Jacobi symbol of two modulo $a+b$.

Source: F. Lemmermeyer, [*Algebraic Number Theory*, Fall 2005](http://www.fen.bilkent.edu.tr/~franz/ant/ant1-6.pdf),
§2.4, Proposition 2.26, p. 23. This is the case of that proposition with both coordinates
positive. -/
public theorem gaussian_prime_coordinate_legendre_triple (p a b : ℕ) [hp : Fact p.Prime]
    (ho : Odd p) (ha : 0 < a) (hb : 0 < b) (oa : Odd a) (e : p = a ^ 2 + b ^ 2) :
    legendreSym p a = 1 ∧ legendreSym p b = legendreSym p 2 ∧
      legendreSym p (a + b) = jacobiSym 2 (a + b) := by
  have eb : Even b := by
    rcases Nat.even_or_odd b with h | h; · exact h
    have H := (oa.pow (n:=2)).add_odd (h.pow (n:=2))
    exact ((Nat.not_even_iff_odd.mpr ho) (e ▸ H)).elim
  have four : p % 4 = 1 := by
    obtain ⟨i,hi⟩ := oa; obtain ⟨j,hj⟩ := eb
    have E : p = 1 + (i*i+i+j*j)*4 := by rw [e,hi,hj]; ring
    omega
  have cp : a.Coprime b := by
    apply Nat.coprime_of_dvd'; intro q hq qa qb
    have qp : q ∣ p := e ▸ dvd_add (dvd_pow qa (by decide : 2≠0)) (dvd_pow qb (by decide : 2≠0))
    have he := (hp.out.eq_one_or_self_of_dvd q qp).resolve_left hq.ne_one
    have := Nat.le_of_dvd ha qa; nlinarith [Nat.one_le_iff_ne_zero.mpr hb.ne']
  have ltp : a+b < p := by
    have b2 : 2 ≤ b := by obtain ⟨z,hz⟩ := eb; omega
    nlinarith [Nat.mul_self_le_mul_self (show 1≤a by omega), Nat.mul_self_le_mul_self b2,
      Nat.sub_add_cancel ha, Nat.sub_add_cancel b2, Nat.zero_le ((a-1)*(a-1))]
  have sumcp : (a+b).Coprime p := (hp.out.coprime_iff_not_dvd.mpr fun H ↦
    ltp.not_ge (Nat.le_of_dvd (by omega) H)).symm
  have apb : Odd (a+b) := oa.add_even eb
  have ep : (p:ℤ) = (a:ℤ)^2+(b:ℤ)^2 := by exact_mod_cast e
  simp only [jacobiSym.legendreSym.to_jacobiSym]
  have A : jacobiSym a p = 1 := by
    rw [jacobiSym.quadratic_reciprocity_one_mod_four' oa four]
    calc _ = jacobiSym ((b:ℤ)^2) a := same ⟨-(a:ℤ),by rw [ep]; ring⟩
         _ = 1 := jacobiSym.sq_one' (by simpa using cp.symm.gcd_eq_one)
  have W : jacobiSym (((a:ℤ)+b)^2) p = 1 := jacobiSym.sq_one' (by
    rw [← Nat.cast_add, Int.gcd_natCast_natCast]; exact sumcp.gcd_eq_one)
  have W' : jacobiSym (2*(a:ℤ)*b) p = 1 := by
    rw [← W]; apply same; exact ⟨1,by rw [ep]; ring⟩
  rw [jacobiSym.mul_left,jacobiSym.mul_left,A,mul_one] at W'
  have two : jacobiSym 2 p ^ 2 = 1 := jacobiSym.sq_one (by
    change Nat.gcd 2 p = 1; exact (Nat.prime_two.coprime_iff_not_dvd.mpr ho.not_two_dvd_nat))
  refine ⟨A,?_,?_⟩
  · linear_combination (norm := ring) jacobiSym 2 p * W' - jacobiSym b p * two
  · rw [← Nat.cast_add,jacobiSym.quadratic_reciprocity_one_mod_four' apb four]
    calc _ = jacobiSym (2*(b:ℤ)^2) (a+b) := same ⟨(b:ℤ)-a,by push_cast; rw [ep]; ring⟩
         _ = _ := by
           rw [jacobiSym.mul_left,jacobiSym.sq_one' (by
             exact_mod_cast (Nat.coprime_add_self_left.mpr cp).symm.gcd_eq_one),mul_one]

end MetaMathlibExt
