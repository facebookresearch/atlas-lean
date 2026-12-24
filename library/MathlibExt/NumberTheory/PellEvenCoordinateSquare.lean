/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Halving positive Pell solutions at primes congruent to three modulo four

## References

* F. Lemmermeyer, [*Algebraic Number Theory*, first midterm solutions](http://www.fen.bilkent.edu.tr/~franz/ant06/am1a.pdf),
  problem 4, pp. 1–2; the first midterm is identified by the course index.
-/

namespace MetaMathlibExt
private lemma splitSquare {a b k : ℕ} (hc : a.Coprime b) (h : a * b = k ^ 2) :
    ∃ r s : ℕ, a=r^2 ∧ b=s^2 := by
  have H {a b : ℕ} (hh : a.Coprime b) (he : a*b=k^2) : ∃ c : ℕ, a=c^2 := by
    apply exists_eq_pow_of_mul_eq_pow _ he
    change IsUnit (Nat.gcd a b); rw [hh.gcd_eq_one]; exact isUnit_one
  obtain ⟨r,hr⟩ := H hc h; obtain ⟨s,hs⟩ := H hc.symm (mul_comm a b ▸ h)
  exact ⟨r,s,hr,hs⟩

/-- **An even radical coordinate characterizes squares of positive Pell units.**
Let $p$ be a prime congruent to three modulo four. For natural numbers $t$ and $u > 0$ satisfying
$t^2-pu^2=1$ (which forces $t > 0$), the coordinate $u$ is even if and only if there are
positive integers $a,b$
with $a^2-pb^2=1$, $t=a^2+pb^2$, and $u=2ab$. Thus the square root of $t+u\sqrt p$
in this case is itself a positive integral Pell solution.

Source: F. Lemmermeyer, [*Algebraic Number Theory*, first midterm solutions](http://www.fen.bilkent.edu.tr/~franz/ant06/am1a.pdf),
problem 4, pp. 1–2. The converse is derived here from the coordinates of a square. -/
public theorem pell_even_coordinate_square_iff {p t u : ℕ} (hp : p.Prime) (hm : p % 4 = 3)
    (hu : 0 < u) (he : t ^ 2 = 1 + p * u ^ 2) : Even u ↔
      ∃ a b : ℕ, 0<a ∧ 0<b ∧ a^2=1+p*b^2 ∧ t=a^2+p*b^2 ∧ u=2*a*b := by
  constructor
  · rintro ⟨k,hk⟩
    have hpar : Odd t := by
      rcases Nat.even_or_odd t with ⟨j,hj⟩|hj
      · rw [hk,hj] at he; ring_nf at he; omega
      · exact hj
    obtain ⟨m,htm⟩ := hpar
    have hh : m*(m+1)=p*k^2 := by rw [htm,hk] at he; nlinarith
    have hcop : m.Coprime (m+1) := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
    have hd : p ∣ m*(m+1) := ⟨_,hh⟩
    rcases hp.dvd_mul.mp hd with hl|hr
    · obtain ⟨w,hw⟩ := hl
      have hprod : w*(m+1)=k^2 := by
        apply Nat.eq_of_mul_eq_mul_left hp.pos; rw [← mul_assoc,← hw,hh]
      obtain ⟨b,a,hb,ha⟩ := splitSquare (Nat.Coprime.of_dvd_left (hw ▸ dvd_mul_left _ _) hcop) hprod
      have hhalf : k=a*b := Nat.pow_left_injective (by decide : 2 ≠ 0) (by
        change k^2=(a*b)^2; rw [← hprod,hb,ha]; ring)
      have H : m=p*b^2 := hw.trans (congrArg (p*·) hb)
      refine ⟨a,b,?_,?_,?_,?_,?_⟩
      · by_contra! h
        have : a=0 := by omega
        simp [this] at ha
      · by_contra! h
        have : b=0 := by omega
        simp [this] at hhalf; omega
      · omega
      · omega
      · rw [hk,hhalf]; ring
    · obtain ⟨w,hw⟩ := hr
      have hprod : m*w=k^2 := by
        apply Nat.eq_of_mul_eq_mul_left hp.pos; calc p*(m*w)=m*(p*w) := by ring
                                                   _ = k^2*p := by rw [← hw,hh,mul_comm p]
                                                   _ = p*k^2 := mul_comm ..
      obtain ⟨a,b,ha,hb⟩ := splitSquare
        (Nat.Coprime.of_dvd_right (hw ▸ dvd_mul_left _ _) hcop) hprod
      let : Fact p.Prime := ⟨hp⟩
      have hmod := congrArg (fun n : ℕ ↦ (n : ZMod p)) (show a^2+1=p*b^2 by rw [← ha,← hb,hw])
      push_cast at hmod; simp only [ZMod.natCast_self,zero_mul] at hmod
      have hs : IsSquare (-1 : ZMod p) := ⟨a,by linear_combination -hmod⟩
      exact False.elim ((FiniteField.isSquare_neg_one_iff.mp hs) (by simpa using hm))
  · rintro ⟨a,b,_,_,_,_,rfl⟩; exact ⟨a*b,by ring⟩

end MetaMathlibExt
