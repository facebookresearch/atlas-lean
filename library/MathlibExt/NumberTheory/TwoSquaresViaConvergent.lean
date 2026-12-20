/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.DiophantineApproximation.ContinuedFractions
public import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.Tactic.Primality
import Mathlib.Tactic

/-!
# A continued-fraction witness for a sum of two squares

Choose the sign of one coordinate in a prime's two-square representation to match a
prescribed square root of minus one. The inequality $2b|c|<b^2+c^2$ then gives the
strict error bound in Legendre's criterion for a continued-fraction convergent.

## References

* William Stein, *Elementary Number Theory: Primes, Congruences, and Secrets*,
  proof of Theorem 5.7.1, Remark 5.7.6 and Sage Example 5.7.7, pp. 119–120,
  <https://wstein.org/ent/ent.pdf>.
-/

namespace MathlibExt.NumberTheory

private lemma isConvergent {p b : ℕ} {r a c : ℤ} (hp : 0 < p) (hb : 0 < b)
    (hr : c = r * b + p * a) (h : 2 * (b : ℤ) * |c| < p) :
    ∃ n, (GenContFract.of (-(r:ℝ)/p)).convs n = (a:ℝ)/b := by
  let z : ℚ := Rat.divInt a (b:ℤ)
  have d : z.den ≤ b := by
    have e := Rat.den_dvd a (b:ℤ); apply Nat.le_of_dvd hb; exact_mod_cast e
  have B : 0<(b:ℝ) := by exact_mod_cast hb
  have P : 0<(p:ℝ) := by exact_mod_cast hp
  have e : -(r:ℝ)/p - (z:ℝ) = -(c:ℝ)/((p:ℝ)*b) := by
    dsimp only [z]; rw [Rat.divInt_eq_div]; push_cast; rw [hr]; push_cast; field_simp; ring
  have approx : |-(r:ℝ)/p-(z:ℝ)| < 1/(2*(z.den:ℝ)^2) := by
    rw [e,abs_div,abs_neg,abs_of_pos (mul_pos P B)]
    calc |(c:ℝ)|/((p:ℝ)*b) < 1/(2*(b:ℝ)^2) := by
           rw [div_lt_div_iff₀ (mul_pos P B) (by positivity)]
           have H : 2*(b:ℝ)*|(c:ℝ)| < p := by exact_mod_cast h
           nlinarith only [mul_lt_mul_of_pos_right H B]
         _ ≤ _ := by gcongr
  obtain ⟨n,hn⟩ := Real.exists_convs_eq_rat approx
  exact ⟨n,by simpa [z,Rat.divInt_eq_div] using hn⟩

private lemma witness (p : ℕ) [hp : Fact p.Prime] (mod4 : p % 4 = 1) (r : ℤ)
    (root : (r : ZMod p) ^ 2 = -1) : ∃ (n b : ℕ) (a : ℤ), 0 < b ∧
      (GenContFract.of (-(r:ℝ)/p)).convs n = (a:ℝ)/b ∧
      (b:ℤ)^2 + (r*b+p*a)^2 = p := by
  obtain ⟨b,c,e⟩ := Nat.Prime.sq_add_sq (p := p) (by omega)
  have nsq (x : ℕ) : x^2≠p := by
    intro H; have D := (Nat.dvd_prime hp.out).mp (show x∣p by rw [← H,sq]; exact dvd_mul_right ..)
    rcases D with rfl|rfl <;> have := hp.out.two_le <;> nlinarith
  have hb : 0<b := by
    by_contra! h
    have : b=0 := by omega
    exact nsq c (by simpa [this] using e)
  have cb : b≠c := by intro he; subst c; have ev : 2∣p := ⟨b^2,by omega⟩; omega
  have g : (b:ZMod p)^2+(c:ZMod p)^2=0 := by
    have H := congrArg (Nat.castRingHom (ZMod p)) e; simpa using H
  have E : ((r:ZMod p)*b-(c:ZMod p))*((r:ZMod p)*b+c)=0 := by
    linear_combination (b:ZMod p)^2*root - g
  have alt : ∃ z : ℤ, (z:ZMod p)=(r:ZMod p)*b ∧ z.natAbs=c := by
    rcases mul_eq_zero.mp E with h|h
    · exact ⟨c,by simpa using (sub_eq_zero.mp h).symm,by simp⟩
    · exact ⟨-(c:ℤ),by push_cast; linear_combination -h,by simp⟩
  obtain ⟨z,hz,hc⟩ := alt
  obtain ⟨a,ha⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (z-r*b) p).mp (by push_cast; rw [hz,sub_self])
  have H : z=r*b+p*a := by omega
  have A : |z|=(c:ℤ) := by rw [← hc,Int.natCast_natAbs]
  have lt : 2*(b:ℤ)*|z|<p := by
    rw [A]; have eq : (b:ℤ)^2+(c:ℤ)^2=p := by exact_mod_cast e
    have ne : (b:ℤ)-(c:ℤ)≠0 := sub_ne_zero.mpr (by exact_mod_cast cb)
    nlinarith only [eq,sq_pos_of_ne_zero ne]
  obtain ⟨n,hn⟩ := isConvergent hp.out.pos hb H lt
  refine ⟨n,b,a,hb,hn,?_⟩; rw [← H,← sq_abs z,A]; exact_mod_cast e

private lemma primeExample : Nat.Prime 10000000033 := by
  primality (cert := .witnesses [
    .lucas {root := 5, primeFactors := [2,3,11,17,557041]},
    .lucas {root := 37, primeFactors := [2,3,5,11,211]}])

/-- **A continued-fraction convergent giving a two-square representation of a prime.**
For prime $p=1\bmod4$ and $r^2=-1\bmod p$, some convergent $a/b$ of $-r/p$ satisfies
$b>0$ and $b^2+(rb+pa)^2=p$; in particular both coordinates have magnitude at most
$\lfloor\sqrt p\rfloor$. The printed numerical pair is $(55913,82908)$ at $p=10000000033$.

Source: William Stein, *Elementary Number Theory: Primes, Congruences, and Secrets*, proof
of Theorem 5.7.1, Remark 5.7.6 and Sage Example 5.7.7, pp. 119–120,
<https://wstein.org/ent/ent.pdf>. The proof using Legendre's criterion, and the signed
convergent and modular square root used to certify the printed pair, are derived here. -/
public theorem two_squares_via_convergent :
    (∀ (p : ℕ) [Fact p.Prime], p % 4 = 1 → ∀ r : ℤ, (r : ZMod p) ^ 2 = -1 →
      ∃ (n b : ℕ) (a : ℤ), 0 < b ∧ (GenContFract.of (-(r:ℝ)/p)).convs n = (a:ℝ)/b ∧
        (b:ℤ)^2 + (r*b+p*a)^2 = p) ∧
    let p : ℕ := 10000000033; let r : ℤ := 5205408421
    p.Prime ∧ (r:ZMod p)^2 = -1 ∧ (∃ n, (GenContFract.of (-(r:ℝ)/p)).convs n = -29105/55913) ∧
      r*55913+(p:ℤ)*(-29105)=82908 ∧ 55913^2+82908^2=p := by
  refine ⟨fun p _ h r hr ↦ witness p h r hr,?_,by decide +kernel,?_,by decide,by decide⟩
  · exact primeExample
  · push_cast
    simpa using isConvergent (p := 10000000033) (b := 55913) (a := -29105) (c := 82908)
      (r := 5205408421) (by decide) (by decide) (by decide) (by decide)

end MathlibExt.NumberTheory
