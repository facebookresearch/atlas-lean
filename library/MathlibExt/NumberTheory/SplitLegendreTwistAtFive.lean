/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Tactic

namespace MetaMathlibExt
namespace SplitFive
open Polynomial
public abbrev F := ZMod 5
public local instance prime : Fact (Nat.Prime 5) := ⟨by decide⟩
public abbrev K := QuadraticAlgebra F (-2) 0
public local instance noRoot : Fact (∀ z : F,z^2≠ -2+0*z) := ⟨by decide +kernel⟩
public local instance finiteK : Fintype K :=
  Fintype.ofEquiv (F × F) (QuadraticAlgebra.equivProd (R := F) (-2) 0).symm
/-- Field size minus the affine point count for the twisted Legendre equation. For `t ≠ 0, 1`
in odd characteristic this is the elliptic trace, with the point at infinity accounted for. -/
public def trace {R : Type*} [Field R] [Fintype R] [DecidableEq R] (t : R) : ℤ :=
  Fintype.card R-((Finset.univ.filter (fun p : R×R => t*(t-1)*p.2^2=p.1*(p.1-1)*(p.1-t))).card:ℤ)
/-- Histogram of the affine count statistic for `t ≠ 0, 1`; in odd characteristic this is
the histogram of elliptic traces. -/
public def hist (R : Type*) [Field R] [Fintype R] [DecidableEq R] (a : ℤ) :=
  (Finset.univ.filter (fun t : R => t≠0 ∧ t≠1 ∧ trace t=a)).card
public def total (R : Type*) [Field R] [Fintype R] [DecidableEq R] : ℤ := ∑ t : R,if t=0 ∨
    t=1 then 0 else trace t
/-- Powers of 1+2i in the Gaussian integers. -/
public def power (f : ℕ) : QuadraticAlgebra ℤ (-1) 0 := (⟨1,2⟩:QuadraticAlgebra ℤ (-1) 0)^f
private lemma normPower (f : ℕ) : (power f).re^2+(power f).im^2=(5:ℤ)^f := by
  induction f with
  | zero => decide +kernel
  | succ n h =>
    have e : power (n+1)=power n*(⟨1,2⟩:QuadraticAlgebra ℤ (-1) 0) := pow_succ ..
    rw [e,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,pow_succ]; dsimp only
    linear_combination 5*h
private lemma period (f : ℕ) : (7:ℤ) ∣ (power (f+8)).im ↔ (7:ℤ) ∣ (power f).im := by
  have e : power (f+8)=power f*(⟨-527,336⟩:QuadraticAlgebra ℤ (-1) 0) := by
    rw [power,pow_add]; rfl
  rw [e,QuadraticAlgebra.im_mul]; dsimp only; omega
private lemma sevens (f : ℕ) : (7:ℤ) ∣ (power f).im ↔ 8 ∣ f := by
  induction f using Nat.strong_induction_on with
  | ind f ih =>
    by_cases small : f<8
    · interval_cases f <;> decide +kernel
    · have p := period (f-8); have e : f-8+8=f := by omega
      rw [e,ih (f-8) (by omega)] at p; exact p.trans (by omega)
/-- The quadratic L-polynomial in the constant extension of degree f. -/
public noncomputable def L (f : ℕ) : ℚ[X] := 1-C ((2*((power f).re^2-(power
    f).im^2):ℤ):ℚ)*X+C ((5:ℚ)^(2*f))*X^2
private lemma value (f : ℕ) : (L f).eval ((5:ℚ)^f)⁻¹=4*((power f).im:ℚ)^2/5^f := by
  have n : ((power f).re:ℚ)^2+((power f).im:ℚ)^2=5^f := by exact_mod_cast normPower f
  simp only [L,eval_add,eval_sub,eval_one,eval_mul,eval_C,eval_X,eval_pow]; push_cast
  rw [Nat.mul_comm,pow_mul]; field_simp; nlinarith
private lemma hist25 : hist K (-6)=3 ∧ hist K (-2)=12 ∧ hist K 6=6 ∧ hist K 10=2 ∧ total K=14 := by
  decide +kernel
private lemma firstTwo (u v : ℚ) (m1 : u = total F) (m2 : 2 * v - u ^ 2 = total K) : u = 6
    ∧ v = 25 := by
  rw [show total F=6 by decide +kernel] at m1; rw [hist25.2.2.2.2,m1] at m2; norm_num at m1 m2
  exact ⟨m1,by linarith⟩
end SplitFive
open SplitFive
attribute [local instance] SplitFive.prime SplitFive.noRoot SplitFive.finiteK

/-- **The first seven-divisible special value for the split Legendre twist at five.**
Take t(t−1)y²=x(x−1)(x−t) over 𝔽₅(t). On the three good 𝔽₅ fibers the traces are all 2.
Over 𝔽₂₅ the good-fiber traces −6,−2,6,10 occur 3,12,6,2 times. The trace sums are 6 and 14.
Given degree two and trivial local factors at the bad places, the logarithmic trace formula gives
L(T)=1+6T+25T²: if its coefficients are u and v, then u=6 and 2v−u²=14.

Write (1+2i)ᶠ=A+iB. In constant extension degree f the Frobenius roots are (A±iB)², so
L(T)=1−2(A²−B²)T+5²ᶠT² and L(1/5ᶠ)=4B²/5ᶠ. The period 64/5ᶠ, regulator 1/16, and BSD
identity are inputs for the conclusion |Sha|=B². At degrees 1 through 8 these squares are
4,16,4,576,1444,1936,77284,112896. Seven divides B exactly when 8 divides f: the eighth
power is −527+336i, a nonzero scalar modulo 7. Thus 8 is the first positive degree at which
the reduced numerator of the special value is divisible by seven.

Source: B. H. Gross, *Lectures on the Conjecture of Birch and Swinnerton-Dyer*,
[Lecture 2 §5, (2.12), pp. 17–18](https://people.math.harvard.edu/~gross/preprints/lectures-pcmi.pdf#page=20).
The fiber counts and divisibility pattern are derived from this model. -/
public theorem the_first_seven_divisible_special_value_for_the_split_legendre_twist_at_five :
    hist F 2=3 ∧ total F=6 ∧ hist K (-6)=3 ∧ hist K (-2)=12 ∧ hist K 6=6 ∧ hist K 10=2 ∧
      total K=14 ∧
    (∀ u v : ℚ,u=total F → 2*v-u^2=total K → u=6 ∧ v=25) ∧
    L 1=1+6*Polynomial.X+25*Polynomial.X^2 ∧
    (∀ f : ℕ,(L f).eval ((5:ℚ)^f)⁻¹=4*((power f).im:ℚ)^2/5^f) ∧
    (∀ f : ℕ,∀ S : ℚ,(L f).eval ((5:ℚ)^f)⁻¹=(64/5^f)*(1/16)*S → S=((power f).im:ℚ)^2) ∧
    (List.range 8).map (fun j => (power (j+1)).im^2)=[4,16,4,576,1444,1936,77284,112896] ∧
    (∀ f : ℕ,(7:ℤ) ∣ (power f).im ↔ 8 ∣ f) := by
  refine ⟨by decide +kernel,by decide +kernel,hist25.1,hist25.2.1,hist25.2.2.1,hist25.2.2.2.1,
    hist25.2.2.2.2,firstTwo,?_,value,?_,by decide +kernel,sevens⟩
  · have a : (power 1).re=1 ∧ (power 1).im=2 := by decide +kernel
    norm_num [L,a.1,a.2,Polynomial.C_ofNat,Polynomial.C_neg]
  · intro f S h; rw [value] at h; field_simp at h; linarith
end MetaMathlibExt
