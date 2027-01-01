/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Data.ZMod.Basic
public import MathlibExt.NumberTheory.QuadraticForms.GaussClassNumber
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic

namespace MetaMathlibExt
namespace RigidSeven
open WeierstrassCurve WeierstrassCurve.Affine
noncomputable section
public abbrev K := QuadraticAlgebra ℚ (-11) 0
public local instance noRoot : Fact (∀ t : ℚ,t^2≠(-11:ℚ)+0*t) := ⟨by
  intro t; rw [zero_mul,add_zero]; nlinarith [sq_nonneg t]⟩
/-- The Weierstrass model over an arbitrary coefficient ring. -/
@[expose] public def W (R : Type*) [CommRing R] : WeierstrassCurve R := ⟨1,0,1,4,-6⟩
public abbrev E := (W K).toAffine
private local instance good : E.IsElliptic := (isElliptic_iff _).mpr (isUnit_iff_ne_zero.mpr
    (by decide +kernel))
private def point (x y : K)
    (h : y ^ 2 + E.a₁ * x * y + E.a₃ * y = x ^ 3 + E.a₂ * x ^ 2 + E.a₄ * x + E.a₆) : E.Point :=
  Point.some x y (equation_iff_nonsingular.mp ((equation_iff x y).mpr h))
/-- A finite residue-curve count, including the identity at infinity. -/
public def count (p : ℕ) [NeZero p] := 1 + (Finset.univ.filter (fun z : ZMod p×ZMod p =>
  z.2^2+(W (ZMod p)).a₁*z.1*z.2+(W (ZMod p)).a₃*z.2=z.1^3+(W (ZMod p)).a₂*z.1^2+(W
    (ZMod p)).a₄*z.1+(W (ZMod p)).a₆)).card
/-- Good reduction on torsion at split odd primes in the quadratic field. -/
public def GoodReduction := ∀ (p : ℕ) [NeZero p], p.Prime → 2 < p → (W (ZMod p)).Δ ≠ 0 →
  (∃ z : ZMod p, z ^ 2 = (-11 : ZMod p)
    ∧ z ≠ 0) → ∀ v : E.Point, IsOfFinAddOrder v → addOrderOf v ∣ count p
/-- An explicit half of the recognized point. -/
public def B : E.Point := point ⟨-3,0⟩ ⟨1,-2⟩ (by decide +kernel)
/-- The algebraic lift of the residue coordinates. -/
public def P : E.Point := point ⟨(7/11),0⟩ ⟨(-9/11),(-58/121)⟩ (by decide +kernel)
/-- Its quadratic conjugate. -/
public def barP : E.Point := point ⟨(7/11),0⟩ ⟨(-9/11),(58/121)⟩ (by decide +kernel)
private lemma infiniteOrder (H : GoodReduction) : ¬IsOfFinAddOrder B := by
  intro hv
  have k := H 3 (by decide) (by decide) (by decide +kernel) ⟨1,by decide +kernel,
    by decide +kernel⟩ _ hv
  exact (by decide +kernel : 6 • B≠0) (addOrderOf_dvd_iff_nsmul_eq_zero.mp k)
public abbrev Residue := QuadraticAlgebra (ZMod 16807) (-3) 1
/-- The reported residue of the multiplicative period modulo the fifth power of seven. -/
public def J : Residue := ⟨13149,2287⟩
private lemma fast (x : Residue) (n : ℕ) : x^(2*n)=(x^n)^2 := by rw [Nat.mul_comm,pow_mul]
private lemma pow2 : J^2=(⟨9223,11472⟩:Residue) := by
  rw [fast J 1,pow_one]; decide +kernel
private lemma pow4 : J^4=(⟨13194,3549⟩:Residue) := by
  rw [fast J 2,pow2]; decide +kernel
private lemma pow9 : J^9=(⟨12764,7740⟩:Residue) := by
  rw [show 9=2*4+1 by decide,pow_succ,fast J 4,pow4]; decide +kernel
private lemma pow18 : J^18=(⟨3896,11080⟩:Residue) := by
  rw [fast J 9,pow9]; decide +kernel
private lemma pow37 : J^37=(⟨1446,13820⟩:Residue) := by
  rw [show 37=2*18+1 by decide,pow_succ,fast J 18,pow18]; decide +kernel
private lemma pow75 : J^75=(⟨1840,12395⟩:Residue) := by
  rw [show 75=2*37+1 by decide,pow_succ,fast J 37,pow37]; decide +kernel
private lemma pow150 : J^150=(⟨14486,2640⟩:Residue) := by
  rw [fast J 75,pow75]; decide +kernel
private lemma pow300 : J^300=(⟨7909,8925⟩:Residue) := by
  rw [fast J 150,pow150]; decide +kernel
private lemma pow600 : J^600=(⟨8485,4102⟩:Residue) := by
  rw [fast J 300,pow300]; decide +kernel
private lemma pow1200 : J^1200=(⟨3053,15750⟩:Residue) := by
  rw [fast J 600,pow600]; decide +kernel
private lemma pow2401 : J^2401=(⟨8634,11779⟩:Residue) := by
  rw [show 2401=2*1200+1 by decide,pow_succ,fast J 1200,pow1200]; decide +kernel
private lemma pow4802 : J^4802=(⟨14550,4514⟩:Residue) := by
  rw [fast J 2401,pow2401]; decide +kernel
private lemma pow9604 : J^9604=(⟨16806,0⟩:Residue) := by
  rw [fast J 4802,pow4802]; decide +kernel
private lemma pow19208 : J^19208=(⟨1,0⟩:Residue) := by
  rw [fast J 9604,pow9604]; decide +kernel
private lemma pow5 : J^5=(⟨9706,14464⟩:Residue) := by
  rw [show 5=2*2+1 by decide,pow_succ,fast J 2,pow2]; decide +kernel
private lemma pow10 : J^10=(⟨5114,7993⟩:Residue) := by
  rw [fast J 5,pow5]; decide +kernel
private lemma pow21 : J^21=(⟨13857,6106⟩:Residue) := by
  rw [show 21=2*10+1 by decide,pow_succ,fast J 10,pow10]; decide +kernel
private lemma pow42 : J^42=(⟨14158,14118⟩:Residue) := by
  rw [fast J 21,pow21]; decide +kernel
private lemma pow85 : J^85=(⟨9930,5798⟩:Residue) := by
  rw [show 85=2*42+1 by decide,pow_succ,fast J 42,pow42]; decide +kernel
private lemma pow171 : J^171=(⟨720,8650⟩:Residue) := by
  rw [show 171=2*85+1 by decide,pow_succ,fast J 85,pow85]; decide +kernel
private lemma pow343 : J^343=(⟨13210,9830⟩:Residue) := by
  rw [show 343=2*171+1 by decide,pow_succ,fast J 171,pow171]; decide +kernel
private lemma pow686 : J^686=(⟨14262,12293⟩:Residue) := by
  rw [fast J 343,pow343]; decide +kernel
private lemma pow1372 : J^1372=(⟨4801,7203⟩:Residue) := by
  rw [fast J 686,pow686]; decide +kernel
private lemma pow2744 : J^2744=(⟨7204,2401⟩:Residue) := by
  rw [fast J 1372,pow1372]; decide +kernel
private lemma period : orderOf J=19208 := by
  apply orderOf_eq_of_pow_and_pow_div_prime
  · rw [pow19208]; decide +kernel
  · intro p hp h; rw [show 19208=2^3*7^4 by decide,hp.dvd_mul] at h
    rcases h with h|h
    · have e := hp.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp e
      rw [show 19208/2=9604 by decide,pow9604]; decide +kernel
    · have e := hp.dvd_of_dvd_pow h
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7)).mp e
      rw [show 19208/7=2744 by decide,pow2744]; decide +kernel
end
end RigidSeven
open RigidSeven
attribute [local instance] RigidSeven.noRoot

/-- **A seven-adic Heegner lift of discriminant minus eleven at level fourteen.**
Let E: y²+xy+y=x³+4x−6, s²=−11, and w=(1+s)/2. The order has class number one, and 2 and 7
are inert. The period residue J=13149+2287w modulo 7⁵ has norm one and exact order 19208.
The Tate coordinates (10696,6528+9861w) modulo 7⁵ agree with the algebraic point
P=(7/11,−(41+116w)/121). This congruence does not identify the untruncated analytic point.

On E the point B=(−3,1−2s) satisfies 2B=P. Conjugation negates both points. At the split
good prime 3 the reduction has six points, whereas 6B is finite. Torsion specialization thus
gives B infinite order. The subgroup generated by P has index two inside the subgroup
generated by B, not necessarily inside the full Mordell–Weil group. Quadraticity of canonical
height gives h(P)=4h(B) without evaluating either absolute height.

Source: H. Darmon, *Rational points on modular elliptic curves*,
[§6.5, equations (6.2) and (6.5), pp. 70–73](https://www.math.mcgill.ca/darmon/pub/Articles/Research/36.NSF-CBMS/chapter.pdf#page=80).
The numerical Tate comparison is the analytic input; the halving is an exact calculation. -/
public theorem a_seven_adic_heegner_lift_of_discriminant_minus_eleven_at_level_fourteen :
    gaussClassNumber (-11)=1 ∧ (¬∃ z : ZMod 2,z^2-z+1=0) ∧ (¬∃ z : ZMod 7,z^2-z+3=0) ∧
    J.norm=1 ∧ orderOf J=19208 ∧ (11*10696:ZMod 16807)=7 ∧
    (121*(⟨6528,9861⟩:Residue))= -(41+116*(⟨0,1⟩:Residue)) ∧
    2 • B=P ∧ P+barP=0 ∧ count 3=6 ∧ 6 • B≠0 ∧
    (GoodReduction → ¬IsOfFinAddOrder B ∧ (AddSubgroup.zmultiples P).relIndex
      (AddSubgroup.zmultiples B)=2) ∧
    (∀ h : E.Point→ℝ,(∀ v,h (2 • v)=4*h v) → h P=4*h B) := by
  have twice : 2 • B=P := by decide +kernel
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,period,
    by decide +kernel,by decide +kernel,twice,by decide +kernel,by decide +kernel,
      by decide +kernel,?_,?_⟩
  · intro H; have inf := infiniteOrder H; refine ⟨inf,?_⟩
    have d := AddSubgroup.relIndex_zmultiples_zsmul B (2:ℤ)
    rw [addOrderOf_eq_zero_iff.mpr inf] at d
    rw [←twice]; exact d
  · intro h hq; rw [←twice,hq]
end MetaMathlibExt
