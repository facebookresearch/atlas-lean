/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.Tactic

namespace MetaMathlibExt
namespace TripleSeven
open Polynomial
noncomputable section
public abbrev Poly := ℚ[X]
private def res0 : Poly :=
  729 + 2349*X + (-567)*X^2 + 81*X^3 + (-12)*X^4 + 1*X^5
private lemma res0Deg : res0.natDegree=5 := by unfold res0; compute_degree!
private lemma res0Lead : res0.coeff 5=1 := by
  norm_num [res0,coeff_add,coeff_mul_X_pow,coeff_mul_X,coeff_X_pow,coeff_C,coeff_X,coeff_neg]
private def res1 : Poly :=
  2349 + (-1134)*X + 243*X^2 + (-48)*X^3 + 5*X^4
private lemma res1Deg : res1.natDegree=4 := by unfold res1; compute_degree!
private lemma res1Lead : res1.coeff 4=5 := by
  norm_num [res1,coeff_add,coeff_mul_X_pow,coeff_mul_X,coeff_X_pow,coeff_C,coeff_X,coeff_neg]
private def res2 : Poly :=
  5157 + 3708*X + (-621)*X^2 + 26*X^3
private lemma res2Deg : res2.natDegree=3 := by unfold res2; compute_degree!
private lemma res2Lead : res2.coeff 3=26 := by
  norm_num [res2,coeff_add,coeff_mul_X_pow,coeff_mul_X,coeff_X_pow,coeff_C,coeff_X,coeff_neg]
private def res3 : Poly :=
  (-35505) + (-36990)*X + 3713*X^2
private lemma res3Deg : res3.natDegree=2 := by unfold res3; compute_degree!
private lemma res3Lead : res3.coeff 2=3713 := by
  norm_num [res3,coeff_add,coeff_mul_X_pow,coeff_mul_X,coeff_X_pow,coeff_C,coeff_X,coeff_neg]
private def res4 : Poly :=
  3842277 + 794158*X
private lemma res4Deg : res4.natDegree=1 := by unfold res4; compute_degree!
private lemma res4Lead : res4.coeff 1=794158 := by
  norm_num [res4,coeff_add,coeff_mul_X_pow,coeff_mul_X,coeff_X_pow,coeff_C,coeff_X,coeff_neg]
private def res5 : Poly :=
  1
private lemma res5Deg : res5.natDegree=0 := by unfold res5; compute_degree!
private lemma res5Lead : res5.coeff 0=1 := by
  norm_num [res5,coeff_add,coeff_mul_X_pow,coeff_mul_X,coeff_X_pow,coeff_C,coeff_X,coeff_neg]
private lemma resR4 : res4.resultant res5 1 0=1 := by
  rw [Polynomial.resultant_zero_right_deg,res5Lead]; norm_num
private def resQ3 : Poly := C (-43642278921/630686928964:ℚ) + C (3713/794158:ℚ)*X
private lemma resR3 : res3.resultant res4 2 1=145293185112876297 := by
  have h : res3=C (145293185112876297/630686928964:ℚ)*res5+res4*resQ3 := by
    apply Polynomial.funext; intro x; norm_num [res3,res4,resQ3,res5,eval_ofNat]; ring
  have qd0 : resQ3.natDegree≤1 := by unfold resQ3; compute_degree
  have qd : resQ3.natDegree+1≤2 := by omega
  rw [h,Polynomial.resultant_add_mul_left _ _ _ _ _ qd (le_of_eq res4Deg),
    Polynomial.resultant_C_mul_left]
  rw [show 2=0+2 by decide,Polynomial.resultant_add_left_deg _ _ _ _ _ (le_of_eq res5Deg),
    res4Lead,Polynomial.resultant_comm res5 res4 0 1,resR4]; norm_num
private def resQ2 : Poly := C (-1344033/13786369:ℚ) + C (26/3713:ℚ)*X
private lemma resR2 : res2.resultant res3 3 2=390098029682179728 := by
  have h : res2=C (6084/13786369:ℚ)*res4+res3*resQ2 := by
    apply Polynomial.funext; intro x; norm_num [res2,res3,resQ2,res4,eval_ofNat]; ring
  have qd0 : resQ2.natDegree≤1 := by unfold resQ2; compute_degree
  have qd : resQ2.natDegree+2≤3 := by omega
  rw [h,Polynomial.resultant_add_mul_left _ _ _ _ _ qd (le_of_eq res3Deg),
    Polynomial.resultant_C_mul_left]
  rw [show 3=1+2 by decide,Polynomial.resultant_add_left_deg _ _ _ _ _ (le_of_eq res4Deg),
    res3Lead,Polynomial.resultant_comm res4 res3 1 2,resR3]; norm_num
private def resQ1 : Poly := C (1857/676:ℚ) + C (5/26:ℚ)*X
private lemma resR1 : res1.resultant res2 4 3=9723618678767765625 := by
  have h : res1=C (225/676:ℚ)*res3+res2*resQ1 := by
    apply Polynomial.funext; intro x; norm_num [res1,res2,resQ1,res3,eval_ofNat]; ring
  have qd0 : resQ1.natDegree≤1 := by unfold resQ1; compute_degree
  have qd : resQ1.natDegree+3≤4 := by omega
  rw [h,Polynomial.resultant_add_mul_left _ _ _ _ _ qd (le_of_eq res2Deg),
    Polynomial.resultant_C_mul_left]
  rw [show 4=2+2 by decide,Polynomial.resultant_add_left_deg _ _ _ _ _ (le_of_eq res3Deg),
    res2Lead,Polynomial.resultant_comm res3 res2 2 3,resR2]; norm_num
private def resQ0 : Poly := C (-12/25:ℚ) + C (1/5:ℚ)*X
private lemma resR0 : res0.resultant res1 5 4=4082986377689299857 := by
  have h : res0=C (9/25:ℚ)*res2+res1*resQ0 := by
    apply Polynomial.funext; intro x; norm_num [res0,res1,resQ0,res2,eval_ofNat]; ring
  have qd0 : resQ0.natDegree≤1 := by unfold resQ0; compute_degree
  have qd : resQ0.natDegree+4≤5 := by omega
  rw [h,Polynomial.resultant_add_mul_left _ _ _ _ _ qd (le_of_eq res1Deg),
    Polynomial.resultant_C_mul_left]
  rw [show 5=3+2 by decide,Polynomial.resultant_add_left_deg _ _ _ _ _ (le_of_eq res2Deg),
    res1Lead,Polynomial.resultant_comm res2 res1 3 4,resR1]; norm_num
private lemma resDer : res0.derivative=res1 := by
  simp [res0,res1,derivative_add,derivative_mul,derivative_pow,derivative_ofNat,map_ofNat]; ring
private lemma resDisc : res0.discr=4082986377689299857 := by
  have pos : 0<res0.degree := Polynomial.natDegree_pos_iff_degree_pos.mp (by rw [res0Deg]; decide)
  have h := Polynomial.resultant_deriv pos
  rw [res0Deg,resDer,show 5-1=4 by decide,resR0,Polynomial.leadingCoeff,res0Deg,res0Lead] at h
  norm_num at h ⊢; linarith
private lemma resSep : res0.Separable := by
  change IsCoprime res0 res0.derivative
  by_contra h; have z := Polynomial.resultant_eq_zero_iff.mpr ⟨Or.inl (fun e => by
      have h := res0Deg; rw [e] at h; simp at h),h⟩
  change res0.resultant res0.derivative res0.natDegree res0.derivative.natDegree=0 at z
  rw [res0Deg,resDer,res1Deg,resR0] at z; norm_num at z
private lemma ordFactor (a : ℚ)
    (n : ℕ) (p q : Poly) (e : p = q * (X - C a) ^ n) (nz : q.eval a ≠ 0) :
    p.rootMultiplicity a=n := by
  have h : q≠0 := fun z => nz (by simp [z])
  rw [e,rootMultiplicity_mul_X_sub_C_pow h,rootMultiplicity_eq_zero nz,zero_add]
open WeierstrassCurve WeierstrassCurve.Affine
/-- The fiber model at the discriminant-minus-seven point. -/
@[expose] public def W {R : Type*} [CommRing R] (t : R) : WeierstrassCurve R :=
  ⟨0,9*t^4-54*t^3+243*t^2+1458*t+729,0,
    t^2*(17496*t^3-104976*t^2+314928*t+472392),t^4*(8503056*t^2-51018336*t+76527504)⟩
private lemma disc : (W (X:Poly)).Δ=C (2^12*3^25:ℚ)*X^6*res0 := by
  apply Polynomial.funext; intro t; norm_num [W,Δ,b₂,b₄,b₆,b₈,res0,eval_ofNat]; ring
private lemma localData : (W (X:Poly)).Δ.rootMultiplicity 0=6 ∧ 24-(W (X:Poly)).Δ.natDegree=13 := by
  have h : res0.eval 0≠0 := by norm_num [res0,eval_ofNat]
  have nz : res0≠0 := fun e => h (by simp [e]); have c : (C (2^12*3^25:ℚ):Poly)≠0 := by norm_num
  constructor
  · apply ordFactor 0 6 _ (C (2^12*3^25:ℚ)*res0)
    · rw [disc]; simp only [map_zero,sub_zero]; ring
    · rw [eval_mul,eval_C]; exact mul_ne_zero (by norm_num) h
  · rw [disc,natDegree_mul (mul_ne_zero c (pow_ne_zero _ X_ne_zero)) nz,natDegree_mul c
    (pow_ne_zero _ X_ne_zero),natDegree_C,natDegree_pow,natDegree_X,res0Deg]
public abbrev K := RatFunc ℚ
public noncomputable local instance eqK : DecidableEq K := Classical.decEq _
/-- The base parameter in the rational function field. -/
local notation "t" => (RatFunc.X : K)
private abbrev E : Affine K := (W t).toAffine
private local instance elliptic : E.IsElliptic := (isElliptic_iff _).mpr (isUnit_iff_ne_zero.mpr (by
  have h : (W (X:Poly)).Δ≠0 := by intro e; have k := localData.1; rw [e] at k; simp at k
  have eq : (W (X:Poly)).map (algebraMap Poly K)=W t := by ext <;> simp [W,map_ofNat]
  change (W t).Δ≠0; rw [←eq,map_Δ]; exact RatFunc.algebraMap_ne_zero h))
private lemma pt (x y : K)
    (on : y ^ 2 = x ^ 3 + E.a₂ * x ^ 2 + E.a₄ * x + E.a₆) : E.Nonsingular x y := by
  apply Affine.equation_iff_nonsingular.mp; rw [equation_iff]; simpa [E,W] using on
private def x1 := -972*t
private def y1 := 26244*t
private def y2 := 2916*t^2*(t-3)
private def x3 := -324*t^2
private def y3 := 972*t^3*(t-6)
private lemma on1 : E.Nonsingular x1 y1 := pt _ _ (by dsimp [x1,y1,E,W]; ring)
private lemma on2 : E.Nonsingular 0 y2 := pt _ _ (by dsimp [y2,E,W]; ring)
private lemma on3 : E.Nonsingular x3 y3 := pt _ _ (by dsimp [x3,y3,E,W]; ring)
/-- The new section meeting component five of the I₁₃ fiber. -/
public def Q : (W t).toAffine.Point := Point.some x1 y1 on1
/-- The section whose abscissa is given in the parametrization. -/
public def P : (W t).toAffine.Point := Point.some x3 y3 on3
/-- The double of Q, whose abscissa vanishes identically. -/
public def twice : (W t).toAffine.Point := Point.some 0 y2 on2
private lemma doub : Q+Q=twice := by
  have dn : y1-E.negY x1 y1≠0 := by
    dsimp [y1,negY,E,W]; intro v; have z : (52488:K)*t=0 := by linear_combination v
    exact RatFunc.X_ne_zero ((mul_eq_zero.mp z).resolve_left (by norm_num))
  have sl : E.slope x1 x1 y1 y1= -27+9*t-3*t^2 := by
    rw [slope_of_Y_ne rfl (sub_ne_zero.mp dn)]; apply (div_eq_iff dn).mpr; dsimp [E,W,x1,y1,negY]
    ring
  change Point.some _ _ on1+Point.some _ _ on1=Point.some _ _ on2
  rw [Point.add_self_of_Y_ne (sub_ne_zero.mp dn),Point.some.injEq,sl]
  constructor <;> dsimp [E,W,x1,y1,y2,addX,addY,negY,negAddY] <;> ring
private lemma trip : twice+Q=P := by
  have dn : (0:K)-x1≠0 := by simp [x1,RatFunc.X_ne_zero]
  have sl : E.slope 0 x1 y2 y1= -27-9*t+3*t^2 := by
    rw [slope_of_X_ne (sub_ne_zero.mp dn)]; apply (div_eq_iff dn).mpr; dsimp [x1,y2,y1]; ring
  change Point.some _ _ on2+Point.some _ _ on1=Point.some _ _ on3
  rw [Point.add_of_X_ne (sub_ne_zero.mp dn),Point.some.injEq,sl]
  constructor <;> dsimp [E,W,x1,y1,y2,x3,y3,addX,addY,negY,negAddY] <;> ring
end
end TripleSeven
open TripleSeven Polynomial
attribute [local instance] TripleSeven.eqK

/-- **A section divisible by three at the discriminant-minus-seven Shimura point.**
At r=2 on the discriminant-57 family write Y²=X³+AX²+BX+C, where
A=9t⁴−54t³+243t²+1458t+729, B=t²(17496t³−104976t²+314928t+472392), and
C=t⁴(8503056t²−51018336t+76527504). The new section is Q=(−972t,26244t).
Its tangent has slope −27+9t−3t² and gives 2Q=(0,2916t²(t−3)). The chord through 2Q and Q
has slope −27−9t+3t² and gives 3Q=(−324t²,972t³(t−6)). This is the specialized section
of the original family, with the sign chosen by its ordinate.

The discriminant is 2¹²3²⁵t⁶(t⁵−12t⁴+81t³−567t²+2349t+729); the quintic is squarefree.
The discriminant order at infinity is 13. Given the I₆ and I₁₃ fiber identifications and
component corrections, Q has height 4−5/6−40/13=7/78. The height of 3Q is 21/26.
With Q as Mordell–Weil generator and trivial torsion, the essential lattice has determinant 7.

Source: N. D. Elkies, *Shimura curve computations via K3 surfaces of Néron–Severi rank at
least 19*, [§5, equations (15)–(17), pp. 13–14](https://arxiv.org/pdf/0802.1301#page=13).
The point and its multiples are derived on the generic elliptic fiber over ℚ(t). -/
public theorem a_section_divisible_by_three_at_the_discriminant_minus_seven_shimura_point :
    2 • Q=twice ∧ 3 • Q=P ∧ (W (X:Poly)).Δ.rootMultiplicity 0=6 ∧
    24-(W (X:Poly)).Δ.natDegree=13 ∧ (∃ f : Poly,f.natDegree=5 ∧ f.Separable ∧
      (W (X:Poly)).Δ=C (2^12*3^25:ℚ)*X^6*f) ∧ 4-(5/6:ℚ)-40/13=7/78 ∧
    9*(7/78:ℚ)=21/26 ∧ 6*13*(7/78:ℚ)=7 := by
  have d : 2 • Q=twice := (two_nsmul Q).trans doub
  have e : 3 • Q=P := by rw [show 3=2+1 by rfl,add_nsmul,one_nsmul,d,trip]
  exact ⟨d,e,localData.1,localData.2,⟨res0,res0Deg,resSep,disc⟩,by norm_num,by norm_num,by norm_num⟩
end MetaMathlibExt
