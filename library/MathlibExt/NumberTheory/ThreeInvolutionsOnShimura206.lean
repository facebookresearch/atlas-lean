/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.NumberTheory.FundamentalDiscriminant
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.FieldTheory.RatFunc.Degree
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.Tactic

namespace MetaMathlibExt
namespace Shimura206
open Polynomial
noncomputable section
public abbrev Poly := ℚ[X]
/-- The degree - ten branch polynomial in the quotient coordinate. -/
@[expose] public def p0 : Poly :=
  4096 + 18224 * X + 28840 * X^2 + 19883 * X^3 + 6646 * X^4 + 733 * X^5 + (-220) * X^6 +
    (-331) * X^7 + (-42) * X^8 + (-13) * X^9 + 8 * X^10
private lemma p0Deg : p0.natDegree = 10 := by unfold p0; compute_degree!
private lemma p0Lead : p0.coeff 10 = 8 := by
  norm_num [p0,coeff_add,coeff_mul_X_pow,coeff_mul_X,coeff_X_pow,coeff_C,coeff_X,coeff_neg]
private def p1 : Poly :=
  18224 + 57680 * X + 59649 * X^2 + 26584 * X^3 + 3665 * X^4 + (-1320) * X^5 +
    (-2317) * X^6 + (-336) * X^7 + (-117) * X^8 + 80 * X^9
private lemma p1Deg : p1.natDegree = 9 := by unfold p1; compute_degree!
private lemma p1Lead : p1.coeff 9 = 80 := by
  norm_num [p1,coeff_add,coeff_mul_X_pow,coeff_mul_X,coeff_X_pow,coeff_C,coeff_X,coeff_neg]
private def p2 : Poly :=
  3513712 + 13871120 * X + 19233037 * X^2 + 11480072 * X^3 + 3237725 * X^4 + 276040 * X^5 +
    (-100521) * X^6 + (-83808) * X^7 + (-8241) * X^8
private lemma p2Deg : p2.natDegree = 8 := by unfold p2; compute_degree!
private lemma p2Lead : p2.coeff 8 = (-8241:ℚ) := by
  norm_num [p2,coeff_add,coeff_mul_X_pow,coeff_mul_X,coeff_X_pow,coeff_C,coeff_X,coeff_neg]
private def p3 : Poly :=
  (-5355920496) + (-20862823760) * X + (-27978972241) * X^2 + (-15323628407) * X^3 +
    (-3544187146) * X^4 + (-14996878) * X^5 + 165731227 * X^6 + 115337349 * X^7
private lemma p3Deg : p3.natDegree = 7 := by unfold p3; compute_degree!
private lemma p3Lead : p3.coeff 7 = 115337349 := by
  norm_num [p3,coeff_add,coeff_mul_X_pow,coeff_mul_X,coeff_X_pow,coeff_C,coeff_X,coeff_neg]
private def p4 : Poly :=
  6310124779236 + 17290637477383 * X + 10448914121741 * X^2 + (-2954496438506) * X^3 +
    (-2519854024114) * X^4 + 493820178803 * X^5 + 66757558321 * X^6
private lemma p4Deg : p4.natDegree = 6 := by unfold p4; compute_degree!
private lemma p4Lead : p4.coeff 6 = 66757558321 := by
  norm_num [p4,coeff_add,coeff_mul_X_pow,coeff_mul_X,coeff_X_pow,coeff_C,coeff_X,coeff_neg]
private def p5 : Poly :=
  202444988694292 + 496704498527423 * X + 168910450964956 * X^2 + (-216628200162358) * X^3 +
    (-82807605623176) * X^4 + 31997338618639 * X^5
private lemma p5Deg : p5.natDegree = 5 := by unfold p5; compute_degree!
private lemma p5Lead : p5.coeff 5 = 31997338618639 := by
  norm_num [p5,coeff_add,coeff_mul_X_pow,coeff_mul_X,coeff_X_pow,coeff_C,coeff_X,coeff_neg]
private def p6 : Poly :=
  33280915391287840 + 103701013398438339 * X + 93731595360402739 * X^2 + 19179768168861601 *
    X^3 + (-5451712550945911) * X^4
private lemma p6Deg : p6.natDegree = 4 := by unfold p6; compute_degree!
private lemma p6Lead : p6.coeff 4 = (-5451712550945911:ℚ) := by
  norm_num [p6,coeff_add,coeff_mul_X_pow,coeff_mul_X,coeff_X_pow,coeff_C,coeff_X,coeff_neg]
private def p7 : Poly :=
  75346449103531369 + 246784863279900345 * X + 252883186841598403 * X^2 + 85953112804612827 * X^3
private lemma p7Deg : p7.natDegree = 3 := by unfold p7; compute_degree!
private lemma p7Lead : p7.coeff 3 = 85953112804612827 := by
  norm_num [p7,coeff_add,coeff_mul_X_pow,coeff_mul_X,coeff_X_pow,coeff_C,coeff_X,coeff_neg]
private def p8 : Poly :=
  9351505378708655 + 28585692506884746 * X + 22392865635390839 * X^2
private lemma p8Deg : p8.natDegree = 2 := by unfold p8; compute_degree!
private lemma p8Lead : p8.coeff 2 = 22392865635390839 := by
  norm_num [p8,coeff_add,coeff_mul_X_pow,coeff_mul_X,coeff_X_pow,coeff_C,coeff_X,coeff_neg]
private def p9 : Poly :=
  515724516247 + 932563041565 * X
private lemma p9Deg : p9.natDegree = 1 := by unfold p9; compute_degree!
private lemma p9Lead : p9.coeff 1 = 932563041565 := by
  norm_num [p9,coeff_add,coeff_mul_X_pow,coeff_mul_X,coeff_X_pow,coeff_C,coeff_X,coeff_neg]
private def p10 : Poly :=
  1
private lemma p10Deg : p10.natDegree = 0 := by unfold p10; compute_degree!
private lemma p10Lead : p10.coeff 0 = 1 := by
  norm_num [p10,coeff_add,coeff_mul_X_pow,coeff_mul_X,coeff_X_pow,coeff_C,coeff_X,coeff_neg]
private lemma pR9 :
    p9.resultant p10 1 0 =
      1 := by
  rw [Polynomial.resultant_zero_right_deg,p10Lead]; norm_num
private def pQ8 : Poly := C (15109410552266257706612006257 / 869673826492963917649225:ℚ) + C
    (22392865635390839 / 932563041565:ℚ) * X
private lemma pR8 :
    p8.resultant p9 2 1 =
      340466018326256795286535469880299384896 := by
  have h : p8 = C (340466018326256795286535469880299384896 / 869673826492963917649225:ℚ) *
    p10 + p9 * pQ8 := by
    apply Polynomial.funext; intro x; norm_num [p8,p9,pQ8,p10,eval_ofNat]; ring
  have qd0 : pQ8.natDegree≤1 := by unfold pQ8; compute_degree
  have qd : pQ8.natDegree + 1≤2 := by omega
  rw [h,Polynomial.resultant_add_mul_left _ _ _ _ _ qd (le_of_eq p9Deg),
    Polynomial.resultant_C_mul_left]
  rw [show 2 = 0 + 2 by decide,Polynomial.resultant_add_left_deg _ _ _ _ _ (le_of_eq p10Deg),
    p9Lead,Polynomial.resultant_comm p10 p9 0 1,pR9]; norm_num
private def pQ7 : Poly := C (3205749971751109475124759940993175 /
    501440431364667963648988285123921:ℚ) + C (85953112804612827 / 22392865635390839:ℚ) * X
private lemma pR7 :
    p7.resultant p8 3 2 =
      (((155439276 * 10^24 + 226753006864775360279877) * 10^24 + 548469912659099798704183) *
        10^24 + 517527265291163207204864) := by
  have h : p7 = C (15130496206443514918783077115764590592 /
    501440431364667963648988285123921:ℚ) * p9 + p8 * pQ7 := by
    apply Polynomial.funext; intro x; norm_num [p7,p8,pQ7,p9,eval_ofNat]; ring
  have qd0 : pQ7.natDegree≤1 := by unfold pQ7; compute_degree
  have qd : pQ7.natDegree + 2≤3 := by omega
  rw [h,Polynomial.resultant_add_mul_left _ _ _ _ _ qd (le_of_eq p8Deg),
    Polynomial.resultant_C_mul_left]
  rw [show 3 = 1 + 2 by decide,Polynomial.resultant_add_left_deg _ _ _ _ _ (le_of_eq p9Deg),
    p8Lead,Polynomial.resultant_comm p9 p8 1 2,pR8]; norm_num
private def pQ6 : Poly := C (3027207220612025454648238989336160 /
    7387937600802497518937049372931929:ℚ) + C (-5451712550945911 / 85953112804612827:ℚ) * X
private lemma pR6 :
    p6.resultant p7 4 3 =
      ((((19599813726127708 * 10^24 + 205239338580824221058214) * 10^24 +
        229558289066839314687961) * 10^24 + 678052214067224045469969) * 10^24 +
          345649743033168702734336) := by
  have h : p6 = C (1902154863241035023402294247674944 / 7387937600802497518937049372931929:ℚ)
    * p8 + p7 * pQ6 := by
    apply Polynomial.funext; intro x; norm_num [p6,p7,pQ6,p8,eval_ofNat]; ring
  have qd0 : pQ6.natDegree≤1 := by unfold pQ6; compute_degree
  have qd : pQ6.natDegree + 3≤4 := by omega
  rw [h,Polynomial.resultant_add_mul_left _ _ _ _ _ qd (le_of_eq p7Deg),
    Polynomial.resultant_C_mul_left]
  rw [show 4 = 2 + 2 by decide,Polynomial.resultant_add_left_deg _ _ _ _ _ (le_of_eq p8Deg),
    p7Lead,Polynomial.resultant_comm p8 p7 2 3,pR7]; norm_num
private def pQ5 : Poly := C (-162258273836410527533085947703 /
    29721169738141172240660847619921:ℚ) + C (-31997338618639 / 5451712550945911:ℚ) * X
private lemma pR5 :
    p5.resultant p6 5 4 =
      (((((393560922851369 * 10^24 + 421731224048352617043637) * 10^24 +
        486689556285569974843874) * 10^24 + 710810122481024800085692) * 10^24 +
          491566948034590199900331) * 10^24 + 104655018287428425220096) := by
  have h : p5 = C (151526792444025318804375423508 / 29721169738141172240660847619921:ℚ) * p7
    + p6 * pQ5 := by
    apply Polynomial.funext; intro x; norm_num [p5,p6,pQ5,p7,eval_ofNat]; ring
  have qd0 : pQ5.natDegree≤1 := by unfold pQ5; compute_degree
  have qd : pQ5.natDegree + 4≤5 := by omega
  rw [h,Polynomial.resultant_add_mul_left _ _ _ _ _ qd (le_of_eq p6Deg),
    Polynomial.resultant_C_mul_left]
  rw [show 5 = 3 + 2 by decide,Polynomial.resultant_add_left_deg _ _ _ _ _ (le_of_eq p7Deg),
    p6Lead,Polynomial.resultant_comm p7 p6 3 4,pR6]; norm_num
private def pQ4 : Poly := C (21328965039687987377756613 / 1023829678675846748678212321:ℚ) + C
    (66757558321 / 31997338618639:ℚ) * X
private lemma pR4 :
    p4.resultant p5 6 5 =
      (((((396077868613835046186 * 10^24 + 973617816735421042516919) * 10^24 +
        448968551706678766365476) * 10^24 + 717029510412059799254289) * 10^24 +
          66575159014828831629343) * 10^24 + 568624341687444107689984) := by
  have h : p4 = C (64377764662385991468864 / 1023829678675846748678212321:ℚ) * p6 + p5 * pQ4 := by
    apply Polynomial.funext; intro x; norm_num [p4,p5,pQ4,p6,eval_ofNat]; ring
  have qd0 : pQ4.natDegree≤1 := by unfold pQ4; compute_degree
  have qd : pQ4.natDegree + 5≤6 := by omega
  rw [h,Polynomial.resultant_add_mul_left _ _ _ _ _ qd (le_of_eq p5Deg),
    Polynomial.resultant_C_mul_left]
  rw [show 6 = 4 + 2 by decide,Polynomial.resultant_add_left_deg _ _ _ _ _ (le_of_eq p6Deg),
    p5Lead,Polynomial.resultant_comm p6 p5 4 5,pR5]; norm_num
private def pQ3 : Poly := C (-1240326979831908740 / 120447880891397738893:ℚ) + C
    (115337349 / 66757558321:ℚ) * X
private lemma pR3 :
    p3.resultant p4 7 6 =
      (((((1151962804388615112983 * 10^24 + 824546087165144175728684) * 10^24 +
        215566787055552516829294) * 10^24 + 917942069790398000003778) * 10^24 +
          233751970726607372528524) * 10^24 + 755576035060920788975616) := by
  have h : p3 = C (35473877531594136 / 120447880891397738893:ℚ) * p5 + p4 * pQ3 := by
    apply Polynomial.funext; intro x; norm_num [p3,p4,pQ3,p5,eval_ofNat]; ring
  have qd0 : pQ3.natDegree≤1 := by unfold pQ3; compute_degree
  have qd : pQ3.natDegree + 6≤7 := by omega
  rw [h,Polynomial.resultant_add_mul_left _ _ _ _ _ qd (le_of_eq p4Deg),
    Polynomial.resultant_C_mul_left]
  rw [show 7 = 5 + 2 by decide,Polynomial.resultant_add_left_deg _ _ _ _ _ (le_of_eq p5Deg),
    p4Lead,Polynomial.resultant_comm p5 p4 5 6,pR4]; norm_num
private def pQ2 : Poly := C (-2766800501095 / 4434234691449267:ℚ) + C (-2747 / 38445783:ℚ) * X
private lemma pR2 :
    p2.resultant p3 8 7 =
      ((((170023428 * 10^24 + 515234632959241198550176) * 10^24 + 58875741686602630398195) *
        10^24 + 426388749719781513547967) * 10^24 + 606756048661041263935488) := by
  have h : p2 = C (120736144 / 4434234691449267:ℚ) * p4 + p3 * pQ2 := by
    apply Polynomial.funext; intro x; norm_num [p2,p3,pQ2,p4,eval_ofNat]; ring
  have qd0 : pQ2.natDegree≤1 := by unfold pQ2; compute_degree
  have qd : pQ2.natDegree + 7≤8 := by omega
  rw [h,Polynomial.resultant_add_mul_left _ _ _ _ _ qd (le_of_eq p3Deg),
    Polynomial.resultant_C_mul_left]
  rw [show 8 = 6 + 2 by decide,Polynomial.resultant_add_left_deg _ _ _ _ _ (le_of_eq p4Deg),
    p3Lead,Polynomial.resultant_comm p4 p3 6 7,pR3]; norm_num
private def pQ1 : Poly := C (852093 / 7546009:ℚ) + C (-80 / 8241:ℚ) * X
private lemma pR1 :
    p1.resultant p2 9 8 =
      (((7189850 * 10^24 + 672115736226414901781247) * 10^24 + 412082777119573481551127) *
        10^24 + 96852480000000000000000) := by
  have h : p1 = C (1600 / 22638027:ℚ) * p3 + p2 * pQ1 := by
    apply Polynomial.funext; intro x; norm_num [p1,p2,pQ1,p3,eval_ofNat]; ring
  have qd0 : pQ1.natDegree≤1 := by unfold pQ1; compute_degree
  have qd : pQ1.natDegree + 8≤9 := by omega
  rw [h,Polynomial.resultant_add_mul_left _ _ _ _ _ qd (le_of_eq p2Deg),
    Polynomial.resultant_C_mul_left]
  rw [show 9 = 7 + 2 by decide,Polynomial.resultant_add_left_deg _ _ _ _ _ (le_of_eq p3Deg),
    p2Lead,Polynomial.resultant_comm p3 p2 7 8,pR2]; norm_num
private def pQ0 : Poly := C (-13 / 800:ℚ) + C (1 / 10:ℚ) * X
private lemma pR0 :
    p0.resultant p1 10 9 =
      ((342838796 * 10^24 + 239649592705483521520968) * 10^24 + 59672218302415921741824) := by
  have h : p0 = C (1 / 800:ℚ) * p2 + p1 * pQ0 := by
    apply Polynomial.funext; intro x; norm_num [p0,p1,pQ0,p2,eval_ofNat]; ring
  have qd0 : pQ0.natDegree≤1 := by unfold pQ0; compute_degree
  have qd : pQ0.natDegree + 9≤10 := by omega
  rw [h,Polynomial.resultant_add_mul_left _ _ _ _ _ qd (le_of_eq p1Deg),
    Polynomial.resultant_C_mul_left]
  rw [show 10 = 8 + 2 by decide,Polynomial.resultant_add_left_deg _ _ _ _ _ (le_of_eq p2Deg),
    p1Lead,Polynomial.resultant_comm p2 p1 8 9,pR1]; norm_num
private lemma pDer : p0.derivative = p1 := by
  simp [p0,p1,derivative_add,derivative_mul,derivative_pow,derivative_ofNat,map_ofNat]; ring
private lemma pDisc : p0.discr = (-((42854849 * 10^24 + 529956199088185440190121) * 10^24 +
    7459027287801990217728):ℚ) := by
  have pos : 0<p0.degree := Polynomial.natDegree_pos_iff_degree_pos.mp (by rw [p0Deg]; decide)
  have h := Polynomial.resultant_deriv pos
  rw [p0Deg,pDer,show 10 - 1 = 9 by decide,pR0,Polynomial.leadingCoeff,p0Deg,p0Lead] at h
  norm_num at h ⊢; linarith
private lemma pSep : p0.Separable := by
  change IsCoprime p0 p0.derivative
  by_contra h; have z := Polynomial.resultant_eq_zero_iff.mpr ⟨Or.inl (fun e => by
      have h := p0Deg; rw [e] at h; simp at h),h⟩
  change p0.resultant p0.derivative p0.natDegree p0.derivative.natDegree = 0 at z
  rw [p0Deg,pDer,p1Deg,pR0] at z; norm_num at z
private def g0 : Poly :=
  4096 + 18224 * X^2 + 28840 * X^4 + 19883 * X^6 + 6646 * X^8 + 733 * X^10 + (-220) * X^12 +
    (-331) * X^14 + (-42) * X^16 + (-13) * X^18 + 8 * X^20
private lemma g0Deg : g0.natDegree = 20 := by unfold g0; compute_degree!
private lemma g0Lead : g0.coeff 20 = 8 := by
  norm_num [g0,coeff_add,coeff_mul_X_pow,coeff_mul_X,coeff_X_pow,coeff_C,coeff_X,coeff_neg]
private def g1 : Poly :=
  36448 * X + 115360 * X^3 + 119298 * X^5 + 53168 * X^7 + 7330 * X^9 + (-2640) * X^11 +
    (-4634) * X^13 + (-672) * X^15 + (-234) * X^17 + 160 * X^19
private lemma g1Deg : g1.natDegree = 19 := by unfold g1; compute_degree!
private lemma g1Lead : g1.coeff 19 = 160 := by
  norm_num [g1,coeff_add,coeff_mul_X_pow,coeff_mul_X,coeff_X_pow,coeff_C,coeff_X,coeff_neg]
private def g2 : Poly :=
  40960 + 164016 * X^2 + 230720 * X^4 + 139181 * X^6 + 39876 * X^8 + 3665 * X^10 +
    (-880) * X^12 + (-993) * X^14 + (-84) * X^16 + (-13) * X^18
private lemma g2Deg : g2.natDegree = 18 := by unfold g2; compute_degree!
private lemma g2Lead : g2.coeff 18 = (-13:ℚ) := by
  norm_num [g2,coeff_add,coeff_mul_X_pow,coeff_mul_X,coeff_X_pow,coeff_C,coeff_X,coeff_neg]
private def g3 : Poly :=
  3513712 * X + 13871120 * X^3 + 19233037 * X^5 + 11480072 * X^7 + 3237725 * X^9 + 276040 *
    X^11 + (-100521) * X^13 + (-83808) * X^15 + (-8241) * X^17
private lemma g3Deg : g3.natDegree = 17 := by unfold g3; compute_degree!
private lemma g3Lead : g3.coeff 17 = (-8241:ℚ) := by
  norm_num [g3,coeff_add,coeff_mul_X_pow,coeff_mul_X,coeff_X_pow,coeff_C,coeff_X,coeff_neg]
private def g4 : Poly :=
  16877568 + 65298880 * X^2 + 86051948 * X^4 + 44848057 * X^6 + 8968859 * X^8 +
    (-594358) * X^10 + (-542030) * X^12 + (-343827) * X^14 + 19863 * X^16
private lemma g4Deg : g4.natDegree = 16 := by unfold g4; compute_degree!
private lemma g4Lead : g4.coeff 16 = 19863 := by
  norm_num [g4,coeff_add,coeff_mul_X_pow,coeff_mul_X,coeff_X_pow,coeff_C,coeff_X,coeff_neg]
private def g5 : Poly :=
  5355920496 * X + 20862823760 * X^3 + 27978972241 * X^5 + 15323628407 * X^7 + 3544187146 *
    X^9 + 14996878 * X^11 + (-165731227) * X^13 + (-115337349) * X^15
private lemma g5Deg : g5.natDegree = 15 := by unfold g5; compute_degree!
private lemma g5Lead : g5.coeff 15 = (-115337349:ℚ) := by
  norm_num [g5,coeff_add,coeff_mul_X_pow,coeff_mul_X,coeff_X_pow,coeff_C,coeff_X,coeff_neg]
private def g6 : Poly :=
  19684240896 + 77233591804 * X^2 + 104552459521 * X^4 + 57925841603 * X^6 + 13538179546 *
    X^8 + 18672018 * X^10 + (-629155243) * X^12 + (-434292097) * X^14
private lemma g6Deg : g6.natDegree = 14 := by unfold g6; compute_degree!
private lemma g6Lead : g6.coeff 14 = (-434292097:ℚ) := by
  norm_num [g6,coeff_add,coeff_mul_X_pow,coeff_mul_X,coeff_X_pow,coeff_C,coeff_X,coeff_neg]
private def g7 : Poly :=
  6310124779236 * X + 17290637477383 * X^3 + 10448914121741 * X^5 + (-2954496438506) * X^7 +
    (-2519854024114) * X^9 + 493820178803 * X^11 + 66757558321 * X^13
private lemma g7Deg : g7.natDegree = 13 := by unfold g7; compute_degree!
private lemma g7Lead : g7.coeff 13 = 66757558321 := by
  norm_num [g7,coeff_add,coeff_mul_X_pow,coeff_mul_X,coeff_X_pow,coeff_C,coeff_X,coeff_neg]
private def g8 : Poly :=
  12817451197632 + 77021093560852 * X^2 + 141324220031459 * X^4 + 81981051482380 * X^6 +
    (-3700067474782) * X^8 + (-10662153017560) * X^10 + 1682187092851 * X^12
private lemma g8Deg : g8.natDegree = 12 := by unfold g8; compute_degree!
private lemma g8Lead : g8.coeff 12 = 1682187092851 := by
  norm_num [g8,coeff_add,coeff_mul_X_pow,coeff_mul_X,coeff_X_pow,coeff_C,coeff_X,coeff_neg]
private def g9 : Poly :=
  202444988694292 * X + 496704498527423 * X^3 + 168910450964956 * X^5 + (-216628200162358) *
    X^7 + (-82807605623176) * X^9 + 31997338618639 * X^11
private lemma g9Deg : g9.natDegree = 11 := by unfold g9; compute_degree!
private lemma g9Lead : g9.coeff 11 = 31997338618639 := by
  norm_num [g9,coeff_add,coeff_mul_X_pow,coeff_mul_X,coeff_X_pow,coeff_C,coeff_X,coeff_neg]
private def g10 : Poly :=
  4735606115558572 + 24524385191086629 * X^2 + 42566532735736792 * X^4 + 27008286929590546 *
    X^6 + 2840696897659940 * X^8 + (-2330858884475871) * X^10
private lemma g10Deg : g10.natDegree = 10 := by unfold g10; compute_degree!
private lemma g10Lead : g10.coeff 10 = (-2330858884475871:ℚ) := by
  norm_num [g10,coeff_add,coeff_mul_X_pow,coeff_mul_X,coeff_X_pow,coeff_C,coeff_X,coeff_neg]
private def g11 : Poly :=
  33280915391287840 * X + 103701013398438339 * X^3 + 93731595360402739 * X^5 +
    19179768168861601 * X^7 + (-5451712550945911) * X^9
private lemma g11Deg : g11.natDegree = 9 := by unfold g11; compute_degree!
private lemma g11Lead : g11.coeff 9 = (-5451712550945911:ℚ) := by
  norm_num [g11,coeff_add,coeff_mul_X_pow,coeff_mul_X,coeff_X_pow,coeff_C,coeff_X,coeff_neg]
private def g12 : Poly :=
  21806850203783644 + 47408318899500153 * X^2 + (-8152643955352799) * X^4 +
    (-60168606281895341) * X^6 + (-24679983423601417) * X^8
private lemma g12Deg : g12.natDegree = 8 := by unfold g12; compute_degree!
private lemma g12Lead : g12.coeff 8 = (-24679983423601417:ℚ) := by
  norm_num [g12,coeff_add,coeff_mul_X_pow,coeff_mul_X,coeff_X_pow,coeff_C,coeff_X,coeff_neg]
private def g13 : Poly :=
  75346449103531369 * X + 246784863279900345 * X^3 + 252883186841598403 * X^5 +
    85953112804612827 * X^7
private lemma g13Deg : g13.natDegree = 7 := by unfold g13; compute_degree!
private lemma g13Lead : g13.coeff 7 = 85953112804612827 := by
  norm_num [g13,coeff_add,coeff_mul_X_pow,coeff_mul_X,coeff_X_pow,coeff_C,coeff_X,coeff_neg]
private def g14 : Poly :=
  85953112804612827 + 272136582848563291 * X^2 + 247165508041056393 * X^4 + 49043023009737601 * X^6
private lemma g14Deg : g14.natDegree = 6 := by unfold g14; compute_degree!
private lemma g14Lead : g14.coeff 6 = 49043023009737601 := by
  norm_num [g14,coeff_add,coeff_mul_X_pow,coeff_mul_X,coeff_X_pow,coeff_C,coeff_X,coeff_neg]
private def g15 : Poly :=
  (-9351505378708655) * X + (-28585692506884746) * X^3 + (-22392865635390839) * X^5
private lemma g15Deg : g15.natDegree = 5 := by unfold g15; compute_degree!
private lemma g15Lead : g15.coeff 5 = (-22392865635390839:ℚ) := by
  norm_num [g15,coeff_add,coeff_mul_X_pow,coeff_mul_X,coeff_X_pow,coeff_C,coeff_X,coeff_neg]
private def g16 : Poly :=
  22392865635390839 + 65562393924564922 * X^2 + 48082205531016703 * X^4
private lemma g16Deg : g16.natDegree = 4 := by unfold g16; compute_degree!
private lemma g16Lead : g16.coeff 4 = 48082205531016703 := by
  norm_num [g16,coeff_add,coeff_mul_X_pow,coeff_mul_X,coeff_X_pow,coeff_C,coeff_X,coeff_neg]
private def g17 : Poly :=
  515724516247 * X + 932563041565 * X^3
private lemma g17Deg : g17.natDegree = 3 := by unfold g17; compute_degree!
private lemma g17Lead : g17.coeff 3 = 932563041565 := by
  norm_num [g17,coeff_add,coeff_mul_X_pow,coeff_mul_X,coeff_X_pow,coeff_C,coeff_X,coeff_neg]
private def g18 : Poly :=
  932563041565 + 1623012163551 * X^2
private lemma g18Deg : g18.natDegree = 2 := by unfold g18; compute_degree!
private lemma g18Lead : g18.coeff 2 = 1623012163551 := by
  norm_num [g18,coeff_add,coeff_mul_X_pow,coeff_mul_X,coeff_X_pow,coeff_C,coeff_X,coeff_neg]
private def g19 : Poly :=
  (-1) * X
private lemma g19Deg : g19.natDegree = 1 := by unfold g19; compute_degree!
private lemma g19Lead : g19.coeff 1 = (-1:ℚ) := by
  norm_num [g19,coeff_add,coeff_mul_X_pow,coeff_mul_X,coeff_X_pow,coeff_C,coeff_X,coeff_neg]
private def g20 : Poly :=
  1
private lemma g20Deg : g20.natDegree = 0 := by unfold g20; compute_degree!
private lemma g20Lead : g20.coeff 0 = 1 := by
  norm_num [g20,coeff_add,coeff_mul_X_pow,coeff_mul_X,coeff_X_pow,coeff_C,coeff_X,coeff_neg]
private lemma gR19 :
    g19.resultant g20 1 0 =
      1 := by
  rw [Polynomial.resultant_zero_right_deg,g20Lead]; norm_num
private def gQ18 : Poly := (-1623012163551) * X
private lemma gR18 :
    g18.resultant g19 2 1 =
      932563041565 := by
  have h : g18 = C 932563041565 * g20 + g19 * gQ18 := by
    apply Polynomial.funext; intro x; norm_num [g18,g19,gQ18,g20,eval_ofNat]; ring
  have qd0 : gQ18.natDegree≤1 := by unfold gQ18; compute_degree
  have qd : gQ18.natDegree + 1≤2 := by omega
  rw [h,Polynomial.resultant_add_mul_left _ _ _ _ _ qd (le_of_eq g19Deg),
    Polynomial.resultant_C_mul_left]
  rw [show 2 = 0 + 2 by decide,Polynomial.resultant_add_left_deg _ _ _ _ _ (le_of_eq g20Deg),
    g19Lead,Polynomial.resultant_comm g20 g19 0 1,gR19]; norm_num
private def gQ17 : Poly := C (932563041565 / 1623012163551:ℚ) * X
private lemma gR17 :
    g17.resultant g18 3 2 =
      ((993930019 * 10^24 + 662231569886071646891837) * 10^24 + 720099234528192192040960) := by
  have h : g17 = C (32646663582627596936128 / 1623012163551:ℚ) * g19 + g18 * gQ17 := by
    apply Polynomial.funext; intro x; norm_num [g17,g18,gQ17,g19,eval_ofNat]; ring
  have qd0 : gQ17.natDegree≤1 := by unfold gQ17; compute_degree
  have qd : gQ17.natDegree + 2≤3 := by omega
  rw [h,Polynomial.resultant_add_mul_left _ _ _ _ _ qd (le_of_eq g18Deg),
    Polynomial.resultant_C_mul_left]
  rw [show 3 = 1 + 2 by decide,Polynomial.resultant_add_left_deg _ _ _ _ _ (le_of_eq g19Deg),
    g18Lead,Polynomial.resultant_comm g19 g18 1 2,gR18]; norm_num
private def gQ16 : Poly := C (48082205531016703 / 932563041565:ℚ) * X
private lemma gR16 :
    g16.resultant g17 4 3 =
      (((11967588023171877595134 * 10^24 + 689508663679863624410151) * 10^24 +
        658404352846080911013393) * 10^24 + 243049152303012084740096) := by
  have h : g16 = C (22392865635390839 / 932563041565:ℚ) * g18 + g17 * gQ16 := by
    apply Polynomial.funext; intro x; norm_num [g16,g17,gQ16,g18,eval_ofNat]; ring
  have qd0 : gQ16.natDegree≤1 := by unfold gQ16; compute_degree
  have qd : gQ16.natDegree + 3≤4 := by omega
  rw [h,Polynomial.resultant_add_mul_left _ _ _ _ _ qd (le_of_eq g17Deg),
    Polynomial.resultant_C_mul_left]
  rw [show 4 = 2 + 2 by decide,Polynomial.resultant_add_left_deg _ _ _ _ _ (le_of_eq g18Deg),
    g17Lead,Polynomial.resultant_comm g18 g17 2 3,gR17]; norm_num
private def gQ15 : Poly := C (-22392865635390839 / 48082205531016703:ℚ) * X
private lemma gR15 :
    g15.resultant g16 5 4 =
      (((((526825281034319444898 * 10^24 + 278141776878794025391354) * 10^24 +
        514852439025404041966828) * 10^24 + 255183579686432660190978) * 10^24 +
          236609155954169594523338) * 10^24 + 72660651723142677397504) := by
  have h : g15 = C (100440111123942606848 / 48082205531016703:ℚ) * g17 + g16 * gQ15 := by
    apply Polynomial.funext; intro x; norm_num [g15,g16,gQ15,g17,eval_ofNat]; ring
  have qd0 : gQ15.natDegree≤1 := by unfold gQ15; compute_degree
  have qd : gQ15.natDegree + 4≤5 := by omega
  rw [h,Polynomial.resultant_add_mul_left _ _ _ _ _ qd (le_of_eq g16Deg),
    Polynomial.resultant_C_mul_left]
  rw [show 5 = 3 + 2 by decide,Polynomial.resultant_add_left_deg _ _ _ _ _ (le_of_eq g17Deg),
    g16Lead,Polynomial.resultant_comm g17 g16 3 4,gR16]; norm_num
private def gQ14 : Poly := C (-49043023009737601 / 22392865635390839:ℚ) * X
private lemma gR14 :
    g14.resultant g15 6 5 =
      (((((((220112968 * 10^24 + 908465179167057989735343) * 10^24 +
        730164753235547071068264) * 10^24 + 784461632303334458140975) * 10^24 +
          94731384050679237799190) * 10^24 + 104017098068049225266186) * 10^24 +
            906289191412081646944015) * 10^24 + 30433699575158131392512) := by
  have h : g14 = C (85953112804612827 / 22392865635390839:ℚ) * g16 + g15 * gQ14 := by
    apply Polynomial.funext; intro x; norm_num [g14,g15,gQ14,g16,eval_ofNat]; ring
  have qd0 : gQ14.natDegree≤1 := by unfold gQ14; compute_degree
  have qd : gQ14.natDegree + 5≤6 := by omega
  rw [h,Polynomial.resultant_add_mul_left _ _ _ _ _ qd (le_of_eq g15Deg),
    Polynomial.resultant_C_mul_left]
  rw [show 6 = 4 + 2 by decide,Polynomial.resultant_add_left_deg _ _ _ _ _ (le_of_eq g16Deg),
    g15Lead,Polynomial.resultant_comm g16 g15 4 5,gR15]; norm_num
private def gQ13 : Poly := C (85953112804612827 / 49043023009737601:ℚ) * X
private lemma gR13 :
    g13.resultant g14 7 6 =
      ((((((((144253307845204032254953 * 10^24 + 976718080942451507710565) * 10^24 +
        719483068045404370427752) * 10^24 + 265421346797637217236359) * 10^24 +
          365558821919341877388674) * 10^24 + 575433289227947908607537) * 10^24 +
            332846894898818530914031) * 10^24 + 280977550538541199082550) * 10^24 +
            301956962492207488565248) := by
  have h : g13 = C (394879734777622672 / 49043023009737601:ℚ) * g15 + g14 * gQ13 := by
    apply Polynomial.funext; intro x; norm_num [g13,g14,gQ13,g15,eval_ofNat]; ring
  have qd0 : gQ13.natDegree≤1 := by unfold gQ13; compute_degree
  have qd : gQ13.natDegree + 6≤7 := by omega
  rw [h,Polynomial.resultant_add_mul_left _ _ _ _ _ qd (le_of_eq g14Deg),
    Polynomial.resultant_C_mul_left]
  rw [show 7 = 5 + 2 by decide,Polynomial.resultant_add_left_deg _ _ _ _ _ (le_of_eq g15Deg),
    g14Lead,Polynomial.resultant_comm g15 g14 5 6,gR14]; norm_num
private def gQ12 : Poly := C (-24679983423601417 / 85953112804612827:ℚ) * X
private lemma gR12 :
    g12.resultant g13 8 7 =
      ((((((((((72105 * 10^24 + 487291245552287149810609) * 10^24 + 110138033215906206211512)
        * 10^24 + 910532403304573236856511) * 10^24 + 863220843089491710206354) * 10^24 +
          407111898767700327543456) * 10^24 + 853527546144025538420820) * 10^24 +
            954626030266318796385814) * 10^24 + 680752479770263137444669) * 10^24 +
            606869624332809654381223) * 10^24 + 27015445933520842653696) := by
  have h : g12 = C (21806850203783644 / 85953112804612827:ℚ) * g14 + g13 * gQ12 := by
    apply Polynomial.funext; intro x; norm_num [g12,g13,gQ12,g14,eval_ofNat]; ring
  have qd0 : gQ12.natDegree≤1 := by unfold gQ12; compute_degree
  have qd : gQ12.natDegree + 7≤8 := by omega
  rw [h,Polynomial.resultant_add_mul_left _ _ _ _ _ qd (le_of_eq g13Deg),
    Polynomial.resultant_C_mul_left]
  rw [show 8 = 6 + 2 by decide,Polynomial.resultant_add_left_deg _ _ _ _ _ (le_of_eq g14Deg),
    g13Lead,Polynomial.resultant_comm g14 g13 6 7,gR13]; norm_num
private def gQ11 : Poly := C (5451712550945911 / 24679983423601417:ℚ) * X
private lemma gR11 :
    g11.resultant g12 9 8 =
      (((((((((((18218260759 * 10^24 + 899333389826099751138139) * 10^24 +
        436379776810641705268855) * 10^24 + 937376950351626131384468) * 10^24 +
          501044712636275331307858) * 10^24 + 6512519634688206155016) * 10^24 +
            940682549388702465665853) * 10^24 + 968350629540297776497037) * 10^24 +
            23634445524293527456515) * 10^24 + 287887593439134786205870) * 10^24 +
            916207926556583511167549) * 10^24 + 83207836644936635121664) := by
  have h : g11 = C (9323435537903484 / 24679983423601417:ℚ) * g13 + g12 * gQ11 := by
    apply Polynomial.funext; intro x; norm_num [g11,g12,gQ11,g13,eval_ofNat]; ring
  have qd0 : gQ11.natDegree≤1 := by unfold gQ11; compute_degree
  have qd : gQ11.natDegree + 8≤9 := by omega
  rw [h,Polynomial.resultant_add_mul_left _ _ _ _ _ qd (le_of_eq g12Deg),
    Polynomial.resultant_C_mul_left]
  rw [show 9 = 7 + 2 by decide,Polynomial.resultant_add_left_deg _ _ _ _ _ (le_of_eq g13Deg),
    g12Lead,Polynomial.resultant_comm g13 g12 7 8,gR12]; norm_num
private def gQ10 : Poly := C (2330858884475871 / 5451712550945911:ℚ) * X
private lemma gR10 :
    g10.resultant g11 10 9 =
      ((((((((((((581589428276 * 10^24 + 936582683729850787371456) * 10^24 +
        451203853649174767802521) * 10^24 + 597033407409476345804574) * 10^24 +
          547576234591394148523201) * 10^24 + 753539420203940920698985) * 10^24 +
            317648090047159786891390) * 10^24 + 125605514159260110729099) * 10^24 +
            997883650880192782207885) * 10^24 + 445140860794528151149555) * 10^24 +
            129197210355511354708586) * 10^24 + 970715002079505176805458) * 10^24 +
            597977061263209201139712) := by
  have h : g10 = C (1183901528889643 / 5451712550945911:ℚ) * g12 + g11 * gQ10 := by
    apply Polynomial.funext; intro x; norm_num [g10,g11,gQ10,g12,eval_ofNat]; ring
  have qd0 : gQ10.natDegree≤1 := by unfold gQ10; compute_degree
  have qd : gQ10.natDegree + 9≤10 := by omega
  rw [h,Polynomial.resultant_add_mul_left _ _ _ _ _ qd (le_of_eq g11Deg),
    Polynomial.resultant_C_mul_left]
  rw [show 10 = 8 + 2 by decide,Polynomial.resultant_add_left_deg _ _ _ _ _ (le_of_eq g12Deg),
    g11Lead,Polynomial.resultant_comm g12 g11 8 9,gR11]; norm_num
private def gQ9 : Poly := C (-31997338618639 / 2330858884475871:ℚ) * X
private lemma gR9 :
    g9.resultant g10 11 10 =
      ((((((((((((3549658212858626009575 * 10^24 + 248377014960078616725234) * 10^24 +
        689137254494050226009863) * 10^24 + 65981014222952448587795) * 10^24 +
          454150089286344420468231) * 10^24 + 707157884055892935563243) * 10^24 +
            793526390607888720802397) * 10^24 + 113293465152387717555054) * 10^24 +
            237021009699020793367368) * 10^24 + 326630631228962586261975) * 10^24 +
            4181724779799999443643) * 10^24 + 621778641153457959324942) * 10^24 +
            318137546494821628116992) := by
  have h : g9 = C (18731380601476 / 2330858884475871:ℚ) * g11 + g10 * gQ9 := by
    apply Polynomial.funext; intro x; norm_num [g9,g10,gQ9,g11,eval_ofNat]; ring
  have qd0 : gQ9.natDegree≤1 := by unfold gQ9; compute_degree
  have qd : gQ9.natDegree + 10≤11 := by omega
  rw [h,Polynomial.resultant_add_mul_left _ _ _ _ _ qd (le_of_eq g10Deg),
    Polynomial.resultant_C_mul_left]
  rw [show 11 = 9 + 2 by decide,Polynomial.resultant_add_left_deg _ _ _ _ _ (le_of_eq g11Deg),
    g10Lead,Polynomial.resultant_comm g11 g10 9 10,gR10]; norm_num
private def gQ8 : Poly := C (1682187092851 / 31997338618639:ℚ) * X
private lemma gR8 :
    g8.resultant g9 12 11 =
      ((((((((((((207539779293457260482 * 10^24 + 113087461430492880888003) * 10^24 +
        209722610360459826985547) * 10^24 + 110570460336527353404549) * 10^24 +
          214130134560903477696705) * 10^24 + 7651025073335634738008) * 10^24 +
            317820490617555005048334) * 10^24 + 581660293011890477853906) * 10^24 +
            453476053193493193011243) * 10^24 + 102513471931104882289153) * 10^24 +
            779441906013935802621739) * 10^24 + 694535702497711759177110) * 10^24 +
            825786905463408811835392) := by
  have h : g8 = C (86604399984 / 31997338618639:ℚ) * g10 + g9 * gQ8 := by
    apply Polynomial.funext; intro x; norm_num [g8,g9,gQ8,g10,eval_ofNat]; ring
  have qd0 : gQ8.natDegree≤1 := by unfold gQ8; compute_degree
  have qd : gQ8.natDegree + 11≤12 := by omega
  rw [h,Polynomial.resultant_add_mul_left _ _ _ _ _ qd (le_of_eq g9Deg),
    Polynomial.resultant_C_mul_left]
  rw [show 12 = 10 + 2 by decide,Polynomial.resultant_add_left_deg _ _ _ _ _
    (le_of_eq g10Deg),g9Lead,Polynomial.resultant_comm g10 g9 10 11,gR9]; norm_num
private def gQ7 : Poly := C (1804258333 / 45464516023:ℚ) * X
private lemma gR7 :
    g7.resultant g8 13 12 =
      (((((((((((((180 * 10^24 + 142941059903133396475163) * 10^24 +
        618371298679880577192283) * 10^24 + 658742199116812118572166) * 10^24 +
          514925277101784805070348) * 10^24 + 320715252114053506920993) * 10^24 +
            222650855123981818609760) * 10^24 + 809604401331365071946965) * 10^24 +
            754809759003130941621826) * 10^24 + 453116124240299193683520) * 10^24 +
            108336572760593147116752) * 10^24 + 199671321463023604241700) * 10^24 +
            394954605283676576555137) * 10^24 + 743719768413791229837312) := by
  have h : g7 = C (1302876291 / 45464516023:ℚ) * g9 + g8 * gQ7 := by
    apply Polynomial.funext; intro x; norm_num [g7,g8,gQ7,g9,eval_ofNat]; ring
  have qd0 : gQ7.natDegree≤1 := by unfold gQ7; compute_degree
  have qd : gQ7.natDegree + 12≤13 := by omega
  rw [h,Polynomial.resultant_add_mul_left _ _ _ _ _ qd (le_of_eq g8Deg),
    Polynomial.resultant_C_mul_left]
  rw [show 13 = 11 + 2 by decide,Polynomial.resultant_add_left_deg _ _ _ _ _ (le_of_eq g9Deg),
    g8Lead,Polynomial.resultant_comm g9 g8 11 12,gR8]; norm_num
private def gQ6 : Poly := C (-434292097 / 66757558321:ℚ) * X
private lemma gR6 :
    g6.resultant g7 14 13 =
      ((((((((((((212196941716 * 10^24 + 6915474237265750680767) * 10^24 +
        241796255767954722320889) * 10^24 + 95519999271967809257901) * 10^24 +
          216931459865643428977869) * 10^24 + 986782517534154977421148) * 10^24 +
            790351971340910189422491) * 10^24 + 366737193333076331641206) * 10^24 +
            530633628448728275795198) * 10^24 + 9959213735275162227377) * 10^24 +
            418121682337732838164562) * 10^24 + 568737609568441220227696) * 10^24 +
            441567244252811483938816) := by
  have h : g6 = C (102522088 / 66757558321:ℚ) * g8 + g7 * gQ6 := by
    apply Polynomial.funext; intro x; norm_num [g6,g7,gQ6,g8,eval_ofNat]; ring
  have qd0 : gQ6.natDegree≤1 := by unfold gQ6; compute_degree
  have qd : gQ6.natDegree + 13≤14 := by omega
  rw [h,Polynomial.resultant_add_mul_left _ _ _ _ _ qd (le_of_eq g7Deg),
    Polynomial.resultant_C_mul_left]
  rw [show 14 = 12 + 2 by decide,Polynomial.resultant_add_left_deg _ _ _ _ _ (le_of_eq g8Deg),
    g7Lead,Polynomial.resultant_comm g8 g7 12 13,gR7]; norm_num
private def gQ5 : Poly := C (115337349 / 434292097:ℚ) * X
private lemma gR5 :
    g5.resultant g6 15 14 =
      ((((((((((82305441050 * 10^24 + 970510206597532087942517) * 10^24 +
        342250036722369599962032) * 10^24 + 726387582679710371039450) * 10^24 +
          122519951727774469264564) * 10^24 + 16850305251385964235225) * 10^24 +
            144770392347662432103560) * 10^24 + 21127175904980842424656) * 10^24 +
            886362491200645039631721) * 10^24 + 957114812661545582790265) * 10^24 +
            826004431265474327609344) := by
  have h : g5 = C (8828 / 434292097:ℚ) * g7 + g6 * gQ5 := by
    apply Polynomial.funext; intro x; norm_num [g5,g6,gQ5,g7,eval_ofNat]; ring
  have qd0 : gQ5.natDegree≤1 := by unfold gQ5; compute_degree
  have qd : gQ5.natDegree + 14≤15 := by omega
  rw [h,Polynomial.resultant_add_mul_left _ _ _ _ _ qd (le_of_eq g6Deg),
    Polynomial.resultant_C_mul_left]
  rw [show 15 = 13 + 2 by decide,Polynomial.resultant_add_left_deg _ _ _ _ _ (le_of_eq g7Deg),
    g6Lead,Polynomial.resultant_comm g7 g6 13 14,gR6]; norm_num
private def gQ4 : Poly := C (-2207 / 12815261:ℚ) * X
private lemma gR4 :
    g4.resultant g5 16 15 =
      (((((((((108952 * 10^24 + 300278640885670151793484) * 10^24 + 143758593495555155120702)
        * 10^24 + 484596363086217987325441) * 10^24 + 685230799987355152939918) * 10^24 +
          63299450042766401589309) * 10^24 + 87475927980016301677223) * 10^24 +
            560633528080798506012075) * 10^24 + 834278193495184771616758) * 10^24 +
            37119560421747990724608) := by
  have h : g4 = C (10988 / 12815261:ℚ) * g6 + g5 * gQ4 := by
    apply Polynomial.funext; intro x; norm_num [g4,g5,gQ4,g6,eval_ofNat]; ring
  have qd0 : gQ4.natDegree≤1 := by unfold gQ4; compute_degree
  have qd : gQ4.natDegree + 15≤16 := by omega
  rw [h,Polynomial.resultant_add_mul_left _ _ _ _ _ qd (le_of_eq g5Deg),
    Polynomial.resultant_C_mul_left]
  rw [show 16 = 14 + 2 by decide,Polynomial.resultant_add_left_deg _ _ _ _ _ (le_of_eq g6Deg),
    g5Lead,Polynomial.resultant_comm g6 g5 14 15,gR5]; norm_num
private def gQ3 : Poly := C (-2747 / 6621:ℚ) * X
private lemma gR3 :
    g3.resultant g4 17 16 =
      (((((((2097211931396251211 * 10^24 + 259170737953415557099851) * 10^24 +
        551726963543140508301666) * 10^24 + 421073063312427056705531) * 10^24 +
          572464746128106977095880) * 10^24 + 348366396488874612506686) * 10^24 +
            333303220065615423342932) * 10^24 + 775159920574649799278592) := by
  have h : g3 = C (13 / 6621:ℚ) * g5 + g4 * gQ3 := by
    apply Polynomial.funext; intro x; norm_num [g3,g4,gQ3,g5,eval_ofNat]; ring
  have qd0 : gQ3.natDegree≤1 := by unfold gQ3; compute_degree
  have qd : gQ3.natDegree + 16≤17 := by omega
  rw [h,Polynomial.resultant_add_mul_left _ _ _ _ _ qd (le_of_eq g4Deg),
    Polynomial.resultant_C_mul_left]
  rw [show 17 = 15 + 2 by decide,Polynomial.resultant_add_left_deg _ _ _ _ _ (le_of_eq g5Deg),
    g4Lead,Polynomial.resultant_comm g5 g4 15 16,gR4]; norm_num
private def gQ2 : Poly := C (13 / 8241:ℚ) * X
private lemma gR2 :
    g2.resultant g3 18 17 =
      ((((((500556 * 10^24 + 994120041303608896780855) * 10^24 + 121664084962779987649783) *
        10^24 + 495681745414933287981620) * 10^24 + 856780790501670507548923) * 10^24 +
          190801452854528522402809) * 10^24 + 669222400000000000000000) := by
  have h : g2 = C (20 / 8241:ℚ) * g4 + g3 * gQ2 := by
    apply Polynomial.funext; intro x; norm_num [g2,g3,gQ2,g4,eval_ofNat]; ring
  have qd0 : gQ2.natDegree≤1 := by unfold gQ2; compute_degree
  have qd : gQ2.natDegree + 17≤18 := by omega
  rw [h,Polynomial.resultant_add_mul_left _ _ _ _ _ qd (le_of_eq g3Deg),
    Polynomial.resultant_C_mul_left]
  rw [show 18 = 16 + 2 by decide,Polynomial.resultant_add_left_deg _ _ _ _ _ (le_of_eq g4Deg),
    g3Lead,Polynomial.resultant_comm g4 g3 16 17,gR3]; norm_num
private def gQ1 : Poly := C (-160 / 13:ℚ) * X
private lemma gR1 :
    g1.resultant g2 19 18 =
      (((((197196779965679565 * 10^24 + 256276116636414211013979) * 10^24 +
        473742593726071631617179) * 10^24 + 325978620368666855886991) * 10^24 +
          413931151068921779826365) * 10^24 + 929881600000000000000000) := by
  have h : g1 = C (2 / 13:ℚ) * g3 + g2 * gQ1 := by
    apply Polynomial.funext; intro x; norm_num [g1,g2,gQ1,g3,eval_ofNat]; ring
  have qd0 : gQ1.natDegree≤1 := by unfold gQ1; compute_degree
  have qd : gQ1.natDegree + 18≤19 := by omega
  rw [h,Polynomial.resultant_add_mul_left _ _ _ _ _ qd (le_of_eq g2Deg),
    Polynomial.resultant_C_mul_left]
  rw [show 19 = 17 + 2 by decide,Polynomial.resultant_add_left_deg _ _ _ _ _ (le_of_eq g3Deg),
    g2Lead,Polynomial.resultant_comm g3 g2 17 18,gR2]; norm_num
private def gQ0 : Poly := C (1 / 20:ℚ) * X
private lemma gR0 :
    g0.resultant g1 20 19 =
      (((((504 * 10^24 + 823756712139687056066858) * 10^24 + 589220380195787452781039) *
        10^24 + 938743376939979074505268) * 10^24 + 143787151070698019663746) * 10^24 +
          736439756355496780496896) := by
  have h : g0 = C (1 / 10:ℚ) * g2 + g1 * gQ0 := by
    apply Polynomial.funext; intro x; norm_num [g0,g1,gQ0,g2,eval_ofNat]; ring
  have qd0 : gQ0.natDegree≤1 := by unfold gQ0; compute_degree
  have qd : gQ0.natDegree + 19≤20 := by omega
  rw [h,Polynomial.resultant_add_mul_left _ _ _ _ _ qd (le_of_eq g1Deg),
    Polynomial.resultant_C_mul_left]
  rw [show 20 = 18 + 2 by decide,Polynomial.resultant_add_left_deg _ _ _ _ _ (le_of_eq g2Deg),
    g1Lead,Polynomial.resultant_comm g2 g1 18 19,gR1]; norm_num
private lemma gDer : g0.derivative = g1 := by
  simp [g0,g1,derivative_add,derivative_mul,derivative_pow,derivative_ofNat,map_ofNat]; ring
private lemma gDisc : g0.discr = (((((63 * 10^24 + 102969589017460882008357) * 10^24 +
    323652547524473431597629) * 10^24 + 992342922117497384313158) * 10^24 +
      517973393883837252457968) * 10^24 + 342054969544437097562112) := by
  have pos : 0<g0.degree := Polynomial.natDegree_pos_iff_degree_pos.mp (by rw [g0Deg]; decide)
  have h := Polynomial.resultant_deriv pos
  rw [g0Deg,gDer,show 20 - 1 = 19 by decide,gR0,Polynomial.leadingCoeff,g0Deg,g0Lead] at h
  norm_num at h ⊢; linarith
private lemma gSep : g0.Separable := by
  change IsCoprime g0 g0.derivative
  by_contra h; have z := Polynomial.resultant_eq_zero_iff.mpr ⟨Or.inl (fun e => by
      have h := g0Deg; rw [e] at h; simp at h),h⟩
  change g0.resultant g0.derivative g0.natDegree g0.derivative.natDegree = 0 at z
  rw [g0Deg,gDer,g1Deg,gR0] at z; norm_num at z
/-- The degree - ten polynomial defining the two nontrivial quotients. -/
public def P {R : Type*} [CommRing R] (x : R) : R :=
  4096 + 18224 * x + 28840 * x^2 + 19883 * x^3 + 6646 * x^4 + 733 * x^5 + (-220) * x^6 +
    (-331) * x^7 + (-42) * x^8 + (-13) * x^9 + 8 * x^10
private lemma interval (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (one : a + b = 1) :
0<P (0 + a) ∧
    0<P (1 + a) ∧
    0<P (2 + a) ∧
    0<P (3 + a) := by
  have e0 : P (0 + a) = 4096 * b^10 + 59184 * a^1 * b^9 + 377176 * a^2 * b^8 + 1398187 * a^3
    * b^7 + 3344323 * a^4 * b^6 + 5401608 * a^5 * b^5 + 5974224 * a^6 * b^4 + 4472320 * a^7 *
      b^3 + 2170112 * a^8 * b^2 + 616448 * a^9 * b^1 + 77824 * a^10 := by
    have bq : b = 1 - a := by linarith
    rw [bq]; unfold P; ring
  have pos0 : 0<P (0 + a) := by
    rw [e0]; rcases lt_or_eq_of_le ha with h|h
    · positivity
    · have h1 : b = 1 := by linarith
      rw [←h,h1]; norm_num
  have e1 : P (1 + a) = 77824 * b^10 + 940032 * a^1 * b^9 + 5082368 * a^2 * b^8 + 16192000 *
    a^3 * b^7 + 33649872 * a^4 * b^6 + 47637944 * a^5 * b^5 + 46493747 * a^6 * b^4 + 30861613
      * a^7 * b^3 + 13318686 * a^8 * b^2 + 3369996 * a^9 * b^1 + 379096 * a^10 := by
    have bq : b = 1 - a := by linarith
    rw [bq]; unfold P; ring
  have pos1 : 0<P (1 + a) := by
    rw [e1]; rcases lt_or_eq_of_le ha with h|h
    · positivity
    · have h1 : b = 1 := by linarith
      rw [←h,h1]; norm_num
  have e2 : P (2 + a) = 379096 * b^10 + 4211924 * a^1 * b^9 + 20896038 * a^2 * b^8 + 60890099
    * a^3 * b^7 + 115249245 * a^4 * b^6 + 147801064 * a^5 * b^5 + 129798300 * a^6 * b^4 +
      76886832 * a^7 * b^3 + 29316784 * a^8 * b^2 + 6477824 * a^9 * b^1 + 628288 * a^10 := by
    have bq : b = 1 - a := by linarith
    rw [bq]; unfold P; ring
  have pos2 : 0<P (2 + a) := by
    rw [e2]; rcases lt_or_eq_of_le ha with h|h
    · positivity
    · have h1 : b = 1 := by linarith
      rw [←h,h1]; norm_num
  have e3 : P (3 + a) = 628288 * b^10 + 6087936 * a^1 * b^9 + 25807792 * a^2 * b^8 + 62531536
    * a^3 * b^7 + 94812412 * a^4 * b^6 + 92425128 * a^5 * b^5 + 57226077 * a^6 * b^4 +
      21562165 * a^7 * b^3 + 4834796 * a^8 * b^2 + 869504 * a^9 * b^1 + 166912 * a^10 := by
    have bq : b = 1 - a := by linarith
    rw [bq]; unfold P; ring
  have pos3 : 0<P (3 + a) := by
    rw [e3]; rcases lt_or_eq_of_le ha with h|h
    · positivity
    · have h1 : b = 1 := by linarith
      rw [←h,h1]; norm_num
  exact ⟨pos0,pos1,pos2,pos3⟩
private lemma positive (u : ℝ) (h : 0 ≤ u) : 0<P u := by
  by_cases a : u≤1
  · simpa using (interval u (1 - u) h (by linarith) (by ring)).1
  by_cases b : u≤2
  · simpa using (interval (u - 1) (2 - u) (by linarith) (by linarith) (by ring)).2.1
  by_cases c : u≤3
  · simpa using (interval (u - 2) (3 - u) (by linarith) (by linarith) (by ring)).2.2.1
  by_cases d : u≤4
  · simpa using (interval (u - 3) (4 - u) (by linarith) (by linarith) (by ring)).2.2.2
  let v := u - 4; have hv : 0≤v := by dsimp [v]; linarith
  have eq : P u = 166912 + 799616 * v^1 + 4520300 * v^2 + 5843499 * v^3 + 3678394 * v^4 +
    1378765 * v^5 + 331888 * v^6 + 52277 * v^7 + 5250 * v^8 + 307 * v^9 + 8 * v^10 := by
      dsimp [v,P]; ring
  rw [eq]; positivity
/-- The original double cover in affine coordinates. -/
public def On {L : Type*} [Field L] (r s : L) := s^2= -P (r^2)
/-- The two quotient curves, distinguished by the extra factor u. -/
public def Quot {L : Type*} [Field L] (tw : Bool) (u w : L) := w^2= -(if tw then u else 1) * P u
/-- The two quotient morphisms on affine charts. -/
public def proj {L : Type*} [Field L] (tw : Bool) (r s : L) := (r^2,if tw then r * s else s)
private lemma maps {L : Type*} [Field L] (r s : L) (h : On r s) (b : Bool) : Quot b
    (proj b r s).1 (proj b r s).2 := by
      cases b <;> dsimp [proj,Quot] <;> dsimp [On] at h <;> simp [mul_pow,h]
private lemma same {L : Type*} [Field L] (b : Bool) (r s R S : L) (nz : r ≠ 0) :
    proj b R S = proj b r s ↔ (R = r ∧ S = s) ∨ (R= -r ∧ S = (if b then -s else s)) := by
  cases b <;> simp only [proj,ite_true,Prod.mk.injEq,sq_eq_sq_iff_eq_or_eq_neg]
  · tauto
  · constructor
    · rintro ⟨h|h,k⟩
      · left; subst R; exact ⟨rfl,mul_left_cancel₀ nz k⟩
      · right; subst R; refine ⟨rfl,?_⟩; apply mul_left_cancel₀ nz; linear_combination -k
    · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> simp
/-- The common quotient field with coordinate u. -/
public abbrev Base := RatFunc ℚ
private abbrev U : Base := RatFunc.X
/-- The radicand on the common u - line. -/
@[expose] public def minusP : Base := algebraMap Poly Base (-p0)
private lemma noSquare (h : Poly) (lc : h.leadingCoeff < 0) (x : Base) : x ^ 2 ≠ algebraMap Poly
    Base h := by
  intro eq; have nd := RatFunc.algebraMap_ne_zero x.denom_ne_zero
  have e : x.num^2 = h * x.denom^2 := by
    apply RatFunc.algebraMap_injective ℚ; rw [map_mul,map_pow,map_pow,←eq]
    have e := (div_eq_iff nd).mp x.num_div_denom
    rw [e,mul_pow]
  have coeff := congrArg Polynomial.leadingCoeff e
  rw [leadingCoeff_pow,leadingCoeff_mul,leadingCoeff_pow] at coeff
  have dn := Polynomial.leadingCoeff_ne_zero.mpr x.denom_ne_zero
  nlinarith [mul_neg_of_neg_of_pos lc (sq_pos_of_ne_zero dn),sq_nonneg x.num.leadingCoeff]
@[expose] public local instance nonSqU : Fact (¬IsSquare (RatFunc.X : Base)) := ⟨by
  rintro ⟨x,e⟩; have nz : x≠0 := fun h => RatFunc.X_ne_zero (e.trans (by rw [h,zero_mul]))
  have k := congrArg RatFunc.intDegree e
  rw [RatFunc.intDegree_X,RatFunc.intDegree_mul nz nz] at k; omega⟩
/-- The rational r - line, expressed as the quadratic extension by r² = u. -/
public abbrev RLine := QuadraticAlgebra Base (RatFunc.X:Base) 0
private lemma lead : p0.leadingCoeff = 8 := by rw [Polynomial.leadingCoeff,p0Deg,p0Lead]
private lemma nsP (x : RLine) : x^2≠algebraMap Base RLine minusP := by
  intro eq; have im := congrArg QuadraticAlgebra.im eq; have re := congrArg QuadraticAlgebra.re eq
  simp only [sq,QuadraticAlgebra.im_mul,QuadraticAlgebra.re_mul,zero_mul,add_zero,
    QuadraticAlgebra.algebraMap_im,QuadraticAlgebra.algebraMap_re] at im re
  have v : x.re * x.im = 0 := by linear_combination im / 2
  rcases mul_eq_zero.mp v with h|h
  · rw [h,zero_mul,zero_add] at re
    have neg : (-X * p0).leadingCoeff<0 := by
      rw [leadingCoeff_mul,leadingCoeff_neg,leadingCoeff_X,lead]; norm_num
    apply noSquare (-X * p0) neg (U * x.im)
    have base : algebraMap Poly Base (-X * p0) = U * minusP := by simp [U,minusP]
    rw [base,←re]; ring
  · simp only [h,mul_zero,add_zero] at re
    exact noSquare (-p0) (by rw [leadingCoeff_neg,lead]; norm_num) x.re (by rw [sq]; exact re)
/-- The ordinate extension by the square root of −P(u). -/
@[expose] public def coeff : RLine := algebraMap Base RLine minusP
public local instance nonSqP : Fact (¬IsSquare coeff) := ⟨by
  rintro ⟨x,h⟩; apply nsP x; rw [sq]; exact h.symm⟩
public abbrev K := QuadraticAlgebra RLine coeff 0

private def j : Base→+*K := (algebraMap RLine K).comp (algebraMap Base RLine)
public noncomputable local instance algebra : Algebra Base K :=
  ((algebraMap RLine K).comp (algebraMap Base RLine)).toAlgebra
/-- Generators r and s in the degree - four extension of the common quotient field. -/
public def rGen : K := ⟨⟨0,1⟩,0⟩
/-- The ordinate s in the function field. -/
public def sGen : K := ⟨0,1⟩
private def scale (b : Bool) (x : Base) := if b then -x else x
private def act (b c : Bool) (x : K) : K := ⟨⟨x.re.re,scale b x.re.im⟩,⟨scale c x.im.re,
    scale c (scale b x.im.im)⟩⟩
private def four (a b c d : Base) : K := ⟨⟨a,b⟩,⟨c,d⟩⟩
private lemma coords (x : K) : four x.re.re x.re.im x.im.re x.im.im = x := rfl
private lemma mult (a b c d e f g h : Base) : four a b c d * four e f g h=
    four (a * e + U * b * f + minusP * (c * g + U * d * h)) (a * f + b * e + minusP *
      (c * h + d * g))
      (a * g + U * b * h + c * e + U * d * f) (a * h + b * g + c * f + d * e) := by
  apply QuadraticAlgebra.ext <;> apply QuadraticAlgebra.ext
  · change ((a * e + U * b * f) + ((minusP * c + U * 0 * d) * g + U * (minusP * d + 0 * c + 0
    * 0 * d) * h)) = a * e + U * b * f + minusP * (c * g + U * d * h); ring
  · change ((a * f + b * e + 0 * b * f) + ((minusP * c + U * 0 * d) * h + (minusP * d + 0 * c
    + 0 * 0 * d) * g + 0 * (minusP * d + 0 * c + 0 * 0 * d) * h)) = a * f + b * e + minusP *
      (c * h + d * g); ring
  · change (((a * g + U * b * h) + (c * e + U * d * f)) + ((0 * c + U * 0 * d) * g + U *
    (0 * d + 0 * c + 0 * 0 * d) * h)) = a * g + U * b * h + c * e + U * d * f; ring
  · change (((a * h + b * g + 0 * b * h) + (c * f + d * e + 0 * d * f)) + ((0 * c + U * 0 *
    d) * h + (0 * d + 0 * c + 0 * 0 * d) * g + 0 * (0 * d + 0 * c + 0 * 0 * d) * h)) = a * h
      + b * g + c * f + d * e; ring
private lemma plus (a b c d e f g h : Base) : four a b c d + four e f g h = four (a + e)
    (b + f) (c + g) (d + h) := rfl
private lemma action (a b c d : Base) (v w : Bool) : act v w (four a b c d) = four a
    (scale v b) (scale w c) (scale w (scale v d)) := rfl
private lemma same4 {a b c d e f g h : Base} (h1 : a = e) (h2 : b = f) (h3 : c = g)
    (h4 : d = h) : four a b c d = four e f g h := by subst_vars; rfl
private lemma jr (q : Base) : j q = four q 0 0 0 := rfl
private lemma rr : rGen = four 0 1 0 0 := rfl
private lemma ss : sGen = four 0 0 1 0 := rfl
/-- The sign changes of r and s as automorphisms of the function field over ℚ(u). -/
public def flip (b c : Bool) : K ≃ₐ[Base] K where
  toFun := act b c
  invFun := act b c
  left_inv x := by
    cases x with | mk x y => cases x; cases y; cases b <;> cases c <;> simp [act,scale]
  right_inv x := by
    cases x with | mk x y => cases x; cases y; cases b <;> cases c <;> simp [act,scale]
  map_add' x y := by
    rw [←coords x,←coords y]; simp only [plus,action]
    apply same4 <;> cases b <;> cases c <;> simp [scale,add_comm]
  map_mul' x y := by
    rw [←coords x,←coords y]; simp only [mult,action]
    apply same4 <;> cases b <;> cases c <;> simp [scale] <;> ring
  commutes' q := by change act b c (j q) = j q; rw [jr,action]; cases b <;> cases c <;> simp [scale]
private lemma rels : rGen^2 = j U ∧ sGen^2 = j minusP ∧ (rGen * sGen)^2 = j (U * minusP) := by
  have r : rGen^2 = j U := by rw [rr,sq,mult,jr]; simp
  have s : sGen^2 = j minusP := by rw [ss,sq,mult,jr]; simp
  exact ⟨r,s,by rw [mul_pow,r,s,map_mul]⟩
private lemma thin (g : K ≃ₐ[Base] K) (u : K) (h : g u = u) (v : K)
    (hv : v ∈ IntermediateField.adjoin Base {u}) : g v = v := by
  let L := IntermediateField.adjoin Base ({u}:Set K)
  have e : g.toAlgHom.comp L.val = L.val := by
    apply IntermediateField.adjoin_algHom_ext; rintro _ ⟨rfl⟩; exact h
  exact DFunLike.congr_fun e (⟨v,hv⟩:L)
private lemma span (gen x : K) (a b : Base) (h : j a + j b * gen = x) :
    x∈IntermediateField.adjoin Base {gen} := by
  let L := IntermediateField.adjoin Base ({gen}:Set K); have m (k : Base) : j k∈L :=
    L.algebraMap_mem k
  rw [←h]; exact L.add_mem (m _) (L.mul_mem (m _) (IntermediateField.mem_adjoin_simple_self _ _))
private lemma negZero {x : Base} (h : -x = x) : x = 0 := by linear_combination -h / 2
private lemma fixedR (x : K) : flip false true x = x ↔ x∈IntermediateField.adjoin Base {rGen} := by
  constructor
  · intro h; have p := congrArg (fun v : K => v.im.re) h
    have q := congrArg (fun v : K => v.im.im) h
    have a := negZero (x:=x.im.re) p; have b := negZero (x:=x.im.im) q
    apply span rGen x x.re.re x.re.im; conv_rhs => rw [←coords x]
    simp only [jr,rr,mult,plus]; apply same4 <;> simp_all
  · exact thin _ _ (by change act _ _ _ = _; simp only [rr,action]; apply same4 <;> simp [scale]) _
private lemma fixedS (x : K) : flip true false x = x ↔ x∈IntermediateField.adjoin Base {sGen} := by
  constructor
  · intro h; have p := congrArg (fun v : K => v.re.im) h
    have q := congrArg (fun v : K => v.im.im) h
    have a := negZero (x:=x.re.im) p; have b := negZero (x:=x.im.im) q
    apply span sGen x x.re.re x.im.re; conv_rhs => rw [←coords x]
    simp only [jr,ss,mult,plus]; apply same4 <;> simp_all
  · exact thin _ _ (by change act _ _ _ = _; simp only [ss,action]; apply same4 <;> simp [scale]) _
private lemma fixedRS (x : K) : flip true true x = x ↔ x∈IntermediateField.adjoin Base {rGen
    * sGen} := by
  constructor
  · intro h; have p := congrArg (fun v : K => v.re.im) h
    have q := congrArg (fun v : K => v.im.re) h
    have a := negZero (x:=x.re.im) p; have b := negZero (x:=x.im.re) q
    apply span (rGen * sGen) x x.re.re x.im.im; conv_rhs => rw [←coords x]
    simp only [jr,rr,ss,mult,plus]; apply same4 <;> simp_all
  · exact thin _ _ (by change act _ _ _ = _; simp only [rr,ss,mult,action]; apply same4 <;>
      simp [scale]) _
private lemma onto {L : Type*} [Field L] [IsAlgClosed L] (b : Bool) (u w : L) (h : Quot b u w) :
    ∃ r s : L,On r s ∧ proj b r s = (u,w) := by
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq u (n:=2) (by decide)
  cases b
  · refine ⟨r,w,?_,?_⟩
    · simpa [On,hr,Quot] using h
    · simp [proj,hr]
  · by_cases z : r = 0
    · subst r; simp only [zero_pow (by decide : 2≠0)] at hr; subst u
      have hw : w = 0 := sq_eq_zero_iff.mp (by simpa [Quot] using h)
      obtain ⟨s,hs⟩ := IsAlgClosed.exists_pow_nat_eq (-P (0:L)) (n:=2) (by decide)
      exact ⟨0,s,by simpa [On] using hs,by simp [proj,hw]⟩
    · refine ⟨r,w / r,?_,?_⟩
      · unfold On; rw [div_pow,div_eq_iff (pow_ne_zero 2 z),hr]; simpa [Quot,mul_comm] using h
      · change (r^2,r * (w / r)) = (u,w); rw [hr]; congr 1; field_simp
private lemma fund : (-4:ℤ).IsFundamentalDiscr ∧ (-19:ℤ).IsFundamentalDiscr ∧
    (-163:ℤ).IsFundamentalDiscr ∧ (-8:ℤ).IsFundamentalDiscr := by
  simp only [Int.isFundamentalDiscr_iff_squarefree,←Int.squarefree_natAbs]; decide +kernel
private lemma radicand : minusP= -P U := by simp [minusP,p0,P,U,map_ofNat]
private lemma composed : g0 = p0.comp (X^2) := by
  apply Polynomial.funext; intro x; norm_num [g0,p0,eval_comp,eval_ofNat]; ring
end
end Shimura206
open Shimura206 Polynomial
attribute [local instance] Shimura206.nonSqU Shimura206.nonSqP Shimura206.algebra

/-- **Three involutions and the real obstruction on the Shimura curve of level 206.**
Write P(u)=8u¹⁰−13u⁹−42u⁸−331u⁷−220u⁶+733u⁵+6646u⁴+19883u³+28840u²+18224u+4096.
On X(206): s²=−P(r²), changing the sign of r, of s, or of both gives three involutions.
Their fixed fields over ℚ(u), u=r², are generated respectively by s, r and rs. In particular
over an algebraic closure the maps (r,s)↦(r²,s) and (r,s)↦(r²,rs) are onto w²=−P(u) and
w²=−uP(u). At u≠0 the corresponding involution exchanges the two preimages.

The polynomial discriminants of P and P(r²) are −2¹³⁸·103⁷ and 2³¹¹·103¹⁴. The latter
has twenty distinct geometric roots. Positive coefficients after substituting on each interval
[0,1], [1,2], [2,3], [3,4] and translating by 4 on the final ray show P(u)>0 for u≥0.
There are no real affine points and the equation at infinity v²=−8 has no real solution.
At r=0, ±1, ±2 and infinity the radicands have squareclasses −1, −19, −163 and −2.
The quadratic integral-basis formula gives lift discriminants −4, −19, −163 and −8. Their
identification as CM fibers is an input, not a classification of all CM points.

Source: N. D. Elkies, *Shimura curve computations via K3 surfaces of Néron–Severi rank at
least 19*, [§6, equation (22), pp. 14–15](https://arxiv.org/pdf/0802.1301#page=15), gives
the branch polynomial and modular interpretation. The field and sign computations follow here. -/
public theorem three_involutions_and_the_real_obstruction_on_the_shimura_curve_of_level_206 :
    p0.discr= -(2^138*103^7) ∧ (p0.comp (X^2)).discr=2^311*103^14 ∧
    Nat.card ((p0.comp (X^2)).rootSet (AlgebraicClosure ℚ))=20 ∧
    (∀ x : ℝ,0≤x → 0<P x) ∧ (∀ r s : ℝ,¬On r s) ∧ (¬∃ v : ℝ,v^2= -8) ∧
    (∀ b (u w : AlgebraicClosure ℚ),Quot b u w → ∃ r s,On r s ∧ proj b r s=(u,w)) ∧
    (∀ b (r s : AlgebraicClosure ℚ),On r s → Quot b (proj b r s).1 (proj b r s).2) ∧
    (∀ b (r s R S : AlgebraicClosure ℚ),r≠0 → (proj b R S=proj b r s ↔ (R=r ∧ S=s) ∨ (R= -r ∧
      S=(if b then -s else s)))) ∧
    (rGen^2=algebraMap Base K (RatFunc.X : Base) ∧
      sGen^2=algebraMap Base K (-P (RatFunc.X : Base)) ∧
      (rGen*sGen)^2=algebraMap Base K (-(RatFunc.X : Base)*P (RatFunc.X : Base))) ∧
    (∀ x : K,(flip true false x=x ↔ x∈IntermediateField.adjoin Base {sGen}) ∧
      (flip false true x=x ↔ x∈IntermediateField.adjoin Base {rGen}) ∧
      (flip true true x=x ↔ x∈IntermediateField.adjoin Base {rGen*sGen})) ∧
    P (0:ℚ)=64^2 ∧ P (1:ℚ)=19*64^2 ∧ P (4:ℚ)=163*32^2 ∧
    (-4:ℤ).IsFundamentalDiscr ∧ (-19:ℤ).IsFundamentalDiscr ∧
    (-163:ℤ).IsFundamentalDiscr ∧ (-8:ℤ).IsFundamentalDiscr := by
  rw [←composed]
  refine ⟨pDisc.trans (by norm_num),gDisc.trans (by decide +kernel),?_,positive,?_,?_,onto,
    fun b r s h => maps r s h b,same,?_,
    fun x => ⟨fixedS x,fixedR x,fixedRS x⟩,by decide +kernel,by decide +kernel,
      by decide +kernel,fund⟩
  · rw [Nat.card_eq_fintype_card,card_rootSet_eq_natDegree gSep (IsAlgClosed.splits _),g0Deg]
  · intro r s h; have v := positive (r^2) (sq_nonneg _); unfold On at h; nlinarith [sq_nonneg s]
  · rintro ⟨v,h⟩; nlinarith [sq_nonneg v]
  · change rGen^2=j U ∧ sGen^2=j (-P U) ∧ (rGen*sGen)^2=j (-U*P U)
    have e : -U*P U=U*minusP := by rw [radicand]; ring
    rw [e,←radicand]; exact rels
end MetaMathlibExt
