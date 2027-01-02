/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.Finite.Extension
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import MathlibExt.NumberTheory.QuadraticForms.GaussClassNumber
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Tactic

namespace MetaMathlibExt
namespace ImaginaryThirtySeven
open Polynomial WeierstrassCurve WeierstrassCurve.Affine
noncomputable section
public abbrev Poly := ℚ[X]
/-- The Weierstrass model y²+y=x³−x, elliptic when 37 is a unit in the base ring. -/
@[expose] public def W (R : Type*) [CommRing R] : WeierstrassCurve R := ⟨0,0,1,-1,0⟩
public abbrev L := AlgebraicClosure ℚ
public abbrev E := (W L).toAffine
public local instance eqL : DecidableEq L := Classical.decEq _
private local instance good : E.IsElliptic := (isElliptic_iff _).mpr (isUnit_iff_ne_zero.mpr
    (by norm_num [E,W,Δ,b₂,b₄,b₆,b₈]))
/-- Intersection of the cubic with the graph of an ordinate polynomial. -/
public def inter (y : Poly) := y^2+(0*X+1)*y-(X^3+(0)*X^2+(-1)*X+(0))
private lemma onRoots {K : Type*} [Field K] [Algebra ℚ K] (f y : Poly) (h : f ∣ inter y)
    (x : K) (hx : aeval x f = 0) :
    (W K).toAffine.Equation x (aeval x y) := by
  have eq := aeval_eq_zero_of_dvd_aeval_eq_zero h hx; unfold inter at eq
  rw [equation_iff]; dsimp [W]
  simp only [map_add,map_mul,map_pow,map_sub,map_neg,map_one,map_zero,aeval_X] at eq
  linear_combination eq
/-- The affine point with these coordinates, or zero off the curve. -/
public def pt (x y : L) : E.Point := by
  classical
  exact if h : E.Equation x y then Point.some x y (equation_iff_nonsingular.mp h) else 0
/-- Elliptic sum over the geometric roots of f, with their root multiplicities in f. -/
public def tr (f y : Poly) : E.Point := ((f.aroots L).map (fun x => pt x (aeval x y))).sum
/-- The principal-divisor sum rule for the functions Y−y(X). -/
public def DivisorRule := ∀ y : Poly,inter y≠0 → tr (inter y) y=0
private def invY (y : Poly) := -y-(0*X)-1
private lemma divStep (H : DivisorRule) (f g y v : Poly)
    (k : ℚ) (nf : f ≠ 0) (ng : g ≠ 0) (nk : k ≠ 0)
    (eq : inter y = C k * (f * g)) (cong : g ∣ invY y - v) : tr f y = tr g v := by
  have prodNZ := mul_ne_zero nf ng; have nz : inter y≠0 := by
    rw [eq]; exact mul_ne_zero (C_ne_zero.mpr nk) prodNZ
  have total := H y nz
  have sum : tr (inter y) y=tr f y+tr g y := by
    unfold tr; rw [eq,aroots_C_mul _ nk,aroots_mul prodNZ,Multiset.map_add,Multiset.sum_add]
  have negs : tr g v= -tr g y := by
    unfold tr; rw [←Multiset.sum_map_neg]; apply congrArg Multiset.sum; apply Multiset.map_congr rfl
    intro x hx; have hr := (mem_aroots.mp hx).2
    have on := onRoots g y (by rw [eq]; exact ⟨C k*f,by ring⟩) x hr
    have hzero := aeval_eq_zero_of_dvd_aeval_eq_zero cong hr
    have hv : aeval x v=E.negY x (aeval x y) := by
      simp only [invY,map_neg,map_sub,map_mul,map_one,map_zero,aeval_X] at hzero
      dsimp [E,W,negY]; linear_combination -hzero
    rw [hv]; unfold pt; rw [dite_eq_left on,dite_eq_left ((equation_neg ..).mpr on),Point.neg_some]
  rw [sum] at total; rw [negs]; exact eq_neg_of_add_eq_zero_left total
private lemma endPt (y : Poly) : tr X y=pt 0 (aeval 0 y) := by rw [tr,aroots_X]; simp
private lemma degField (f : Poly) (hf : Irreducible f) : Module.finrank ℚ
    (AdjoinRoot f)=f.natDegree :=
  (AdjoinRoot.powerBasis hf.ne_zero).finrank.trans (AdjoinRoot.powerBasis_dim hf.ne_zero)
private local instance primeThree : Fact (Nat.Prime 3) := ⟨by decide⟩
/-- The abscissa polynomial, of degree 3 over a nontrivial ring. -/
public def d83F (R : Type*) [CommRing R] : R[X] := 4 + 10*X + 5*X^2 + X^3
private lemma d83Deg (R : Type*) [CommRing R] [Nontrivial R] : (d83F R).natDegree=3 := by
  unfold d83F; compute_degree!
private lemma d83Mod : Irreducible (d83F (ZMod 3)) := by
  let f := d83F (ZMod 3); let a := AdjoinRoot.root f
  have p0 : (3:AdjoinRoot f)=0 := by
    simpa only [map_ofNat,map_zero] using congrArg (AdjoinRoot.of f) (by decide +kernel :
      (3:ZMod 3)=0)
  have rel : 4 + 10*a + 5*a^2 + a^3=0 := by
    have hm : (AdjoinRoot.mk f) f=0 := AdjoinRoot.mk_self
    change (AdjoinRoot.mk f) (4 + 10*X + 5*X^2 + X^3)=0 at hm
    simpa only [map_add,map_neg,map_mul,map_pow,map_ofNat,map_one,AdjoinRoot.mk_X] using hm
  have h1 : a^(3^1)=2 + 2*a + a^2 := by
    rw [pow_one]
    linear_combination (1)*rel+((-2) + (-4)*a + (-2)*a^2)*p0
  have h2 : a^(3^2)=2 + 2*a^2 := by
    rw [show 3^2=(3^1)*3 by decide,pow_mul,h1]
    linear_combination (a^2 + a^3)*rel+(2 + 8*a + 10*a^2 + 6*a^3 + a^4)*p0
  have h3 : a^(3^3)=a := by
    rw [show 3^3=(3^2)*3 by decide,pow_mul,h2]
    linear_combination (2 + 2*a^2 + 2*a^3)*rel+((-7)*a + 2*a^2 + (-10)*a^3 + (-2)*a^4 +
      (-4)*a^5 + 2*a^6)*p0
  apply (irreducible_iff_dvd_X_pow_card_pow_sub_X_and_isCoprime (by rw [d83Deg]; decide)).mpr
  rw [d83Deg,Nat.card_zmod]; constructor
  · apply AdjoinRoot.mk_eq_zero.mp; rw [map_sub,map_pow,AdjoinRoot.mk_X,sub_eq_zero]; exact h3
  · intro m dm ne
    obtain rfl : m=1 := ((Nat.dvd_prime (by decide : Nat.Prime 3)).mp dm).resolve_right ne
    rw [pow_one]; have z : (3:(ZMod 3)[X])=0 := by
      simpa only [map_ofNat,map_zero] using congrArg (C (R:=ZMod 3)) (by decide +kernel :
        (3:ZMod 3)=0)
    refine ⟨1 + 2*X + 2*X^2,X^2,?_⟩; unfold d83F
    linear_combination (1 + 6*X + 11*X^2 + 10*X^3 + 4*X^4 + X^5)*z
private lemma d83Irr : Irreducible (d83F ℚ) := by
  have mo : (d83F ℤ).Monic := by unfold d83F; monicity!
  have z : Irreducible (d83F ℤ) := by
    apply Monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod 3)) _ mo
    simpa [d83F,map_ofNat] using d83Mod
  simpa [d83F,map_ofNat] using (IsPrimitive.Int.irreducible_iff_irreducible_map_cast
    mo.isPrimitive).mp z
/-- The chosen ordinate as a polynomial in the abscissa. -/
public def d83Y : Poly := (-1) + (-3)*X + (-1)*X^2
private def d83r0 : Poly :=
  4 + 10*X + 5*X^2 + 1*X^3
private lemma d83r0Deg : d83r0.natDegree=3 := by unfold d83r0; compute_degree!
private lemma d83r0Lead : d83r0.coeff 3=1 := by
  norm_num [d83r0,coeff_add,coeff_mul_X_pow,coeff_mul_X,coeff_X_pow,coeff_C,coeff_X,coeff_neg,
    coeff_one]
private def d83r1 : Poly :=
  10 + 10*X + 3*X^2
private lemma d83r1Deg : d83r1.natDegree=2 := by unfold d83r1; compute_degree!
private lemma d83r1Lead : d83r1.coeff 2=3 := by
  norm_num [d83r1,coeff_add,coeff_mul_X_pow,coeff_mul_X,coeff_X_pow,coeff_C,coeff_X,coeff_neg,
    coeff_one]
private def d83r2 : Poly :=
  (-7) + 5*X
private lemma d83r2Deg : d83r2.natDegree=1 := by unfold d83r2; compute_degree!
private lemma d83r2Lead : d83r2.coeff 1=5 := by
  norm_num [d83r2,coeff_add,coeff_mul_X_pow,coeff_mul_X,coeff_X_pow,coeff_C,coeff_X,coeff_neg,
    coeff_one]
private def d83r3 : Poly :=
  1
private lemma d83r3Deg : d83r3.natDegree=0 := by unfold d83r3; compute_degree!
private lemma d83r3Lead : d83r3.coeff 0=1 := by
  norm_num [d83r3,coeff_add,coeff_mul_X_pow,coeff_mul_X,coeff_X_pow,coeff_C,coeff_X,coeff_neg,
    coeff_one]
private lemma d83rR2 : d83r2.resultant d83r3 1 0=1 := by
  rw [Polynomial.resultant_zero_right_deg,d83r3Lead]; norm_num
private def d83rQ1 : Poly := C (71/25:ℚ) + C (3/5:ℚ)*X
private lemma d83rR1 : d83r1.resultant d83r2 2 1=747 := by
  have h : d83r1=C (747/25:ℚ)*d83r3+d83r2*d83rQ1 := by
    apply Polynomial.funext; intro x; norm_num [d83r1,d83r2,d83rQ1,d83r3,eval_ofNat]; ring
  have qd0 : d83rQ1.natDegree≤1 := by unfold d83rQ1; compute_degree
  have qd : d83rQ1.natDegree+1≤2 := by omega
  rw [h,Polynomial.resultant_add_mul_left _ _ _ _ _ qd (le_of_eq d83r2Deg),
    Polynomial.resultant_C_mul_left]
  rw [show 2=0+2 by decide,Polynomial.resultant_add_left_deg _ _ _ _ _ (le_of_eq d83r3Deg),
    d83r2Lead,Polynomial.resultant_comm d83r3 d83r2 0 1,d83rR2]; norm_num
private def d83rQ0 : Poly := C (5/9:ℚ) + C (1/3:ℚ)*X
private lemma d83rR0 : d83r0.resultant d83r1 3 2=332 := by
  have h : d83r0=C (2/9:ℚ)*d83r2+d83r1*d83rQ0 := by
    apply Polynomial.funext; intro x; norm_num [d83r0,d83r1,d83rQ0,d83r2,eval_ofNat]; ring
  have qd0 : d83rQ0.natDegree≤1 := by unfold d83rQ0; compute_degree
  have qd : d83rQ0.natDegree+2≤3 := by omega
  rw [h,Polynomial.resultant_add_mul_left _ _ _ _ _ qd (le_of_eq d83r1Deg),
    Polynomial.resultant_C_mul_left]
  rw [show 3=1+2 by decide,Polynomial.resultant_add_left_deg _ _ _ _ _ (le_of_eq d83r2Deg),
    d83r1Lead,Polynomial.resultant_comm d83r2 d83r1 1 2,d83rR1]; norm_num
private lemma d83rDer : d83r0.derivative=d83r1 := by
  simp [d83r0,d83r1,derivative_add,derivative_mul,derivative_pow,derivative_ofNat,map_ofNat]; ring
private lemma d83rDisc : d83r0.discr=(-332:ℚ) := by
  have pos : 0<d83r0.degree := Polynomial.natDegree_pos_iff_degree_pos.mp (by rw [d83r0Deg]; decide)
  have h := Polynomial.resultant_deriv pos
  rw [d83r0Deg,d83rDer,show 3-1=2 by decide,d83rR0,Polynomial.leadingCoeff,d83r0Deg,
    d83r0Lead] at h; norm_num at h ⊢; linarith
private lemma d83rSep : d83r0.Separable := by
  change IsCoprime d83r0 d83r0.derivative
  by_contra h; have z := Polynomial.resultant_eq_zero_iff.mpr ⟨Or.inl (fun e => by
      have h := d83r0Deg; rw [e] at h; simp at h),h⟩
  change d83r0.resultant d83r0.derivative d83r0.natDegree d83r0.derivative.natDegree=0 at z
  rw [d83r0Deg,d83rDer,d83r1Deg,d83rR0] at z; norm_num at z
private lemma d83Discriminant : (d83F ℚ).discr=-332 := by
  rw [show d83F ℚ=d83r0 by unfold d83F d83r0; ring]; exact d83rDisc
private lemma d83eq0 : inter d83Y=C (1:ℚ)*((d83F ℚ)*X) := by
  apply Polynomial.funext; intro u; norm_num [inter,d83F,d83Y,eval_ofNat]; ring
private lemma d83cong0 : X ∣ invY d83Y-0 := by
  use 3 + X; apply Polynomial.funext; intro u; norm_num [invY,d83F,d83Y,eval_ofNat]; ring
private lemma d83Point {K : Type*} [Field K] [Algebra ℚ K] (x : K) (h : aeval x (d83F ℚ) = 0) :
    (W K).toAffine.Equation x (aeval x d83Y) := by
  apply onRoots (d83F ℚ) _ _ x h; rw [d83eq0]; exact ⟨_,mul_left_comm ..⟩
private lemma d83Trace (H : DivisorRule) : tr (d83F ℚ) d83Y=pt 0 (0) := by
  rw [divStep H _ _ _ _ (1:ℚ) d83Irr.ne_zero (X_ne_zero) (by norm_num) d83eq0 d83cong0]
  rw [endPt]; simp
/-- The abscissa polynomial, of degree 5 over a nontrivial ring. -/
public def d47F (R : Type*) [CommRing R] : R[X] := 1 + (-2)*X + X^2 + X^3 + (-1)*X^4 + X^5
private lemma d47Deg (R : Type*) [CommRing R] [Nontrivial R] : (d47F R).natDegree=5 := by
  unfold d47F; compute_degree!
private lemma d47Mod : Irreducible (d47F (ZMod 3)) := by
  let f := d47F (ZMod 3); let a := AdjoinRoot.root f
  have p0 : (3:AdjoinRoot f)=0 := by
    simpa only [map_ofNat,map_zero] using congrArg (AdjoinRoot.of f) (by decide +kernel :
      (3:ZMod 3)=0)
  have rel : 1 + (-2)*a + a^2 + a^3 + (-1)*a^4 + a^5=0 := by
    have hm : (AdjoinRoot.mk f) f=0 := AdjoinRoot.mk_self
    change (AdjoinRoot.mk f) (1 + (-2)*X + X^2 + X^3 + (-1)*X^4 + X^5)=0 at hm
    simpa only [map_add,map_neg,map_mul,map_pow,map_ofNat,map_one,AdjoinRoot.mk_X] using hm
  have h1 : a^(3^1)=a^3 := by
    rw [pow_one]
  have h2 : a^(3^2)=1 + 2*a^3 + 2*a^4 := by
    rw [show 3^2=(3^1)*3 by decide,pow_mul,h1]
    linear_combination (2 + a + a^3 + a^4)*rel+((-1) + a + (-2)*a^3 + (-1)*a^6)*p0
  have h3 : a^(3^3)=2 + 2*a^2 + 2*a^3 + 2*a^4 := by
    rw [show 3^3=(3^2)*3 by decide,pow_mul,h2]
    linear_combination (2 + a + a^2 + a^4 + 2*a^6 + 2*a^7)*rel+((-1) + a + (-1)*a^2 + a^3 +
      a^4 + 3*a^6 + 8*a^7 + 5*a^8 + a^9 + 8*a^10 + 8*a^11 + 2*a^12)*p0
  have h4 : a^(3^4)=1 + 2*a + a^2 + a^3 + 2*a^4 := by
    rw [show 3^4=(3^3)*3 by decide,pow_mul,h3]
    linear_combination (1 + a^2 + a^4 + 2*a^6 + 2*a^7)*rel+(2 + 7*a^2 + 8*a^3 + 15*a^4 +
      16*a^5 + 26*a^6 + 24*a^7 + 25*a^8 + 17*a^9 + 16*a^10 + 8*a^11 + 2*a^12)*p0
  have h5 : a^(3^5)=a := by
    rw [show 3^5=(3^4)*3 by decide,pow_mul,h4]
    linear_combination (1 + a + a^2 + 2*a^3 + 2*a^6 + 2*a^7)*rel+(2*a + 5*a^2 + 7*a^3 +
      12*a^4 + 15*a^5 + 16*a^6 + 16*a^7 + 15*a^8 + 11*a^9 + 6*a^10 + 4*a^11 + 2*a^12)*p0
  apply (irreducible_iff_dvd_X_pow_card_pow_sub_X_and_isCoprime (by rw [d47Deg]; decide)).mpr
  rw [d47Deg,Nat.card_zmod]; constructor
  · apply AdjoinRoot.mk_eq_zero.mp; rw [map_sub,map_pow,AdjoinRoot.mk_X,sub_eq_zero]; exact h5
  · intro m dm ne
    obtain rfl : m=1 := ((Nat.dvd_prime (by decide : Nat.Prime 5)).mp dm).resolve_right ne
    rw [pow_one]; have z : (3:(ZMod 3)[X])=0 := by
      simpa only [map_ofNat,map_zero] using congrArg (C (R:=ZMod 3)) (by decide +kernel :
        (3:ZMod 3)=0)
    refine ⟨1,1 + X + 2*X^2,?_⟩; unfold d47F; linear_combination ((-1)*X + X^5)*z
private lemma d47Irr : Irreducible (d47F ℚ) := by
  have mo : (d47F ℤ).Monic := by unfold d47F; monicity!
  have z : Irreducible (d47F ℤ) := by
    apply Monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod 3)) _ mo
    simpa [d47F,map_ofNat] using d47Mod
  simpa [d47F,map_ofNat] using (IsPrimitive.Int.irreducible_iff_irreducible_map_cast
    mo.isPrimitive).mp z
/-- The chosen ordinate as a polynomial in the abscissa. -/
public def d47Y : Poly := (-1) + X + X^4
private def d47r0 : Poly :=
  1 + (-2)*X + 1*X^2 + 1*X^3 + (-1)*X^4 + 1*X^5
private lemma d47r0Deg : d47r0.natDegree=5 := by unfold d47r0; compute_degree!
private lemma d47r0Lead : d47r0.coeff 5=1 := by
  norm_num [d47r0,coeff_add,coeff_mul_X_pow,coeff_mul_X,coeff_X_pow,coeff_C,coeff_X,coeff_neg,
    coeff_one]
private def d47r1 : Poly :=
  (-2) + 2*X + 3*X^2 + (-4)*X^3 + 5*X^4
private lemma d47r1Deg : d47r1.natDegree=4 := by unfold d47r1; compute_degree!
private lemma d47r1Lead : d47r1.coeff 4=5 := by
  norm_num [d47r1,coeff_add,coeff_mul_X_pow,coeff_mul_X,coeff_X_pow,coeff_C,coeff_X,coeff_neg,
    coeff_one]
private def d47r2 : Poly :=
  23 + (-38)*X + 18*X^2 + 6*X^3
private lemma d47r2Deg : d47r2.natDegree=3 := by unfold d47r2; compute_degree!
private lemma d47r2Lead : d47r2.coeff 3=6 := by
  norm_num [d47r2,coeff_add,coeff_mul_X_pow,coeff_mul_X,coeff_X_pow,coeff_C,coeff_X,coeff_neg,
    coeff_one]
private def d47r3 : Poly :=
  17 + (-33)*X + 22*X^2
private lemma d47r3Deg : d47r3.natDegree=2 := by unfold d47r3; compute_degree!
private lemma d47r3Lead : d47r3.coeff 2=22 := by
  norm_num [d47r3,coeff_add,coeff_mul_X_pow,coeff_mul_X,coeff_X_pow,coeff_C,coeff_X,coeff_neg,
    coeff_one]
private def d47r4 : Poly :=
  1 + (-1)*X
private lemma d47r4Deg : d47r4.natDegree=1 := by unfold d47r4; compute_degree!
private lemma d47r4Lead : d47r4.coeff 1=(-1:ℚ) := by
  norm_num [d47r4,coeff_add,coeff_mul_X_pow,coeff_mul_X,coeff_X_pow,coeff_C,coeff_X,coeff_neg,
    coeff_one]
private def d47r5 : Poly :=
  1
private lemma d47r5Deg : d47r5.natDegree=0 := by unfold d47r5; compute_degree!
private lemma d47r5Lead : d47r5.coeff 0=1 := by
  norm_num [d47r5,coeff_add,coeff_mul_X_pow,coeff_mul_X,coeff_X_pow,coeff_C,coeff_X,coeff_neg,
    coeff_one]
private lemma d47rR4 : d47r4.resultant d47r5 1 0=1 := by
  rw [Polynomial.resultant_zero_right_deg,d47r5Lead]; norm_num
private def d47rQ3 : Poly := 11 + (-22)*X
private lemma d47rR3 : d47r3.resultant d47r4 2 1=6 := by
  have h : d47r3=C 6*d47r5+d47r4*d47rQ3 := by
    apply Polynomial.funext; intro x; norm_num [d47r3,d47r4,d47rQ3,d47r5,eval_ofNat]; ring
  have qd0 : d47rQ3.natDegree≤1 := by unfold d47rQ3; compute_degree
  have qd : d47rQ3.natDegree+1≤2 := by omega
  rw [h,Polynomial.resultant_add_mul_left _ _ _ _ _ qd (le_of_eq d47r4Deg),
    Polynomial.resultant_C_mul_left]
  rw [show 2=0+2 by decide,Polynomial.resultant_add_left_deg _ _ _ _ _ (le_of_eq d47r5Deg),
    d47r4Lead,Polynomial.resultant_comm d47r5 d47r4 0 1,d47rR4]; norm_num
private def d47rQ2 : Poly := C (27/22:ℚ) + C (3/11:ℚ)*X
private lemma d47rR2 : d47r2.resultant d47r3 3 2=13254 := by
  have h : d47r2=C (47/22:ℚ)*d47r4+d47r3*d47rQ2 := by
    apply Polynomial.funext; intro x; norm_num [d47r2,d47r3,d47rQ2,d47r4,eval_ofNat]; ring
  have qd0 : d47rQ2.natDegree≤1 := by unfold d47rQ2; compute_degree
  have qd : d47rQ2.natDegree+2≤3 := by omega
  rw [h,Polynomial.resultant_add_mul_left _ _ _ _ _ qd (le_of_eq d47r3Deg),
    Polynomial.resultant_C_mul_left]
  rw [show 3=1+2 by decide,Polynomial.resultant_add_left_deg _ _ _ _ _ (le_of_eq d47r4Deg),
    d47r3Lead,Polynomial.resultant_comm d47r4 d47r3 1 2,d47rR3]; norm_num
private def d47rQ1 : Poly := C (-19/6:ℚ) + C (5/6:ℚ)*X
private lemma d47rR1 : d47r1.resultant d47r2 4 3=34515625 := by
  have h : d47r1=C (25/6:ℚ)*d47r3+d47r2*d47rQ1 := by
    apply Polynomial.funext; intro x; norm_num [d47r1,d47r2,d47rQ1,d47r3,eval_ofNat]; ring
  have qd0 : d47rQ1.natDegree≤1 := by unfold d47rQ1; compute_degree
  have qd : d47rQ1.natDegree+3≤4 := by omega
  rw [h,Polynomial.resultant_add_mul_left _ _ _ _ _ qd (le_of_eq d47r2Deg),
    Polynomial.resultant_C_mul_left]
  rw [show 4=2+2 by decide,Polynomial.resultant_add_left_deg _ _ _ _ _ (le_of_eq d47r3Deg),
    d47r2Lead,Polynomial.resultant_comm d47r3 d47r2 2 3,d47rR2]; norm_num
private def d47rQ0 : Poly := C (-1/25:ℚ) + C (1/5:ℚ)*X
private lemma d47rR0 : d47r0.resultant d47r1 5 4=2209 := by
  have h : d47r0=C (1/25:ℚ)*d47r2+d47r1*d47rQ0 := by
    apply Polynomial.funext; intro x; norm_num [d47r0,d47r1,d47rQ0,d47r2,eval_ofNat]; ring
  have qd0 : d47rQ0.natDegree≤1 := by unfold d47rQ0; compute_degree
  have qd : d47rQ0.natDegree+4≤5 := by omega
  rw [h,Polynomial.resultant_add_mul_left _ _ _ _ _ qd (le_of_eq d47r1Deg),
    Polynomial.resultant_C_mul_left]
  rw [show 5=3+2 by decide,Polynomial.resultant_add_left_deg _ _ _ _ _ (le_of_eq d47r2Deg),
    d47r1Lead,Polynomial.resultant_comm d47r2 d47r1 3 4,d47rR1]; norm_num
private lemma d47rDer : d47r0.derivative=d47r1 := by
  simp [d47r0,d47r1,derivative_add,derivative_mul,derivative_pow,derivative_ofNat,map_ofNat]
private lemma d47rDisc : d47r0.discr=2209 := by
  have pos : 0<d47r0.degree := Polynomial.natDegree_pos_iff_degree_pos.mp (by rw [d47r0Deg]; decide)
  have h := Polynomial.resultant_deriv pos
  rw [d47r0Deg,d47rDer,show 5-1=4 by decide,d47rR0,Polynomial.leadingCoeff,d47r0Deg,
    d47r0Lead] at h; norm_num at h ⊢; linarith
private lemma d47rSep : d47r0.Separable := by
  change IsCoprime d47r0 d47r0.derivative
  by_contra h; have z := Polynomial.resultant_eq_zero_iff.mpr ⟨Or.inl (fun e => by
      have h := d47r0Deg; rw [e] at h; simp at h),h⟩
  change d47r0.resultant d47r0.derivative d47r0.natDegree d47r0.derivative.natDegree=0 at z
  rw [d47r0Deg,d47rDer,d47r1Deg,d47rR0] at z; norm_num at z
private lemma d47Discriminant : (d47F ℚ).discr=2209 := by
  rw [show d47F ℚ=d47r0 by unfold d47F d47r0; ring]; exact d47rDisc
private def d47f1 : Poly := X^2 + X^3
private def d47y1 : Poly := (-1)*X + (-1)*X^2
private lemma d47eq0 : inter d47Y=C (1:ℚ)*((d47F ℚ)*d47f1) := by
  apply Polynomial.funext; intro u; norm_num [inter,d47F,d47Y,d47f1,d47y1,eval_ofNat]; ring
private lemma d47cong0 : d47f1 ∣ invY d47Y-d47y1 := by
  use 1 + (-1)*X; apply Polynomial.funext; intro u
  norm_num [invY,d47F,d47Y,d47f1,d47y1,eval_ofNat]; ring
private lemma d47eq1 : inter d47y1=C (1:ℚ)*(d47f1*X) := by
  apply Polynomial.funext; intro u; norm_num [inter,d47f1,d47y1,eval_ofNat]; ring
private lemma d47cong1 : X ∣ invY d47y1-(-1) := by
  use 1 + X; apply Polynomial.funext; intro u; norm_num [invY,d47f1,d47y1,eval_ofNat]; ring
private lemma d47Point {K : Type*} [Field K] [Algebra ℚ K] (x : K) (h : aeval x (d47F ℚ) = 0) :
    (W K).toAffine.Equation x (aeval x d47Y) := by
  apply onRoots (d47F ℚ) _ _ x h; rw [d47eq0]; exact ⟨_,mul_left_comm ..⟩
private lemma d47f1NZ : d47f1≠0 := by
  intro h; have v := congrArg (Polynomial.eval (1:ℚ)) h
  norm_num [d47f1,eval_ofNat] at v
private lemma d47Trace (H : DivisorRule) : tr (d47F ℚ) d47Y=pt 0 ((-1)) := by
  rw [divStep H _ _ _ _ (1:ℚ) d47Irr.ne_zero d47f1NZ (by norm_num) d47eq0 d47cong0]
  rw [divStep H _ _ _ _ (1:ℚ) d47f1NZ (X_ne_zero) (by norm_num) d47eq1 d47cong1]
  rw [endPt]; simp
/-- The abscissa polynomial, of degree 7 over a nontrivial ring. -/
public def d71F (R : Type*) [CommRing R] : R[X] := 1 + (-5)*X + 8*X^2 + (-1)*X^3 +
    (-10)*X^4 + 9*X^5 + (-2)*X^6 + X^7
private lemma d71Deg (R : Type*) [CommRing R] [Nontrivial R] : (d71F R).natDegree=7 := by
  unfold d71F; compute_degree!
private lemma d71Mod : Irreducible (d71F (ZMod 3)) := by
  let f := d71F (ZMod 3); let a := AdjoinRoot.root f
  have p0 : (3:AdjoinRoot f)=0 := by
    simpa only [map_ofNat,map_zero] using congrArg (AdjoinRoot.of f) (by decide +kernel :
      (3:ZMod 3)=0)
  have rel : 1 + (-5)*a + 8*a^2 + (-1)*a^3 + (-10)*a^4 + 9*a^5 + (-2)*a^6 + a^7=0 := by
    have hm : (AdjoinRoot.mk f) f=0 := AdjoinRoot.mk_self
    change (AdjoinRoot.mk f) (1 + (-5)*X + 8*X^2 + (-1)*X^3 + (-10)*X^4 + 9*X^5 +
      (-2)*X^6 + X^7)=0 at hm
    simpa only [map_add,map_neg,map_mul,map_pow,map_ofNat,map_one,AdjoinRoot.mk_X] using hm
  have h1 : a^(3^1)=a^3 := by
    rw [pow_one]
  have h2 : a^(3^2)=2 + a^2 + 2*a^3 + a^4 := by
    rw [show 3^2=(3^1)*3 by decide,pow_mul,h1]
    linear_combination (1 + 2*a + a^2)*rel+((-1) + a + (-4)*a^3 + a^4 + 4*a^5 + (-2)*a^6 +
      (-2)*a^7)*p0
  have h3 : a^(3^3)=2 + 2*a + a^3 + a^5 + 2*a^6 := by
    rw [show 3^3=(3^2)*3 by decide,pow_mul,h2]
    linear_combination (a + 2*a^2 + a^3 + 2*a^4 + a^5)*rel+(2 + (-1)*a + 5*a^2 + 8*a^3 +
      2*a^4 + 12*a^5 + 12*a^6 + 6*a^7 + 12*a^8 + 4*a^9 + 3*a^10 + 2*a^11)*p0
  have h4 : a^(3^4)=2 + a^2 + 2*a^4 := by
    rw [show 3^4=(3^3)*3 by decide,pow_mul,h3]
    linear_combination (2*a^2 + 2*a^5 + 2*a^7 + a^8 + 2*a^9 + a^10 + 2*a^11)*rel+(2 + 8*a +
      7*a^2 + 10*a^3 + 2*a^4 + 8*a^5 + 28*a^6 + 10*a^7 + 17*a^8 + 14*a^9 + 5*a^10 + 15*a^11 +
        16*a^12 + 9*a^13 + 2*a^14 + 9*a^15 + (-4)*a^16 + 5*a^17 + 2*a^18)*p0
  have h5 : a^(3^5)=a + 2*a^2 + 2*a^4 + 2*a^5 := by
    rw [show 3^5=(3^4)*3 by decide,pow_mul,h4]
    linear_combination (2 + 2*a^3 + a^4 + 2*a^5)*rel+(2 + 3*a + (-2)*a^2 + 19*a^4 +
      (-11)*a^5 + 11*a^6 + a^7 + 8*a^8 + 5*a^9 + (-2)*a^10 + a^11 + 2*a^12)*p0
  have h6 : a^(3^6)=2 + 2*a + 2*a^2 + 2*a^3 + a^4 + a^6 := by
    rw [show 3^6=(3^5)*3 by decide,pow_mul,h5]
    linear_combination (1 + 2*a^2 + a^3 + a^4 + 2*a^5 + 2*a^6 + a^7 + 2*a^8)*rel+((-1) + a +
      (-4)*a^2 + 3*a^3 + a^4 + 12*a^6 + 5*a^7 + 14*a^8 + 17*a^9 + 12*a^10 + 19*a^11 + 15*a^12
        + 2*a^13 + 9*a^14 + 2*a^15)*p0
  have h7 : a^(3^7)=a := by
    rw [show 3^7=(3^6)*3 by decide,pow_mul,h6]
    linear_combination (2 + 2*a^2 + 2*a^3 + 2*a^4 + 2*a^5 + a^6 + a^9 + 2*a^10 + a^11)*rel+(2
      + 11*a + 10*a^2 + 30*a^3 + 40*a^4 + 32*a^5 + 49*a^6 + 37*a^7 + 34*a^8 + 30*a^9 +
        21*a^10 + 12*a^11 + 7*a^12 + 7*a^13 + 7*a^14 + (-1)*a^16)*p0
  apply (irreducible_iff_dvd_X_pow_card_pow_sub_X_and_isCoprime (by rw [d71Deg]; decide)).mpr
  rw [d71Deg,Nat.card_zmod]; constructor
  · apply AdjoinRoot.mk_eq_zero.mp; rw [map_sub,map_pow,AdjoinRoot.mk_X,sub_eq_zero]; exact h7
  · intro m dm ne
    obtain rfl : m=1 := ((Nat.dvd_prime (by decide : Nat.Prime 7)).mp dm).resolve_right ne
    rw [pow_one]; have z : (3:(ZMod 3)[X])=0 := by
      simpa only [map_ofNat,map_zero] using congrArg (C (R:=ZMod 3)) (by decide +kernel :
        (3:ZMod 3)=0)
    refine ⟨1 + X + 2*X^2,2 + 2*X + 2*X^2 + X^3 + 2*X^4 + X^6,?_⟩; unfold d71F
    linear_combination ((-2)*X + X^2 + (-1)*X^3 + 2*X^4 + (-1)*X^5 + (-4)*X^6 + 6*X^7 +
      (-1)*X^8 + X^9)*z
private lemma d71Irr : Irreducible (d71F ℚ) := by
  have mo : (d71F ℤ).Monic := by unfold d71F; monicity!
  have z : Irreducible (d71F ℤ) := by
    apply Monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod 3)) _ mo
    simpa [d71F,map_ofNat] using d71Mod
  simpa [d71F,map_ofNat] using (IsPrimitive.Int.irreducible_iff_irreducible_map_cast
    mo.isPrimitive).mp z
/-- The chosen ordinate as a polynomial in the abscissa. -/
public def d71Y : Poly := (-17) + 52*X + (-35)*X^2 + (-49)*X^3 + 74*X^4 + (-13)*X^5 + 9*X^6
private def d71r0 : Poly :=
  1 + (-5)*X + 8*X^2 + (-1)*X^3 + (-10)*X^4 + 9*X^5 + (-2)*X^6 + 1*X^7
private lemma d71r0Deg : d71r0.natDegree=7 := by unfold d71r0; compute_degree!
private lemma d71r0Lead : d71r0.coeff 7=1 := by
  norm_num [d71r0,coeff_add,coeff_mul_X_pow,coeff_mul_X,coeff_X_pow,coeff_C,coeff_X,coeff_neg,
    coeff_one]
private def d71r1 : Poly :=
  (-5) + 16*X + (-3)*X^2 + (-40)*X^3 + 45*X^4 + (-12)*X^5 + 7*X^6
private lemma d71r1Deg : d71r1.natDegree=6 := by unfold d71r1; compute_degree!
private lemma d71r1Lead : d71r1.coeff 6=7 := by
  norm_num [d71r1,coeff_add,coeff_mul_X_pow,coeff_mul_X,coeff_X_pow,coeff_C,coeff_X,coeff_neg,
    coeff_one]
private def d71r2 : Poly :=
  39 + (-178)*X + 274*X^2 + (-108)*X^3 + (-120)*X^4 + 102*X^5
private lemma d71r2Deg : d71r2.natDegree=5 := by unfold d71r2; compute_degree!
private lemma d71r2Lead : d71r2.coeff 5=102 := by
  norm_num [d71r2,coeff_add,coeff_mul_X_pow,coeff_mul_X,coeff_X_pow,coeff_C,coeff_X,coeff_neg,
    coeff_one]
private def d71r3 : Poly :=
  (-126) + 239*X + 684*X^2 + (-2222)*X^3 + 1698*X^4
private lemma d71r3Deg : d71r3.natDegree=4 := by unfold d71r3; compute_degree!
private lemma d71r3Lead : d71r3.coeff 4=1698 := by
  norm_num [d71r3,coeff_add,coeff_mul_X_pow,coeff_mul_X,coeff_X_pow,coeff_C,coeff_X,coeff_neg,
    coeff_one]
private def d71r4 : Poly :=
  33255 + (-143269)*X + 211347*X^2 + (-109286)*X^3
private lemma d71r4Deg : d71r4.natDegree=3 := by unfold d71r4; compute_degree!
private lemma d71r4Lead : d71r4.coeff 3=(-109286:ℚ) := by
  norm_num [d71r4,coeff_add,coeff_mul_X_pow,coeff_mul_X,coeff_X_pow,coeff_C,coeff_X,coeff_neg,
    coeff_one]
private def d71r5 : Poly :=
  68991 + (-222713)*X + 178985*X^2
private lemma d71r5Deg : d71r5.natDegree=2 := by unfold d71r5; compute_degree!
private lemma d71r5Lead : d71r5.coeff 2=178985 := by
  norm_num [d71r5,coeff_add,coeff_mul_X_pow,coeff_mul_X,coeff_X_pow,coeff_C,coeff_X,coeff_neg,
    coeff_one]
private def d71r6 : Poly :=
  7522 + (-13181)*X
private lemma d71r6Deg : d71r6.natDegree=1 := by unfold d71r6; compute_degree!
private lemma d71r6Lead : d71r6.coeff 1=(-13181:ℚ) := by
  norm_num [d71r6,coeff_add,coeff_mul_X_pow,coeff_mul_X,coeff_X_pow,coeff_C,coeff_X,coeff_neg,
    coeff_one]
private def d71r7 : Poly :=
  1
private lemma d71r7Deg : d71r7.natDegree=0 := by unfold d71r7; compute_degree!
private lemma d71r7Lead : d71r7.coeff 0=1 := by
  norm_num [d71r7,coeff_add,coeff_mul_X_pow,coeff_mul_X,coeff_X_pow,coeff_C,coeff_X,coeff_neg,
    coeff_one]
private lemma d71rR6 : d71r6.resultant d71r7 1 0=1 := by
  rw [Polynomial.resultant_zero_right_deg,d71r7Lead]; norm_num
private def d71rQ5 : Poly := C (1589254883/173738761:ℚ) + C (-178985/13181:ℚ)*X
private lemma d71rR5 : d71r5.resultant d71r6 2 1=32035630225 := by
  have h : d71r5=C (32035630225/173738761:ℚ)*d71r7+d71r6*d71rQ5 := by
    apply Polynomial.funext; intro x; norm_num [d71r5,d71r6,d71rQ5,d71r7,eval_ofNat]; ring
  have qd0 : d71rQ5.natDegree≤1 := by unfold d71rQ5; compute_degree
  have qd : d71rQ5.natDegree+1≤2 := by omega
  rw [h,Polynomial.resultant_add_mul_left _ _ _ _ _ qd (le_of_eq d71r6Deg),
    Polynomial.resultant_C_mul_left]
  rw [show 2=0+2 by decide,Polynomial.resultant_add_left_deg _ _ _ _ _ (le_of_eq d71r7Deg),
    d71r6Lead,Polynomial.resultant_comm d71r7 d71r6 0 1,d71rR6]; norm_num
private def d71rQ4 : Poly := C (13488529877/32035630225:ℚ) + C (-109286/178985:ℚ)*X
private lemma d71rR4 : d71r4.resultant d71r5 3 2=320952409406956353636 := by
  have h : d71r4=C (17915144694/32035630225:ℚ)*d71r6+d71r5*d71rQ4 := by
    apply Polynomial.funext; intro x; norm_num [d71r4,d71r5,d71rQ4,d71r6,eval_ofNat]; ring
  have qd0 : d71rQ4.natDegree≤1 := by unfold d71rQ4; compute_degree
  have qd : d71rQ4.natDegree+2≤3 := by omega
  rw [h,Polynomial.resultant_add_mul_left _ _ _ _ _ qd (le_of_eq d71r5Deg),
    Polynomial.resultant_C_mul_left]
  rw [show 3=1+2 by decide,Polynomial.resultant_add_left_deg _ _ _ _ _ (le_of_eq d71r6Deg),
    d71r5Lead,Polynomial.resultant_comm d71r6 d71r5 1 2,d71rR5]; norm_num
private def d71rQ3 : Poly := C (-58016857/5971714898:ℚ) + C (-849/54643:ℚ)*X
private lemma d71rR3 : d71r3.resultant d71r4 4 3=89357277532510389482874 := by
  have h : d71r3=C (17058957/5971714898:ℚ)*d71r5+d71r4*d71rQ3 := by
    apply Polynomial.funext; intro x; norm_num [d71r3,d71r4,d71rQ3,d71r5,eval_ofNat]; ring
  have qd0 : d71rQ3.natDegree≤1 := by unfold d71rQ3; compute_degree
  have qd : d71rQ3.natDegree+3≤4 := by omega
  rw [h,Polynomial.resultant_add_mul_left _ _ _ _ _ qd (le_of_eq d71r4Deg),
    Polynomial.resultant_C_mul_left]
  rw [show 4=2+2 by decide,Polynomial.resultant_add_left_deg _ _ _ _ _ (le_of_eq d71r5Deg),
    d71r4Lead,Polynomial.resultant_comm d71r5 d71r4 2 3,d71rR4]; norm_num
private def d71rQ2 : Poly := C (1907/240267:ℚ) + C (17/283:ℚ)*X
private lemma d71rR2 : d71r2.resultant d71r3 5 4=539287269436602216 := by
  have h : d71r2=C (289/240267:ℚ)*d71r4+d71r3*d71rQ2 := by
    apply Polynomial.funext; intro x; norm_num [d71r2,d71r3,d71rQ2,d71r4,eval_ofNat]; ring
  have qd0 : d71rQ2.natDegree≤1 := by unfold d71rQ2; compute_degree
  have qd : d71rQ2.natDegree+4≤5 := by omega
  rw [h,Polynomial.resultant_add_mul_left _ _ _ _ _ qd (le_of_eq d71r3Deg),
    Polynomial.resultant_C_mul_left]
  rw [show 5=3+2 by decide,Polynomial.resultant_add_left_deg _ _ _ _ _ (le_of_eq d71r4Deg),
    d71r3Lead,Polynomial.resultant_comm d71r4 d71r3 3 4,d71rR3]; norm_num
private def d71rQ1 : Poly := C (-32/867:ℚ) + C (7/102:ℚ)*X
private lemma d71rR1 : d71r1.resultant d71r2 6 5=101100998844839 := by
  have h : d71r1=C (49/1734:ℚ)*d71r3+d71r2*d71rQ1 := by
    apply Polynomial.funext; intro x; norm_num [d71r1,d71r2,d71rQ1,d71r3,eval_ofNat]; ring
  have qd0 : d71rQ1.natDegree≤1 := by unfold d71rQ1; compute_degree
  have qd : d71rQ1.natDegree+5≤6 := by omega
  rw [h,Polynomial.resultant_add_mul_left _ _ _ _ _ qd (le_of_eq d71r2Deg),
    Polynomial.resultant_C_mul_left]
  rw [show 6=4+2 by decide,Polynomial.resultant_add_left_deg _ _ _ _ _ (le_of_eq d71r3Deg),
    d71r2Lead,Polynomial.resultant_comm d71r3 d71r2 4 5,d71rR2]; norm_num
private def d71rQ0 : Poly := C (-2/49:ℚ) + C (1/7:ℚ)*X
private lemma d71rR0 : d71r0.resultant d71r1 7 6=357911 := by
  have h : d71r0=C (1/49:ℚ)*d71r2+d71r1*d71rQ0 := by
    apply Polynomial.funext; intro x; norm_num [d71r0,d71r1,d71rQ0,d71r2,eval_ofNat]; ring
  have qd0 : d71rQ0.natDegree≤1 := by unfold d71rQ0; compute_degree
  have qd : d71rQ0.natDegree+6≤7 := by omega
  rw [h,Polynomial.resultant_add_mul_left _ _ _ _ _ qd (le_of_eq d71r1Deg),
    Polynomial.resultant_C_mul_left]
  rw [show 7=5+2 by decide,Polynomial.resultant_add_left_deg _ _ _ _ _ (le_of_eq d71r2Deg),
    d71r1Lead,Polynomial.resultant_comm d71r2 d71r1 5 6,d71rR1]; norm_num
private lemma d71rDer : d71r0.derivative=d71r1 := by
  simp [d71r0,d71r1,derivative_add,derivative_mul,derivative_pow,derivative_ofNat,map_ofNat]; ring
private lemma d71rDisc : d71r0.discr=(-357911:ℚ) := by
  have pos : 0<d71r0.degree := Polynomial.natDegree_pos_iff_degree_pos.mp (by rw [d71r0Deg]; decide)
  have h := Polynomial.resultant_deriv pos
  rw [d71r0Deg,d71rDer,show 7-1=6 by decide,d71rR0,Polynomial.leadingCoeff,d71r0Deg,
    d71r0Lead] at h; norm_num at h ⊢; linarith
private lemma d71rSep : d71r0.Separable := by
  change IsCoprime d71r0 d71r0.derivative
  by_contra h; have z := Polynomial.resultant_eq_zero_iff.mpr ⟨Or.inl (fun e => by
      have h := d71r0Deg; rw [e] at h; simp at h),h⟩
  change d71r0.resultant d71r0.derivative d71r0.natDegree d71r0.derivative.natDegree=0 at z
  rw [d71r0Deg,d71rDer,d71r1Deg,d71rR0] at z; norm_num at z
private lemma d71Discriminant : (d71F ℚ).discr=-357911 := by
  rw [show d71F ℚ=d71r0 by unfold d71F d71r0; ring]; exact d71rDisc
private def d71f1 : Poly := C (272/81:ℚ) + C (-355/81:ℚ)*X + C (-92/81:ℚ)*X^2 + C
    (628/81:ℚ)*X^3 + C (-8/9:ℚ)*X^4 + X^5
private def d71y1 : Poly := C (-64/81:ℚ) + C (11/81:ℚ)*X + C (100/81:ℚ)*X^2 + C
    (1/81:ℚ)*X^3 + C (2/9:ℚ)*X^4
private def d71f2 : Poly := (-1) + C (17/4:ℚ)*X + X^2 + X^3
private def d71y2 : Poly := C (-5/4:ℚ)*X + C (-1/2:ℚ)*X^2
private lemma d71eq0 : inter d71Y=C (81:ℚ)*((d71F ℚ)*d71f1) := by
  apply Polynomial.funext; intro u; norm_num [inter,d71F,d71Y,d71f1,d71y1,eval_ofNat]; ring
private lemma d71cong0 : d71f1 ∣ invY d71Y-d71y1 := by
  use 5 + (-9)*X; apply Polynomial.funext; intro u
  norm_num [invY,d71F,d71Y,d71f1,d71y1,eval_ofNat]; ring
private lemma d71eq1 : inter d71y1=C (4/81:ℚ)*(d71f1*d71f2) := by
  apply Polynomial.funext; intro u; norm_num [inter,d71f1,d71y1,d71f2,d71y2,eval_ofNat]; ring
private lemma d71cong1 : d71f2 ∣ invY d71y1-d71y2 := by
  use C (17/81:ℚ) + C (-2/9:ℚ)*X; apply Polynomial.funext; intro u
  norm_num [invY,d71f1,d71y1,d71f2,d71y2,eval_ofNat]; ring
private lemma d71eq2 : inter d71y2=C (1/4:ℚ)*(d71f2*X) := by
  apply Polynomial.funext; intro u; norm_num [inter,d71f2,d71y2,eval_ofNat]; ring
private lemma d71cong2 : X ∣ invY d71y2-(-1) := by
  use C (5/4:ℚ) + C (1/2:ℚ)*X; apply Polynomial.funext; intro u
  norm_num [invY,d71f2,d71y2,eval_ofNat]; ring
private lemma d71Point {K : Type*} [Field K] [Algebra ℚ K] (x : K) (h : aeval x (d71F ℚ) = 0) :
    (W K).toAffine.Equation x (aeval x d71Y) := by
  apply onRoots (d71F ℚ) _ _ x h; rw [d71eq0]; exact ⟨_,mul_left_comm ..⟩
private lemma d71f2NZ : d71f2≠0 := by
  intro h; have v := congrArg (Polynomial.eval (1:ℚ)) h
  norm_num [d71f2,eval_ofNat] at v
private lemma d71f1NZ : d71f1≠0 := by
  intro h; have v := congrArg (Polynomial.eval (1:ℚ)) h
  norm_num [d71f1,eval_ofNat] at v
private lemma d71Trace (H : DivisorRule) : tr (d71F ℚ) d71Y=pt 0 ((-1)) := by
  rw [divStep H _ _ _ _ (81:ℚ) d71Irr.ne_zero d71f1NZ (by norm_num) d71eq0 d71cong0]
  rw [divStep H _ _ _ _ (4/81:ℚ) d71f1NZ d71f2NZ (by norm_num) d71eq1 d71cong1]
  rw [divStep H _ _ _ _ (1/4:ℚ) d71f2NZ (X_ne_zero) (by norm_num) d71eq2 d71cong2]
  rw [endPt]; simp
end
end ImaginaryThirtySeven
open ImaginaryThirtySeven Polynomial
attribute [local instance] ImaginaryThirtySeven.eqL


/-- **Three Heegner orbit sums on the conductor-thirty-seven curve.**
On E: y²+y=x³−x, let x run over the roots of the following abscissa polynomials F.
For D=−83 take F=x³+5x²+10x+4 and Y=−1−3x−x². For D=−47 take
F=x⁵−x⁴+x³+x²−2x+1 and Y=−1+x+x⁴. For D=−71 take
F=x⁷−2x⁶+9x⁵−10x⁴−x³+8x²−5x+1 and Y=−17+52x−35x²−49x³+74x⁴−13x⁵+9x⁶.
Each (x,Y) is an algebraic point: the ordinate already lies in the abscissa field.
Reduction modulo 3 gives degrees 3, 5 and 7, respectively. The polynomial discriminants
are −332, 2209 and −357911. The quadratic orders have class numbers 3, 5 and 7; 37 splits
in each. Identifying F with the Heegner abscissa polynomial is a source input.

Assuming `DivisorRule`, which Lean takes as a hypothesis and does not prove, the elliptic
sums over the geometric roots are (0,0), (0,−1), (0,−1) with these signs.
Indeed the graph of the ordinate cuts out a principal divisor, whose points, counted with
multiplicity, sum to zero in the group law. Using this standard divisor rule, remove F
from the intersection polynomial and negate the residual ordinates. Repetition ends at x=0;
a repeated residual root must contribute with its multiplicity.

Source: H. Darmon, *Heegner points, Stark-Heegner points, and values of L-series*,
[§2.4, p. 10](https://www.math.mcgill.ca/darmon/pub/Articles/Research/45.ICM-lecture/paper.pdf#page=10)
gives the three abscissa polynomials. The ordinates and sums are derived from the cubic. -/
public theorem three_heegner_orbit_sums_on_the_conductor_thirty_seven_curve :
    (Irreducible (d83F ℚ) ∧ Module.finrank ℚ (AdjoinRoot (d83F ℚ))=3 ∧
      (∀ {K : Type} [Field K] [Algebra ℚ K] (x : K),aeval x (d83F ℚ)=0 →
        (W K).toAffine.Equation x (aeval x d83Y)) ∧
      (DivisorRule → tr (d83F ℚ) d83Y=pt 0 (0)) ∧ (d83F ℚ).discr=(-332) ∧ gaussClassNumber
        (-83)=3 ∧ (∃ u : ZMod 37,u^2=(-83) ∧ u≠0)) ∧
    (Irreducible (d47F ℚ) ∧ Module.finrank ℚ (AdjoinRoot (d47F ℚ))=5 ∧
      (∀ {K : Type} [Field K] [Algebra ℚ K] (x : K),aeval x (d47F ℚ)=0 →
        (W K).toAffine.Equation x (aeval x d47Y)) ∧
      (DivisorRule → tr (d47F ℚ) d47Y=pt 0 (-1)) ∧ (d47F ℚ).discr=(2209) ∧ gaussClassNumber
        (-47)=5 ∧ (∃ u : ZMod 37,u^2=(-47) ∧ u≠0)) ∧
    (Irreducible (d71F ℚ) ∧ Module.finrank ℚ (AdjoinRoot (d71F ℚ))=7 ∧
      (∀ {K : Type} [Field K] [Algebra ℚ K] (x : K),aeval x (d71F ℚ)=0 →
        (W K).toAffine.Equation x (aeval x d71Y)) ∧
      (DivisorRule → tr (d71F ℚ) d71Y=pt 0 (-1)) ∧ (d71F ℚ).discr=(-357911) ∧
        gaussClassNumber (-71)=7 ∧ (∃ u : ZMod 37,u^2=(-71) ∧ u≠0)) := by
  exact ⟨⟨d83Irr,(degField _ d83Irr).trans (d83Deg ℚ),fun x h => d83Point x h,d83Trace,
    d83Discriminant,by decide +kernel,by decide +kernel⟩,
    ⟨d47Irr,(degField _ d47Irr).trans (d47Deg ℚ),fun x h => d47Point x h,d47Trace,
      d47Discriminant,by decide +kernel,by decide +kernel⟩,
    ⟨d71Irr,(degField _ d71Irr).trans (d71Deg ℚ),fun x h => d71Point x h,d71Trace,
      d71Discriminant,by decide +kernel,by decide +kernel⟩⟩
end MetaMathlibExt
