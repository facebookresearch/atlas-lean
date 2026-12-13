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
public import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Tactic

namespace MetaMathlibExt
namespace RealSeventyNine
open Polynomial WeierstrassCurve WeierstrassCurve.Affine
noncomputable section
public abbrev Poly := ℚ[X]
/-- The Weierstrass model of discriminant 79, elliptic where 79 is invertible. -/
@[expose] public def W (R : Type*) [CommRing R] : WeierstrassCurve R := ⟨1,1,1,-2,0⟩
public abbrev L := AlgebraicClosure ℚ
public abbrev E := (W L).toAffine
public local instance eqL : DecidableEq L := Classical.decEq _
private local instance good : E.IsElliptic := (isElliptic_iff _).mpr (isUnit_iff_ne_zero.mpr
    (by norm_num [E,W,Δ,b₂,b₄,b₆,b₈]))
/-- Intersection of the cubic with the graph of an ordinate polynomial. -/
public def inter (y : Poly) := y^2+(1*X+1)*y-(X^3+(1)*X^2+(-2)*X+(0))
private lemma onRoots {K : Type*} [Field K] [Algebra ℚ K] (f y : Poly) (h : f ∣ inter y)
    (x : K) (hx : aeval x f = 0) :
    (W K).toAffine.Equation x (aeval x y) := by
  have eq := aeval_eq_zero_of_dvd_aeval_eq_zero h hx; unfold inter at eq
  rw [equation_iff]; dsimp [W]
  simp only [map_add,map_mul,map_pow,map_sub,map_neg,map_one,map_zero,map_ofNat,aeval_X] at eq
  linear_combination eq
/-- The affine point with these coordinates, or zero off the curve. -/
public def pt (x y : L) : E.Point := by
  classical
  exact if h : E.Equation x y then Point.some x y (equation_iff_nonsingular.mp h) else 0
/-- Elliptic sum over `f.aroots L`, the roots of `f` with multiplicity, empty by convention at
`f = 0`. -/
public def tr (f y : Poly) : E.Point := ((f.aroots L).map (fun x => pt x (aeval x y))).sum
/-- The principal-divisor sum rule for the functions Y−y(X). -/
public def DivisorRule := ∀ y : Poly,inter y≠0 → tr (inter y) y=0
private def invY (y : Poly) := -y-(1*X)-1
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
      simp only [invY,map_neg,map_sub,map_mul,map_one,aeval_X] at hzero
      dsimp [E,W,negY]; linear_combination -hzero
    rw [hv]; unfold pt; rw [dite_eq_left on,dite_eq_left ((equation_neg ..).mpr on),Point.neg_some]
  rw [sum] at total; rw [negs]; exact eq_neg_of_add_eq_zero_left total
private lemma endPt (y : Poly) : tr X y=pt 0 (aeval 0 y) := by rw [tr,aroots_X]; simp
private lemma degField (f : Poly) (hf : Irreducible f) : Module.finrank ℚ
    (AdjoinRoot f)=f.natDegree :=
  (AdjoinRoot.powerBasis hf.ne_zero).finrank.trans (AdjoinRoot.powerBasis_dim hf.ne_zero)
/-- For a positive nonsquare discriminant D: reduced complete quotients (b+√D)/(2a), each
determined by its pair (a,b). -/
public def states (D : ℕ) : Finset (ℕ×ℕ) :=
  ((Finset.range (D.sqrt+1)).product (Finset.range (D.sqrt+1))).filter fun z =>
    let a := z.1; let b := z.2
    0<a ∧ 0<b ∧ b*b<D ∧ 2*a≤D.sqrt+b ∧ D<(2*a+b)^2 ∧
      (4*a) ∣ D-b*b ∧ Nat.gcd a (Nat.gcd b ((D-b*b)/(4*a)))=1
/-- On a state of a positive nonsquare discriminant D (an element of `states D`): taking the
reciprocal after subtracting the integer part. -/
public def step (D : ℕ) (z : ℕ × ℕ) : ℕ×ℕ :=
  let b := 2*z.1*((D.sqrt+z.2)/(2*z.1))-z.2
  ((D-b^2)/(4*z.1),b)
private def key (D : ℕ) (z : ℕ × ℕ) := z.1 * (D.sqrt + 1) + z.2
/-- For a positive nonsquare discriminant D: least representatives of the reduction cycles; the
search horizon is the state count. -/
public def reps (D : ℕ) := (states D).filter fun z =>
  ∀ i∈Finset.range (states D).card,key D z≤key D ((step D)^[i] z)
private def cycle (D : ℕ) (l : List (ℕ × ℕ)) := l.map (step D) = l.rotate 1 ∧ l.Nodup
private def orbs401 : List (List (ℕ×ℕ)) :=
  [[(1,19), (10,19), (10,1)],
    [(2,17), (5,19), (14,11)],
    [(2,19), (14,17), (5,11)],
    [(4,15), (7,17), (10,11), (8,9), (11,7)],
    [(4,17), (11,15), (8,7), (10,9), (7,11)]]
private lemma class401 : (states 401)=(orbs401.flatten).toFinset ∧
    (∀ l∈orbs401,l.map (step 401)=l.rotate 1) ∧ orbs401.flatten.Nodup ∧
    (reps 401).card=5 := by decide +kernel
private def orbs577 : List (List (ℕ×ℕ)) :=
  [[(1,23), (12,23), (12,1)],
    [(2,21), (6,23), (17,13)],
    [(2,23), (17,21), (6,13)],
    [(3,19), (4,23), (18,17)],
    [(3,23), (18,19), (4,17)],
    [(6,17), (9,19), (8,17), (11,15), (12,7)],
    [(6,19), (12,17), (11,7), (8,15), (9,17)]]
private lemma class577 : (states 577)=(orbs577.flatten).toFinset ∧
    (∀ l∈orbs577,l.map (step 577)=l.rotate 1) ∧ orbs577.flatten.Nodup ∧
    (reps 577).card=7 := by decide +kernel
private local instance primeThree : Fact (Nat.Prime 3) := ⟨by decide⟩
private local instance primeSeven : Fact (Nat.Prime 7) := ⟨by decide⟩
/-- The abscissa polynomial, of degree 5 over nontrivial rings. -/
public def d401F (R : Type*) [CommRing R] : R[X] := 3 + X + (-31)*X^2 + 47*X^3 + (-20)*X^4 + X^5
private lemma d401Deg (R : Type*) [CommRing R] [Nontrivial R] : (d401F R).natDegree=5 := by
  unfold d401F; compute_degree!
private lemma d401Mod : Irreducible (d401F (ZMod 7)) := by
  let f := d401F (ZMod 7); let a := AdjoinRoot.root f
  have p0 : (7:AdjoinRoot f)=0 := by
    simpa only [map_ofNat,map_zero] using congrArg (AdjoinRoot.of f) (by decide +kernel :
      (7:ZMod 7)=0)
  have rel : 3 + a + (-31)*a^2 + 47*a^3 + (-20)*a^4 + a^5=0 := by
    have hm : (AdjoinRoot.mk f) f=0 := AdjoinRoot.mk_self
    change (AdjoinRoot.mk f) (3 + X + (-31)*X^2 + 47*X^3 + (-20)*X^4 + X^5)=0 at hm
    simpa only [map_add,map_neg,map_mul,map_pow,map_ofNat,map_one,AdjoinRoot.mk_X] using hm
  have h1 : a^(7^1)=5 + 2*a^3 + 5*a^4 := by
    rw [pow_one]
    linear_combination (3 + 6*a + a^2)*rel+((-2) + (-3)*a + 12*a^2 + 6*a^3 +
      (-28)*a^4 + 10*a^5 + 2*a^6)*p0
  have h2 : a^(7^2)=6*a + 5*a^2 + 4*a^3 := by
    rw [show 7^2=(7^1)*7 by decide,pow_mul,h1]
    linear_combination (4 + 6*a + 5*a^2 + a^3 + 5*a^4 + 4*a^5 + 3*a^6 + 2*a^7 + 3*a^8 +
      2*a^10 + 2*a^11 + 2*a^12 + 4*a^13 + 6*a^14 + 2*a^15 + 2*a^16 + a^17 + 2*a^18 + 6*a^19 +
        4*a^20 + a^21 + 2*a^22 + 5*a^23)*rel+(11159 + (-4)*a + 14*a^2 + 31248*a^3 + 78116*a^4
          + (-15)*a^5 + 37527*a^6 + 187485*a^7 + 234374*a^8 + 24999*a^9 + 187507*a^10 +
          468734*a^11 + 400641*a^12 + 99993*a^13 + 374998*a^14 + 627408*a^15 + 420629*a^16 +
          149979*a^17 + 375331*a^18 + 473543*a^19 + 264380*a^20 + 100033*a^21 + 187802*a^22 +
          189892*a^23 + 88137*a^24 + 25011*a^25 + 37472*a^26 + 31264*a^27 + 11160*a^28)*p0
  have h3 : a^(7^3)=6*a + 5*a^2 + 3*a^3 + 2*a^4 := by
    rw [show 7^3=(7^2)*7 by decide,pow_mul,h2]
    linear_combination (5*a + 6*a^2 + 2*a^3 + a^4 + 4*a^5 + 2*a^6 + a^7 + a^8 + 5*a^9 +
      5*a^10 + 3*a^11 + 2*a^12 + 6*a^13 + 5*a^14 + 3*a^15 + 4*a^16)*rel+((-3)*a +
        (-4)*a^2 + 20*a^3 + (-8)*a^4 + (-19)*a^5 + 6*a^6 + 40006*a^7 + 233264*a^8 +
          769824*a^9 + 1743120*a^10 + 2992264*a^11 + 4052690*a^12 + 4450461*a^13 +
          4003560*a^14 + 2966999*a^15 + 1801185*a^16 + 886588*a^17 + 344331*a^18 +
          101357*a^19 + 20491*a^20 + 2340*a^21)*p0
  have h4 : a^(7^4)=1 + a + 4*a^2 + 5*a^3 := by
    rw [show 7^4=(7^3)*7 by decide,pow_mul,h3]
    linear_combination (2 + 6*a + a^2 + 3*a^3 + a^4 + 3*a^5 + 2*a^6 + 6*a^7 + 3*a^8 + 5*a^9 +
      6*a^10 + 4*a^12 + 2*a^14 + 3*a^16 + 6*a^17 + 5*a^18 + a^19 + 3*a^20 + 6*a^21 + 5*a^22 +
        2*a^23)*rel+((-1) + (-3)*a + 7*a^2 + 11*a^3 + (-31)*a^4 + 22*a^5 +
          (-15)*a^6 + 40003*a^7 + 233269*a^8 + 723187*a^9 + 1603127*a^10 + 2809530*a^11 +
          4084235*a^12 + 5078895*a^13 + 5504614*a^14 + 5262257*a^15 + 4475064*a^16 +
          3401632*a^17 + 2316991*a^18 + 1415024*a^19 + 773240*a^20 + 376557*a^21 +
          162351*a^22 + 61243*a^23 + 19886*a^24 + 5416*a^25 + 1184*a^26 + 197*a^27 + 18*a^28)*p0
  have h5 : a^(7^5)=a := by
    rw [show 7^5=(7^4)*7 by decide,pow_mul,h4]
    linear_combination (5 + 5*a + a^2 + a^3 + 3*a^5 + 5*a^7 + 4*a^9 + a^10 + 2*a^11 + 6*a^12
      + 4*a^13 + a^14 + 2*a^15 + 5*a^16)*rel+((-2) + (-2)*a + 28*a^2 + 22*a^3 + 128*a^4 +
        528*a^5 + 1631*a^6 + 4648*a^7 + 11703*a^8 + 26777*a^9 + 55192*a^10 + 102880*a^11 +
          173067*a^12 + 262027*a^13 + 353950*a^14 + 423962*a^15 + 443042*a^16 + 394387*a^17 +
          290636*a^18 + 165597*a^19 + 62514*a^20 + 11160*a^21)*p0
  apply (irreducible_iff_dvd_X_pow_card_pow_sub_X_and_isCoprime (by rw [d401Deg]; decide)).mpr
  rw [d401Deg,Nat.card_zmod]; constructor
  · apply AdjoinRoot.mk_eq_zero.mp; rw [map_sub,map_pow,AdjoinRoot.mk_X,sub_eq_zero]; exact h5
  · intro m dm ne
    obtain rfl : m=1 := ((Nat.dvd_prime (by decide : Nat.Prime 5)).mp dm).resolve_right ne
    rw [pow_one]; have z : (7:(ZMod 7)[X])=0 := by
      simpa only [map_ofNat,map_zero] using congrArg (C (R:=ZMod 7)) (by decide +kernel :
        (7:ZMod 7)=0)
    refine ⟨5 + 3*X + 6*X^2 + 2*X^3 + 2*X^4 + 2*X^5 + 2*X^6,6*X + 3*X^3 + 5*X^4,?_⟩; unfold d401F
    linear_combination (2 + 2*X + (-20)*X^2 + 22*X^3 + (-20)*X^4 + 24*X^5 + (-11)*X^6 + 8*X^9
      + (-5)*X^10 + X^11)*z
private lemma d401Irr : Irreducible (d401F ℚ) := by
  have mo : (d401F ℤ).Monic := by unfold d401F; monicity!
  have z : Irreducible (d401F ℤ) := by
    apply Monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod 7)) _ mo
    simpa [d401F,map_ofNat] using d401Mod
  simpa [d401F,map_ofNat] using (IsPrimitive.Int.irreducible_iff_irreducible_map_cast
    mo.isPrimitive).mp z
/-- The chosen ordinate as a polynomial in the abscissa. -/
public def d401Y : Poly := 2*X + C (-29/3:ℚ)*X^2 + C (19/3:ℚ)*X^3 + C (-1/3:ℚ)*X^4
private def d401Bounds : Fin 5→ℚ×ℚ := ![(-25/100,-24/100), (65/100,66/100), (70/100,71/100),
    (148/100,149/100), (1740/100,1741/100)]
private lemma d401Real : Nat.card ((d401F ℚ).rootSet ℝ)=5 := by
  let lr := d401Bounds
  have changeSign (i : Fin 5) : ((d401F ℚ).eval (lr i).1)*((d401F ℚ).eval (lr i).2)<0 := by
    fin_cases i <;> norm_num [lr,d401Bounds,d401F,eval_ofNat]
  have eq (a : ℚ) : aeval (a:ℝ) (d401F ℚ)=(((d401F ℚ).eval a:ℚ):ℝ) := by
    simp [d401F,eval_ofNat,map_ofNat]
  have hit (i : Fin 5) : ∃ x : ℝ,x∈Set.Ioo ((lr i).1:ℝ) ((lr i).2:ℝ) ∧ aeval x (d401F ℚ)=0 := by
    have lo : ((lr i).1:ℝ)<((lr i).2:ℝ) := by
      exact_mod_cast (by decide +kernel : ∀ j,(lr j).1<(lr j).2) i
    have sg : aeval ((lr i).1:ℝ) (d401F ℚ)*aeval ((lr i).2:ℝ) (d401F ℚ)<0 := by
      rw [eq,eq]; exact_mod_cast changeSign i
    rcases mul_neg_iff.mp sg with ⟨a,b⟩|⟨a,b⟩
    · exact intermediate_value_Ioo' lo.le (d401F ℚ).continuous_aeval.continuousOn ⟨b,a⟩
    · exact intermediate_value_Ioo lo.le (d401F ℚ).continuous_aeval.continuousOn ⟨a,b⟩
  choose r hr using hit
  let vals : Fin 5→↥((d401F ℚ).rootSet ℝ) := fun i => ⟨r i,(mem_rootSet_of_ne
    d401Irr.ne_zero).mpr (hr i).2⟩
  have increasing : StrictMono r := by
    intro i j l
    have sep : (lr i).2≤(lr j).1 := (by decide +kernel : ∀ i j : Fin 5,i<j →
      (lr i).2≤(lr j).1) i j l
    exact ((hr i).1.2).trans_le ((show ((lr i).2:ℝ)≤((lr j).1:ℝ) by exact_mod_cast sep).trans
      (hr j).1.1.le)
  have lo := Nat.card_le_card_of_injective vals (fun i j h => increasing.injective
    (congrArg Subtype.val h)); rw [Nat.card_fin] at lo
  have hi := Polynomial.ncard_rootSet_le (d401F ℚ) ℝ; rw [d401Deg] at hi
  exact le_antisymm (by simpa only [Nat.card_coe_set_eq] using hi) lo
private def d401f1 : Poly := 12*X + (-18)*X^2 + X^3
private def d401y1 : Poly := (-1) + X + C (-1/3:ℚ)*X^2
private lemma d401eq0 : inter d401Y=C (1/9:ℚ)*((d401F ℚ)*d401f1) := by
  apply Polynomial.funext; intro u; norm_num [inter,d401F,d401Y,d401f1,d401y1,eval_ofNat]; ring
private lemma d401cong0 : d401f1 ∣ invY d401Y-d401y1 := by
  use C (-1/3:ℚ) + C (1/3:ℚ)*X; apply Polynomial.funext; intro u
  norm_num [invY,d401F,d401Y,d401f1,d401y1,eval_ofNat]; ring
private lemma d401eq1 : inter d401y1=C (1/9:ℚ)*(d401f1*X) := by
  apply Polynomial.funext; intro u; norm_num [inter,d401f1,d401y1,eval_ofNat]; ring
private lemma d401cong1 : X ∣ invY d401y1-0 := by
  use (-2) + C (1/3:ℚ)*X; apply Polynomial.funext; intro u
  norm_num [invY,d401f1,d401y1,eval_ofNat]; ring
private lemma d401Point {K : Type*} [Field K] [Algebra ℚ K] (x : K) (h : aeval x (d401F ℚ) = 0) :
    (W K).toAffine.Equation x (aeval x d401Y) := by
  apply onRoots (d401F ℚ) _ _ x h; rw [d401eq0]; exact ⟨_,mul_left_comm ..⟩
private lemma d401f1NZ : d401f1≠0 := by
  intro h; have v := congrArg (Polynomial.eval (1:ℚ)) h
  norm_num [d401f1,eval_ofNat] at v
private lemma d401Trace (H : DivisorRule) : tr (d401F ℚ) d401Y=pt 0 (0) := by
  rw [divStep H _ _ _ _ (1/9:ℚ) d401Irr.ne_zero d401f1NZ (by norm_num) d401eq0 d401cong0]
  rw [divStep H _ _ _ _ (1/9:ℚ) d401f1NZ (X_ne_zero) (by norm_num) d401eq1 d401cong1]
  rw [endPt]; simp
/-- The abscissa polynomial, of degree 7 over nontrivial rings. -/
public def d577F (R : Type*) [CommRing R] : R[X] := (-1) + 2*X + 32*X^2 + (-40)*X^3 +
    (-51)*X^4 + 74*X^5 + (-22)*X^6 + X^7
private lemma d577Deg (R : Type*) [CommRing R] [Nontrivial R] : (d577F R).natDegree=7 := by
  unfold d577F; compute_degree!
private lemma d577Mod : Irreducible (d577F (ZMod 3)) := by
  let f := d577F (ZMod 3); let a := AdjoinRoot.root f
  have p0 : (3:AdjoinRoot f)=0 := by
    simpa only [map_ofNat,map_zero] using congrArg (AdjoinRoot.of f) (by decide +kernel :
      (3:ZMod 3)=0)
  have rel : (-1) + 2*a + 32*a^2 + (-40)*a^3 + (-51)*a^4 + 74*a^5 + (-22)*a^6 + a^7=0 := by
    have hm : (AdjoinRoot.mk f) f=0 := AdjoinRoot.mk_self
    change (AdjoinRoot.mk f) ((-1) + 2*X + 32*X^2 + (-40)*X^3 + (-51)*X^4 + 74*X^5 +
      (-22)*X^6 + X^7)=0 at hm
    simpa only [map_add,map_neg,map_mul,map_pow,map_ofNat,map_one,AdjoinRoot.mk_X] using hm
  have h1 : a^(3^1)=a^3 := by
    rw [pow_one]
  have h2 : a^(3^2)=2 + a^2 + a^3 + 2*a^4 := by
    rw [show 3^2=(3^1)*3 by decide,pow_mul,h1]
    linear_combination (2 + a + a^2)*rel+((-1)*a + (-22)*a^2 + 15*a^3 + 36*a^4 +
      (-19)*a^5 + 7*a^6 + (-18)*a^7 + 7*a^8)*p0
  have h3 : a^(3^3)=2 + a + 2*a^2 + 2*a^4 + a^6 := by
    rw [show 3^3=(3^2)*3 by decide,pow_mul,h2]
    linear_combination (a + a^2 + a^3 + 2*a^4 + 2*a^5)*rel+(2 + 3*a^2 + (-7)*a^3 + 12*a^4 +
      23*a^5 + (-7)*a^6 + 14*a^7 + 54*a^8 + (-4)*a^9 + (-29)*a^10 + 18*a^11 + 2*a^12)*p0
  have h4 : a^(3^4)=a + 2*a^2 + a^3 + a^4 + a^5 + a^6 := by
    rw [show 3^4=(3^3)*3 by decide,pow_mul,h3]
    linear_combination (1 + a^2 + a^3 + 2*a^4 + 2*a^5 + 2*a^6 + 2*a^9 + a^10 + a^11)*rel+(3 +
      3*a + (-1)*a^2 + 21*a^3 + 24*a^4 + (-11)*a^5 + 40*a^6 + 8*a^7 + 47*a^8 + 27*a^9 +
        18*a^10 + (-53)*a^11 + 42*a^12 + 37*a^13 + (-13)*a^14 + 7*a^15 + (-16)*a^16 + 7*a^17)*p0
  have h5 : a^(3^5)=1 + 2*a + a^2 + 2*a^4 + 2*a^6 := by
    rw [show 3^5=(3^4)*3 by decide,pow_mul,h4]
    linear_combination (1 + a + 2*a^2 + a^3 + a^4 + a^5 + a^6 + a^7 + a^8 + 2*a^9 + a^10 +
      a^11)*rel+((-1)*a + (-11)*a^2 + 2*a^3 + 10*a^4 + 13*a^5 + 26*a^6 + (-13)*a^7 + 22*a^8 +
        17*a^9 + 16*a^10 + 4*a^11 + 26*a^12 + 28*a^13 + (-6)*a^14 + 10*a^15 +
          (-16)*a^16 + 8*a^17)*p0
  have h6 : a^(3^6)=2 + a + 2*a^4 + 2*a^5 + 2*a^6 := by
    rw [show 3^6=(3^5)*3 by decide,pow_mul,h5]
    linear_combination (1 + 2*a^2 + a^3 + 2*a^4 + 2*a^5 + a^6 + a^9 + 2*a^10 + 2*a^11)*rel+(a
      + (-5)*a^2 + 19*a^3 + 2*a^4 + 46*a^6 + (-12)*a^7 + 58*a^8 + 21*a^9 + (-4)*a^10 +
        (-6)*a^11 + 12*a^12 + 30*a^13 + 48*a^14 + (-8)*a^15 + (-27)*a^16 + 14*a^17 + 2*a^18)*p0
  have h7 : a^(3^7)=a := by
    rw [show 3^7=(3^6)*3 by decide,pow_mul,h6]
    linear_combination (1 + 2*a^2 + 2*a^3 + 2*a^4 + 2*a^5 + 2*a^6 + 2*a^7 + 2*a^8 + a^9 +
      2*a^10 + 2*a^11)*rel+(3 + 3*a + (-8)*a^2 + 13*a^3 + 3*a^4 + (-4)*a^5 + 64*a^6 +
        (-1)*a^7 + 14*a^8 + 23*a^9 + 36*a^10 + 42*a^11 + 8*a^12 + (-1)*a^13 + 66*a^14 +
          10*a^15 + (-19)*a^16 + 22*a^17 + 2*a^18)*p0
  apply (irreducible_iff_dvd_X_pow_card_pow_sub_X_and_isCoprime (by rw [d577Deg]; decide)).mpr
  rw [d577Deg,Nat.card_zmod]; constructor
  · apply AdjoinRoot.mk_eq_zero.mp; rw [map_sub,map_pow,AdjoinRoot.mk_X,sub_eq_zero]; exact h7
  · intro m dm ne
    obtain rfl : m=1 := ((Nat.dvd_prime (by decide : Nat.Prime 7)).mp dm).resolve_right ne
    rw [pow_one]; have z : (3:(ZMod 3)[X])=0 := by
      simpa only [map_ofNat,map_zero] using congrArg (C (R:=ZMod 3)) (by decide +kernel :
        (3:ZMod 3)=0)
    refine ⟨2 + X + X^2,2*X + 2*X^2 + 2*X^4 + 2*X^6,?_⟩; unfold d577F
    linear_combination ((-1) + X + 21*X^2 + (-16)*X^3 + (-36)*X^4 + 19*X^5 +
      (-7)*X^6 + 18*X^7 + (-7)*X^8 + X^9)*z
private lemma d577Irr : Irreducible (d577F ℚ) := by
  have mo : (d577F ℤ).Monic := by unfold d577F; monicity!
  have z : Irreducible (d577F ℤ) := by
    apply Monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod 3)) _ mo
    simpa [d577F,map_ofNat] using d577Mod
  simpa [d577F,map_ofNat] using (IsPrimitive.Int.irreducible_iff_irreducible_map_cast
    mo.isPrimitive).mp z
/-- The chosen ordinate as a polynomial in the abscissa. -/
public def d577Y : Poly := C (-24/65:ℚ) + C (-43/13:ℚ)*X + C (53/13:ℚ)*X^2 + C
    (86/13:ℚ)*X^3 + C (-699/65:ℚ)*X^4 + C (218/65:ℚ)*X^5 + C (-2/13:ℚ)*X^6
private def d577Bounds : Fin 7→ℚ×ℚ := ![(-70/100,-69/100), (-20/100,-19/100), (16/100,17/100),
    (70/100,71/100), (136/100,137/100), (258/100,259/100), (1806/100,1807/100)]
private lemma d577Real : Nat.card ((d577F ℚ).rootSet ℝ)=7 := by
  let lr := d577Bounds
  have changeSign (i : Fin 7) : ((d577F ℚ).eval (lr i).1)*((d577F ℚ).eval (lr i).2)<0 := by
    fin_cases i <;> norm_num [lr,d577Bounds,d577F,eval_ofNat]
  have eq (a : ℚ) : aeval (a:ℝ) (d577F ℚ)=(((d577F ℚ).eval a:ℚ):ℝ) := by
    simp [d577F,eval_ofNat,map_ofNat]
  have hit (i : Fin 7) : ∃ x : ℝ,x∈Set.Ioo ((lr i).1:ℝ) ((lr i).2:ℝ) ∧ aeval x (d577F ℚ)=0 := by
    have lo : ((lr i).1:ℝ)<((lr i).2:ℝ) := by
      exact_mod_cast (by decide +kernel : ∀ j,(lr j).1<(lr j).2) i
    have sg : aeval ((lr i).1:ℝ) (d577F ℚ)*aeval ((lr i).2:ℝ) (d577F ℚ)<0 := by
      rw [eq,eq]; exact_mod_cast changeSign i
    rcases mul_neg_iff.mp sg with ⟨a,b⟩|⟨a,b⟩
    · exact intermediate_value_Ioo' lo.le (d577F ℚ).continuous_aeval.continuousOn ⟨b,a⟩
    · exact intermediate_value_Ioo lo.le (d577F ℚ).continuous_aeval.continuousOn ⟨a,b⟩
  choose r hr using hit
  let vals : Fin 7→↥((d577F ℚ).rootSet ℝ) := fun i => ⟨r i,(mem_rootSet_of_ne
    d577Irr.ne_zero).mpr (hr i).2⟩
  have increasing : StrictMono r := by
    intro i j l
    have sep : (lr i).2≤(lr j).1 := (by decide +kernel : ∀ i j : Fin 7,i<j →
      (lr i).2≤(lr j).1) i j l
    exact ((hr i).1.2).trans_le ((show ((lr i).2:ℝ)≤((lr j).1:ℝ) by exact_mod_cast sep).trans
      (hr j).1.1.le)
  have lo := Nat.card_le_card_of_injective vals (fun i j h => increasing.injective
    (congrArg Subtype.val h)); rw [Nat.card_fin] at lo
  have hi := Polynomial.ncard_rootSet_le (d577F ℚ) ℝ; rw [d577Deg] at hi
  exact le_antisymm (by simpa only [Nat.card_coe_set_eq] using hi) lo
private def d577f1 : Poly := C (246/25:ℚ) + C (-1267/100:ℚ)*X + C (-894/25:ℚ)*X^2 + C
    (1646/25:ℚ)*X^3 + C (-108/5:ℚ)*X^4 + X^5
private def d577y1 : Poly := C (-41/125:ℚ) + C (101/250:ℚ)*X + C (-807/250:ℚ)*X^2 + C
    (114/125:ℚ)*X^3 + C (-1/25:ℚ)*X^4
private def d577f2 : Poly := (-14) + 97*X + (-24)*X^2 + X^3
private def d577y2 : Poly := C (-11/2:ℚ)*X + C (1/2:ℚ)*X^2
private lemma d577eq0 : inter d577Y=C (4/169:ℚ)*((d577F ℚ)*d577f1) := by
  apply Polynomial.funext; intro u; norm_num [inter,d577F,d577Y,d577f1,d577y1,eval_ofNat]; ring
private lemma d577cong0 : d577f1 ∣ invY d577Y-d577y1 := by
  use C (-2/65:ℚ) + C (2/13:ℚ)*X; apply Polynomial.funext; intro u
  norm_num [invY,d577F,d577Y,d577f1,d577y1,eval_ofNat]; ring
private lemma d577eq1 : inter d577y1=C (1/625:ℚ)*(d577f1*d577f2) := by
  apply Polynomial.funext; intro u; norm_num [inter,d577f1,d577y1,d577f2,d577y2,eval_ofNat]; ring
private lemma d577cong1 : d577f2 ∣ invY d577y1-d577y2 := by
  use C (6/125:ℚ) + C (1/25:ℚ)*X; apply Polynomial.funext; intro u
  norm_num [invY,d577f1,d577y1,d577f2,d577y2,eval_ofNat]; ring
private lemma d577eq2 : inter d577y2=C (1/4:ℚ)*(d577f2*X) := by
  apply Polynomial.funext; intro u; norm_num [inter,d577f2,d577y2,eval_ofNat]; ring
private lemma d577cong2 : X ∣ invY d577y2-(-1) := by
  use C (9/2:ℚ) + C (-1/2:ℚ)*X; apply Polynomial.funext; intro u
  norm_num [invY,d577f2,d577y2,eval_ofNat]; ring
private lemma d577Point {K : Type*} [Field K] [Algebra ℚ K] (x : K) (h : aeval x (d577F ℚ) = 0) :
    (W K).toAffine.Equation x (aeval x d577Y) := by
  apply onRoots (d577F ℚ) _ _ x h; rw [d577eq0]; exact ⟨_,mul_left_comm ..⟩
private lemma d577f2NZ : d577f2≠0 := by
  intro h; have v := congrArg (Polynomial.eval (1:ℚ)) h
  norm_num [d577f2,eval_ofNat] at v
private lemma d577f1NZ : d577f1≠0 := by
  intro h; have v := congrArg (Polynomial.eval (1:ℚ)) h
  norm_num [d577f1,eval_ofNat] at v
private lemma d577Trace (H : DivisorRule) : tr (d577F ℚ) d577Y=pt 0 ((-1)) := by
  rw [divStep H _ _ _ _ (4/169:ℚ) d577Irr.ne_zero d577f1NZ (by norm_num) d577eq0 d577cong0]
  rw [divStep H _ _ _ _ (1/625:ℚ) d577f1NZ d577f2NZ (by norm_num) d577eq1 d577cong1]
  rw [divStep H _ _ _ _ (1/4:ℚ) d577f2NZ (X_ne_zero) (by norm_num) d577eq2 d577cong2]
  rw [endPt]; simp
end
end RealSeventyNine
open RealSeventyNine Polynomial
attribute [local instance] RealSeventyNine.eqL


/-- **Quintic and septic Stark–Heegner orbit sums at level seventy-nine.**
Take E: y²+xy+y=x³+x²−2x. For D=401 let F=x⁵−20x⁴+47x³−31x²+x+3 and
3Y=6x−29x²+19x³−x⁴. For D=577 let F=x⁷−22x⁶+74x⁵−51x⁴−40x³+32x²+2x−1 and
65Y=−24−215x+265x²+430x³−699x⁴+218x⁵−10x⁶. In both cases (x,Y) lies on E
for every root x of F. The five and seven conjugates, respectively, are all real: rational
sign intervals isolate one root each. Irreducibility modulo 7 and 3 gives the field degrees.

Assuming `DivisorRule`, which Lean takes as a hypothesis and does not prove, and with these
ordinate signs, the five points sum to (0,0) and the seven sum to (0,−1).
Intersecting with the graph of Y and negating the residual ordinates reduces the sum to one
point, by the standard principal-divisor sum rule on E. The real quadratic fields have five
and seven reduced-ideal cycles; the units 20+√401 and 24+√577 have norm −1, so narrow and
wide class numbers agree. The prime 79 is inert in both fields.

Source: H. Darmon, *Heegner points, Stark-Heegner points, and values of L-series*,
[§4.2, pp. 24–25](https://www.math.mcgill.ca/darmon/pub/Articles/Research/45.ICM-lecture/paper.pdf#page=25).
The abscissa polynomials are numerical Stark–Heegner candidates. The exact algebraic
points and their sums do not prove that a local period equals one of these points. -/
public theorem quintic_and_septic_stark_heegner_orbit_sums_at_level_seventy_nine :
    (Irreducible (d401F ℚ) ∧ Module.finrank ℚ (AdjoinRoot (d401F ℚ))=5 ∧
      (∀ {K : Type} [Field K] [Algebra ℚ K] (x : K),aeval x (d401F ℚ)=0 →
        (W K).toAffine.Equation x (aeval x d401Y)) ∧
      (DivisorRule → tr (d401F ℚ) d401Y=pt 0 (0)) ∧ Nat.card ((d401F ℚ).rootSet ℝ)=5 ∧
        (reps 401).card=5 ∧ (¬∃ u : ZMod 79,u^2=401)) ∧
    (Irreducible (d577F ℚ) ∧ Module.finrank ℚ (AdjoinRoot (d577F ℚ))=7 ∧
      (∀ {K : Type} [Field K] [Algebra ℚ K] (x : K),aeval x (d577F ℚ)=0 →
        (W K).toAffine.Equation x (aeval x d577Y)) ∧
      (DivisorRule → tr (d577F ℚ) d577Y=pt 0 (-1)) ∧ Nat.card ((d577F ℚ).rootSet ℝ)=7 ∧
        (reps 577).card=7 ∧ (¬∃ u : ZMod 79,u^2=577)) := by
  exact ⟨⟨d401Irr,(degField _ d401Irr).trans (d401Deg ℚ),fun x h => d401Point x h,d401Trace,
    d401Real,class401.2.2.2,by decide +kernel⟩,
    ⟨d577Irr,(degField _ d577Irr).trans (d577Deg ℚ),fun x h => d577Point x h,d577Trace,
      d577Real,class577.2.2.2,by decide +kernel⟩⟩
end MetaMathlibExt
