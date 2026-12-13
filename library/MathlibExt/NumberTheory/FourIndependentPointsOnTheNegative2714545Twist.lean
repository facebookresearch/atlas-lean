/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.RationalTorsionReduction
public import Mathlib.Data.Rat.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

namespace MetaMathlibExt
namespace TwistFour
open WeierstrassCurve WeierstrassCurve.Affine
noncomputable section
@[expose] public def W : WeierstrassCurve ℤ := ⟨0,(5429090),0,(-58950036456200),0⟩
public abbrev E := W⁄ℚ
private local instance smooth : E.IsElliptic := by
  apply (isElliptic_iff _).mpr; exact isUnit_iff_ne_zero.mpr (by decide +kernel)
private def pt (x y : ℚ) (h : y ^ 2 = x * (x - (-10858180)) * (x -
    (5429090))) : E.Point := .some x y <|
  equation_iff_nonsingular.mp ((equation_iff ..).mpr (by
    change y^2+0*x*y+0*y=x^3+(5429090)*x^2+(-58950036456200)*x+0; linear_combination h))
private def xy : E.Point → Option (ℚ×ℚ) | .zero => none | .some x y _ => some (x,y)
public local instance prime7 : Fact (Nat.Prime 7) := ⟨by decide⟩
private lemma c7 : Nat.card (W⁄(ZMod 7)).Point=12 := by
  let _ : (W⁄(ZMod 7)).IsElliptic := (isElliptic_iff _).mpr (isUnit_iff_ne_zero.mpr
    (by decide +kernel))
  let eq : DecidablePred (fun t : ZMod 7×ZMod 7 => (W⁄(ZMod 7)).Equation t.1 t.2) := fun v =>
    decidable_of_iff _ (equation_iff ..).symm
  rw [natCard_point_eq_natCard_affineSolutions_add_one,Nat.card_eq_fintype_card]; decide +kernel
public local instance prime11 : Fact (Nat.Prime 11) := ⟨by decide⟩
private lemma c11 : Nat.card (W⁄(ZMod 11)).Point=16 := by
  let _ : (W⁄(ZMod 11)).IsElliptic := (isElliptic_iff _).mpr (isUnit_iff_ne_zero.mpr
    (by decide +kernel))
  let eq : DecidablePred (fun t : ZMod 11×ZMod 11 => (W⁄(ZMod 11)).Equation t.1 t.2) := fun v =>
    decidable_of_iff _ (equation_iff ..).symm
  rw [natCard_point_eq_natCard_affineSolutions_add_one,Nat.card_eq_fintype_card]; decide +kernel
private abbrev tor (m : ℕ) := Submodule.torsionBy ℤ E.Point (m:ℤ)
private def liftRed (p m : ℕ) [Fact p.Prime] (h : ¬(p:ℤ)∣W.Δ) (co : p.Coprime m) :
    tor m →+ (W⁄(ZMod p)).Point := (Submodule.torsionBy ℤ _
      (m:ℤ)).subtype.toAddMonoidHom.comp (W.reduceRationalTorsion p h co)
private lemma injectRed (p m : ℕ) [Fact p.Prime] (h : ¬(p:ℤ)∣W.Δ) (co : p.Coprime m) :
    Function.Injective (liftRed p m h co) := Subtype.val_injective.comp
      (W.reduceRationalTorsion_injective p h co)
private lemma orderDvd (P : E.Point) (p : ℕ) [Fact p.Prime] (h : ¬(p:ℤ)∣W.Δ) (co : p.Coprime
    (addOrderOf P)) :
    addOrderOf P ∣ Nat.card (W⁄(ZMod p)).Point := by
  let m:=addOrderOf P
  let v : tor m := ⟨P,by rw [Submodule.mem_torsionBy_iff,natCast_zsmul,addOrderOf_nsmul_eq_zero]⟩
  have a := addOrderOf_injective (liftRed p m h co) (injectRed ..) v
  have b := addOrderOf_injective (tor m).subtype.toAddMonoidHom Subtype.val_injective v
  have t := addOrderOf_dvd_natCard (liftRed p m h co v); rw [a,←b] at t; exact t
private lemma notPrime (P : E.Point) (hp : IsOfFinAddOrder P) (p q : ℕ) [Fact p.Prime] [Fact
    q.Prime]
    (g : ¬(q:ℤ)∣W.Δ) (cop : q.Coprime p) (notDiv : ¬p ∣ Nat.card (W⁄(ZMod q)).Point) : ¬p ∣
      addOrderOf P := by
  rintro ⟨v,e⟩; have pos := hp.addOrderOf_pos
  have nz : 0<v := by by_contra! h; rw [show v=0 by omega,mul_zero] at e; omega
  have a : addOrderOf (v • P)=p := by
    have dv : v∣addOrderOf P := by rw [e]; exact dvd_mul_left ..
    rw [addOrderOf_nsmul_of_dvd (by omega) dv,e,Nat.mul_div_cancel _ nz]
  exact notDiv (a ▸ orderDvd (v • P) q g (a ▸ cop))
private lemma allTor (S : Finset E.Point) (hc : S.card = 4) (killed : ∀ Q ∈ S, 2 • Q = 0)
    (P : E.Point) (hp : IsOfFinAddOrder P) : P∈S := by
  let n:=addOrderOf P; let m:ℕ:=2*n
  have gp : ¬(7:ℤ)∣W.Δ := by decide +kernel
  have gq : ¬(11:ℤ)∣W.Δ := by decide +kernel
  have hnp : Nat.Coprime 7 n := (Nat.Prime.coprime_iff_not_dvd (by decide)).mpr
    (notPrime P hp 7 11 gq (by decide) (by rw [c11]; decide))
  have hnq : Nat.Coprime 11 n := (Nat.Prime.coprime_iff_not_dvd (by decide)).mpr
    (notPrime P hp 11 7 gp (by decide) (by rw [c7]; decide))
  have cp : Nat.Coprime 7 m := (by decide : Nat.Coprime 7 2).mul_right hnp
  have cq : Nat.Coprime 11 m := (by decide : Nat.Coprime 11 2).mul_right hnq
  have d1 := AddSubgroup.card_dvd_of_injective (liftRed 7 m gp cp) (injectRed ..)
  have d2 := AddSubgroup.card_dvd_of_injective (liftRed 11 m gq cq) (injectRed ..)
  rw [c7] at d1; rw [c11] at d2
  have lim : Nat.card (tor m)≤4 := Nat.le_of_dvd (by decide) (Nat.dvd_gcd d1 d2)
  let _ : Finite (tor m) := Finite.of_injective _ (injectRed 7 m gp cp)
  by_contra no; let A := insert P S
  have mem (v : E.Point) (hv : v∈A) : v∈tor m := by
    rw [Submodule.mem_torsionBy_iff,natCast_zsmul]; rcases Finset.mem_insert.mp hv with rfl|rest
    · rw [show m=n*2 by dsimp [m]; omega,mul_nsmul,addOrderOf_nsmul_eq_zero,nsmul_zero]
    · rw [show m=2*n from rfl,mul_nsmul,killed v rest,nsmul_zero]
  let f : A → tor m := fun v => ⟨v.val,mem v.val v.property⟩
  have inj : Function.Injective f := fun u v h => Subtype.ext (congrArg (fun t : tor m => t.val) h)
  have le := Nat.card_le_card_of_injective f inj
  rw [Nat.card_eq_fintype_card,Fintype.card_coe,Finset.card_insert_of_notMem no,hc] at le; omega
public def torsion : Finset E.Point :=
  {0,pt 0 0 (by decide +kernel),pt (-10858180) 0 (by decide +kernel),
    pt 5429090 0 (by decide +kernel)}
private lemma fin (Q : E.Point) : IsOfFinAddOrder Q ↔ Q∈torsion := by
  constructor
  · exact allTor torsion (by decide +kernel) (by decide +kernel) Q
  · intro h
    exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨2,by decide,(by decide +kernel : ∀ x∈torsion,
      2 • x=0) Q h⟩
private lemma squareAt (r s t x y m : ℚ) (nz : y ≠ 0) (e : y ^ 2 = (x - r) * (x - s) * (x - t))
    (sl : m * (2 * y) = 3 * x ^ 2 - 2 * (r + s + t) * x + r * s + r * t + s * t) : IsSquare
      (m ^ 2 + s + t - 2 * x) := by
  refine ⟨((x-r)^2-(r-s)*(r-t))/(2*y),?_⟩; field_simp
  linear_combination (m*(2*y)+(3*x^2-2*(r+s+t)*x+r*s+r*t+s*t))*sl+4*(s+t-2*x)*e
private def checkPoint : E.Point → Bool
  | .zero => true
  | .some x _ _ => decide (IsSquare x ∧ IsSquare (x+10858180) ∧ IsSquare (x-5429090))
private lemma doubleOK (P : E.Point) : checkPoint (2 • P)=true := by
  cases P with
  | zero => rfl
  | some x y h =>
    rw [two_nsmul]; by_cases z : y=0
    · rw [Point.add_self_of_Y_eq (show y=E.negY x y by simp [negY,W,z])]; rfl
    · have ny : y≠E.negY x y := by change y ≠ -y-0*x-0; intro e; exact z (by linarith)
      rw [Point.add_self_of_Y_ne ny]; change decide _=true; rw [decide_eq_true_eq]
      have he : y^2=x*(x+10858180)*(x-5429090) := by
        have n := (equation_iff ..).mp h.1
        change y^2+0*x*y+0*y=x^3+5429090*x^2+(-58950036456200)*x+0 at n; linear_combination n
      let m := E.slope x x y y
      have sl : m*(2*y)=3*x^2+2*5429090*x-58950036456200 := by
        dsimp [m]; rw [slope_of_Y_ne rfl ny]
        change (3*x^2+2*5429090*x+(-58950036456200)-0*y)/(y-(-y-0*x-0))*(2*y)=_
        rw [show y-(-y-0*x-0)=2*y by ring,div_mul_cancel₀ _ (mul_ne_zero (by norm_num) z)]; ring
      have ax : E.addX x x m=m^2-5429090-2*x := by change m^2+0*m-5429090-x-x=_; ring
      change IsSquare (E.addX x x m) ∧ IsSquare (E.addX x x m+10858180) ∧ IsSquare
        (E.addX x x m-5429090)
      rw [ax]; refine ⟨?_,?_,?_⟩
      · have w := squareAt (0) (-10858180) (5429090) x y m z (by linear_combination he)
          (by linear_combination sl)
        convert w using 1; ring
      · have w := squareAt (-10858180) (0) (5429090) x y m z (by linear_combination he)
          (by linear_combination sl)
        convert w using 1; ring
      · have w := squareAt (5429090) (0) (-10858180) x y m z (by linear_combination he)
          (by linear_combination sl)
        convert w using 1; ring
public def p : Fin 4 → E.Point := ![pt (3148872200/289) (176850109368600/4913)
    (by decide +kernel),pt (3148872200) (176850109368600) (by decide +kernel),pt
      (-523907185/121) (22106263671075/1331) (by decide +kernel),pt (-263310865/169)
      (22106263671075/2197) (by decide +kernel)]
public def lin (n : Fin 4 → ℤ) : E.Point := ∑ i,n i • p i
private def part (v : Fin 4 → Bool) := lin (fun i => if v i then 1 else 0)
private lemma obstruction : ∀ (v : Fin 4→Bool),∀ T∈torsion,checkPoint (part v-T)=true →
    v=(fun _ => false) ∧ T=0 := by decide +kernel
private def half (n : Fin 4 → ℤ) (i : Fin 4) := n i / 2
private def par (n : Fin 4 → ℤ) (i : Fin 4) := decide (n i%2 = 1)
private lemma parts (n : Fin 4 → ℤ) : lin n = 2 • lin (half n) + part (par n) := by
  unfold part lin; rw [Finset.smul_sum,←Finset.sum_add_distrib]; apply Finset.sum_congr rfl
  intro i _; rw [←natCast_zsmul,←mul_smul,←add_zsmul]; congr 1
  dsimp only [half,par]; by_cases e : n i%2=1 <;> simp [e] <;> omega
private def weight (n : Fin 4 → ℤ) := ∑ i, (n i).natAbs
private lemma vanish (n : Fin 4 → ℤ) (h : lin n ∈ torsion) : n = 0 := by
  by_cases z : n=0
  · exact z
  have split := parts n
  have eq : part (par n)-lin n=2 • (-lin (half n)) := by rw [split,two_nsmul,two_nsmul]; abel
  have no := obstruction (par n) (lin n) h (eq ▸ doubleOK _)
  have even (i : Fin 4) : n i=2*half n i := by
    have e := congrFun no.1 i; change decide (n i%2=1)=false at e
    simp only [decide_eq_false_iff_not] at e; dsimp [half]; omega
  have c : part (par n)=0 := by rw [no.1]; simp [part,lin]
  have killed : 2 • lin (half n)=0 := by rw [c,add_zero,no.2] at split; exact split.symm
  have member := (fin _).mp (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨2,by decide,killed⟩)
  have smaller : weight (half n)<weight n := by
    have eqw : weight n=2*weight (half n) := by
      unfold weight; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _
      rw [even i,Int.natAbs_mul]; rfl
    have pos : weight n≠0 := by
      intro e; apply z; funext i; have b := (Finset.sum_eq_zero_iff.mp e) i (Finset.mem_univ _)
      exact Int.natAbs_eq_zero.mp b
    omega
  have k := vanish (half n) member; funext i; rw [even,k]; simp
termination_by weight n
private lemma independent : Function.Injective lin := by
  intro n m h; have e : lin (n-m)=0 := by
    unfold lin at h ⊢
    simp only [Pi.sub_apply,sub_zsmul,Finset.sum_add_distrib,Finset.sum_neg_distrib,h,
      add_neg_cancel]
  exact sub_eq_zero.mp (vanish _ (e ▸ (by decide +kernel : (0:E.Point)∈torsion)))
public def cls : Fin 6→ℚ×ℚ := ![(-2,2714545),(-2714545,6),(37442,42195),(37442,83955),(-14065,
    83955),(-27985,42195)]
public def up (v : Fin 6) : ℚ×ℚ := match v.val with
  | 0 => ((10858180:ℚ)*(-5429090),10858180)
  | 1 => (-10858180,(-10858180:ℚ)*(-10858180-5429090))
  | _ => let x:=((xy (p ⟨(v.val-2)%4,by omega⟩)).getD (0,0)).1; (x,x+10858180)
end
end TwistFour
open TwistFour WeierstrassCurve.Affine

/-- **Four independent rational points on the twist by minus 2714545.**
With a=2, η=4, u=−21 and v=126 the twist parameter is t=−290/289. The value of
f(t)=t(t−1)(t+1/2) has ratio f(t)/d=(3/4913)² to d=−2714545. On the integral twist
Y²=X(X+10858180)(X−5429090) the following four rational points are independent:
(3148872200/289,176850109368600/4913), (3148872200,176850109368600),
(−523907185/121,22106263671075/1331), (−263310865/169,22106263671075/2197).
Independence means that two integer linear combinations agree only if all four coefficients
agree. Good reductions at 7 and 11 have orders 12 and 16. The rational torsion consists of
infinity and the three points of ordinate zero, by injectivity of prime-to-p torsion.

For the roots 0 and −10858180, the split descent classes of those two root points and the
four given points are (−2,2714545),(−2714545,6),(37442,42195),(37442,83955),
(−14065,83955),(−27985,42195). Only the empty subset has both products square. Directly,
the abscissa of a finite double differs from each root by a square. Among sums of distinct given
points translated by rational two-torsion, only the identity meets all three square tests.
Division of a putative integer relation by two now proves the stated independence.

Source: K. Rubin and A. Silverberg, *Twists of elliptic curves of rank at least four*,
[Theorem 3.2 and the point on the auxiliary quartic, pp. 5–7](https://webapps.math.uci.edu/~asilverb/bibliography/rankfour.pdf#page=6). -/
public theorem four_independent_rational_points_on_the_twist_by_minus_2714545 :
    (let t:ℚ:= -290/289; IsSquare ((t*(t-1)*(t+1/2))/(-2714545))) ∧
    (∀ Q : E.Point,IsOfFinAddOrder Q ↔ Q∈torsion) ∧ torsion.card=4 ∧
    Nat.card (W⁄(ZMod 7)).Point=12 ∧ Nat.card (W⁄(ZMod 11)).Point=16 ∧
    (∀ i,IsSquare ((up i).1/(cls i).1) ∧ IsSquare ((up i).2/(cls i).2)) ∧
    (∀ s : Finset (Fin 6),(IsSquare (∏ i∈s,(cls i).1) ∧ IsSquare (∏ i∈s,(cls i).2)) ↔ s=∅) ∧
    Function.Injective lin := ⟨by decide +kernel,fin,by decide +kernel,c7,c11,
      by decide +kernel,by decide +kernel,independent⟩
end MetaMathlibExt
