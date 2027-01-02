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
namespace SplitAtFour
open WeierstrassCurve WeierstrassCurve.Affine
noncomputable section
@[expose] public def W : WeierstrassCurve ℤ := ⟨0,(74),0,(1225),0⟩
public abbrev E := W⁄ℚ
private local instance smooth : E.IsElliptic := by
  apply (isElliptic_iff _).mpr; exact isUnit_iff_ne_zero.mpr (by decide +kernel)
private def pt (x y : ℚ) (h : y ^ 2 = x * (x - (-25)) * (x - (-49))) : E.Point := .some x y <|
  equation_iff_nonsingular.mp ((equation_iff ..).mpr (by
    change y^2+0*x*y+0*y=x^3+(74)*x^2+(1225)*x+0; linear_combination h))
private def xy : E.Point → Option (ℚ×ℚ) | .zero => none | .some x y _ => some (x,y)
public local instance prime11 : Fact (Nat.Prime 11) := ⟨by decide⟩
private lemma c11 : Nat.card (W⁄(ZMod 11)).Point=16 := by
  let _ : (W⁄(ZMod 11)).IsElliptic := (isElliptic_iff _).mpr (isUnit_iff_ne_zero.mpr
    (by decide +kernel))
  let eq : DecidablePred (fun t : ZMod 11×ZMod 11 => (W⁄(ZMod 11)).Equation t.1 t.2) := fun v =>
    decidable_of_iff _ (equation_iff ..).symm
  rw [natCard_point_eq_natCard_affineSolutions_add_one,Nat.card_eq_fintype_card]; decide +kernel
public local instance prime19 : Fact (Nat.Prime 19) := ⟨by decide⟩
private lemma c19 : Nat.card (W⁄(ZMod 19)).Point=24 := by
  let _ : (W⁄(ZMod 19)).IsElliptic := (isElliptic_iff _).mpr (isUnit_iff_ne_zero.mpr
    (by decide +kernel))
  let eq : DecidablePred (fun t : ZMod 19×ZMod 19 => (W⁄(ZMod 19)).Equation t.1 t.2) := fun v =>
    decidable_of_iff _ (equation_iff ..).symm
  rw [natCard_point_eq_natCard_affineSolutions_add_one,Nat.card_eq_fintype_card]; decide +kernel
public local instance prime31 : Fact (Nat.Prime 31) := ⟨by decide⟩
private lemma c31 : Nat.card (W⁄(ZMod 31)).Point=40 := by
  let _ : (W⁄(ZMod 31)).IsElliptic := (isElliptic_iff _).mpr (isUnit_iff_ne_zero.mpr
    (by decide +kernel))
  let eq : DecidablePred (fun t : ZMod 31×ZMod 31 => (W⁄(ZMod 31)).Equation t.1 t.2) := fun v =>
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
private lemma allTor (S : Finset E.Point) (hc : S.card = 8) (killed : ∀ Q ∈ S, 4 • Q = 0)
    (P : E.Point) (hp : IsOfFinAddOrder P) : P∈S := by
  let n:=addOrderOf P; let m:ℕ:=4*n
  have gp : ¬(11:ℤ)∣W.Δ := by decide +kernel
  have gq : ¬(19:ℤ)∣W.Δ := by decide +kernel
  have hnp : Nat.Coprime 11 n := (Nat.Prime.coprime_iff_not_dvd (by decide)).mpr
    (notPrime P hp 11 19 gq (by decide) (by rw [c19]; decide))
  have hnq : Nat.Coprime 19 n := (Nat.Prime.coprime_iff_not_dvd (by decide)).mpr
    (notPrime P hp 19 11 gp (by decide) (by rw [c11]; decide))
  have cp : Nat.Coprime 11 m := (by decide : Nat.Coprime 11 4).mul_right hnp
  have cq : Nat.Coprime 19 m := (by decide : Nat.Coprime 19 4).mul_right hnq
  have d1 := AddSubgroup.card_dvd_of_injective (liftRed 11 m gp cp) (injectRed ..)
  have d2 := AddSubgroup.card_dvd_of_injective (liftRed 19 m gq cq) (injectRed ..)
  rw [c11] at d1; rw [c19] at d2
  have lim : Nat.card (tor m)≤8 := Nat.le_of_dvd (by decide) (Nat.dvd_gcd d1 d2)
  let _ : Finite (tor m) := Finite.of_injective _ (injectRed 11 m gp cp)
  by_contra no; let A := insert P S
  have mem (v : E.Point) (hv : v∈A) : v∈tor m := by
    rw [Submodule.mem_torsionBy_iff,natCast_zsmul]; rcases Finset.mem_insert.mp hv with rfl|rest
    · rw [show m=n*4 by dsimp [m]; omega,mul_nsmul,addOrderOf_nsmul_eq_zero,nsmul_zero]
    · rw [show m=4*n from rfl,mul_nsmul,killed v rest,nsmul_zero]
  let f : A → tor m := fun v => ⟨v.val,mem v.val v.property⟩
  have inj : Function.Injective f := fun u v h => Subtype.ext (congrArg (fun t : tor m => t.val) h)
  have le := Nat.card_le_card_of_injective f inj
  rw [Nat.card_eq_fintype_card,Fintype.card_coe,Finset.card_insert_of_notMem no,hc] at le; omega
public def T := pt 35 420 (by decide +kernel)
public def R := pt (-25) 0 (by decide +kernel)
public def P := pt 5 90 (by decide +kernel)
public def torsion : Finset E.Point :=
  {0,pt 0 0 (by decide +kernel),R,pt (-49) 0 (by decide +kernel),T,-T,T+R,-(T+R)}
private lemma fin (Q : E.Point) : IsOfFinAddOrder Q ↔ Q∈torsion := by
  constructor
  · exact allTor torsion (by decide +kernel) (by decide +kernel) Q
  · intro h
    exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨4,by decide,(by decide +kernel : ∀ x∈torsion,
      4 • x=0) Q h⟩
private lemma nonTor : ¬IsOfFinAddOrder P := fun h => (by decide +kernel : P∉torsion) ((fin P).mp h)
public def redP : (W⁄(ZMod 31)).Point := .some 5 90 (by
  let _ : (W⁄(ZMod 31)).IsElliptic := (isElliptic_iff _).mpr (isUnit_iff_ne_zero.mpr
    (by decide +kernel))
  rw [←equation_iff_nonsingular,equation_iff]; decide +kernel)
private lemma coordinates : xy (2 • T)=some (0,0) ∧ xy (T+R)=some (-35,70) ∧
    xy (2 • P)=some (400/9,-14500/27) := by decide +kernel
private lemma modOrd : addOrderOf redP=20 := by
  apply (addOrderOf_eq_iff (by decide : 0<20)).mpr; refine ⟨by decide +kernel,?_⟩
  intro m h l; interval_cases m <;> decide +kernel
public def groupMap (v : ℤ × ZMod 4 × ZMod 2) := v.1 • P + v.2.1.val • T + v.2.2.val • R
private lemma direct : Function.Injective groupMap := by
  rintro ⟨i,a,b⟩ ⟨j,c,d⟩ e; change i • P+a.val • T+b.val • R=j • P+c.val • T+d.val • R at e
  have h : (i-j) • P=(c.val • T+d.val • R)-(a.val • T+b.val • R) := by
    rw [sub_zsmul]; abel_nf at e ⊢; linear_combination (norm := abel) e
  have t : ∀ (a : ZMod 4) (b : ZMod 2),4 • (a.val • T+b.val • R)=0 := by decide +kernel
  have z := congrArg (4 • ·) h; rw [nsmul_sub,t,t,sub_self] at z
  have nz : ((4:ℤ)*(i-j)) • P=0 := by rw [mul_smul,ofNat_zsmul]; exact z
  have ij : i=j := by
    by_contra n
    exact nonTor (isOfFinAddOrder_iff_zsmul_eq_zero.mpr ⟨_,mul_ne_zero (by decide)
      (sub_ne_zero.mpr n),nz⟩)
  subst j; have same : a.val • T+b.val • R=c.val • T+d.val • R := by
    exact add_left_cancel (by simpa only [add_assoc] using e)
  have joint := (by decide +kernel : ∀ (a c : ZMod 4) (b d : ZMod 2), a.val • T+b.val •
    R=c.val • T+d.val • R → a=c ∧ b=d) a c b d same
  simp [joint.1,joint.2]
end
end SplitAtFour
open SplitAtFour WeierstrassCurve.Affine
attribute [local instance] SplitAtFour.prime31

/-- **Rational torsion and an infinite-order point on the auxiliary cubic at four.**
The substitution x=36X−630, y=216Y sends y²=(x+630)(x+1530)(x+2394) to the curve
E: Y²=X(X+25)(X+49). Its rational torsion points are infinity, (0,0),(−25,0),(−49,0),
(35,±420) and (−35,±70). Indeed T=(35,420) doubles to (0,0), and adding R=(−25,0)
to T gives (−35,70). Good reduction at 11 and 19 gives group orders 16 and 24. Reduction
is injective on torsion of order prime to the residue characteristic; these two primes
therefore bound the rational torsion order by eight. For P=(5,90), one has
2P=(400/9,−14500/27), and its reduction at 31 has order twenty in a group of order forty.
The points P,T,R generate a subgroup isomorphic to ℤ⊕ℤ/4⊕ℤ/2. No assertion of finite index
or of generation of the whole rational group is needed.

Source: K. Rubin and A. Silverberg, *Twists of elliptic curves of rank at least four*,
[Theorem 3.2, the auxiliary cubic and its order-four point, pp. 6–7](https://webapps.math.uci.edu/~asilverb/bibliography/rankfour.pdf#page=6). -/
public theorem rational_torsion_and_an_infinite_order_point_on_the_auxiliary_cubic_at_four :
    (∀ X Y : ℚ,(216*Y)^2=(36*X-630+630)*(36*X-630+1530)*(36*X-630+2394) ↔ Y^2=X*(X+25)*(X+49)) ∧
    (∀ Q : E.Point,IsOfFinAddOrder Q ↔ Q∈torsion) ∧ torsion.card=8 ∧
    (let xy : E.Point → Option (ℚ×ℚ) := fun | .zero => none | .some x y _ => some (x,y);
      xy (2 • T)=some (0,0) ∧ xy (T+R)=some (-35,70) ∧ xy (2 • P)=some (400/9,-14500/27)) ∧
    Nat.card (W⁄(ZMod 11)).Point=16 ∧ Nat.card (W⁄(ZMod 19)).Point=24 ∧ Nat.card
      (W⁄(ZMod 31)).Point=40 ∧
    addOrderOf redP=20 ∧ ¬IsOfFinAddOrder P ∧ Function.Injective groupMap := by
  refine ⟨?_,fin,by decide +kernel,coordinates,c11,c19,c31,modOrd,nonTor,direct⟩
  intro X Y; constructor <;> intro e
  · linear_combination e/46656
  · linear_combination 46656*e
end MetaMathlibExt
