/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Data.ZMod.Units
public import MathlibExt.NumberTheory.SmallestDenominator.InverseCharSum
import Mathlib.RingTheory.ZMod.LocalRing
import Mathlib.GroupTheory.Index
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic

namespace MetaMathlibExt
namespace SquareModulusSums

open Finset
section Fibers
variable (d : ℕ) [NeZero d]
private abbrev R := ZMod (d^2)
private abbrev F := ZMod d
private abbrev red : R d →+* F d := ZMod.castHom (dvd_pow_self d (by decide : 2≠0)) _
private abbrev ru : (R d)ˣ →* (F d)ˣ := Units.map (red d)
omit [NeZero d] in
private lemma dd : (d:R d)*(d:R d)=0 := by rw [←Nat.cast_mul,←sq,ZMod.natCast_self]
private def times : ℤ →+ R d where
  toFun z := (d:R d)*z
  map_zero' := by simp
  map_add' x y := by simp [mul_add]
private def j : F d →+ R d := ZMod.lift d ⟨times d,by simpa [times] using dd d⟩
omit [NeZero d] in
private lemma jZ (t : ℤ) : j d (t:F d)=(d:R d)*t := ZMod.lift_coe ..
omit [NeZero d] in
private lemma act (x : R d) (t : F d) : x*j d t=j d (red d x*t) := by
  obtain ⟨v,rfl⟩ := ZMod.intCast_surjective x; obtain ⟨w,rfl⟩ := ZMod.intCast_surjective t
  rw [map_intCast (red d) v,←Int.cast_mul,jZ,jZ,Int.cast_mul]; ring
omit [NeZero d] in
private lemma redj (t : F d) : red d (j d t)=0 := by
  obtain ⟨v,rfl⟩ := ZMod.intCast_surjective t
  rw [jZ,map_mul,map_natCast,ZMod.natCast_self,zero_mul]
private lemma jinj : Function.Injective (j d) := by
  apply (ZMod.lift_injective d).mpr; intro t h
  change (d:R d)*t=0 at h
  have e : (((d:ℤ)*t:ℤ):R d)=0 := by push_cast; exact h
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd,Nat.cast_pow,sq] at e
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr
    ((mul_dvd_mul_iff_left (by exact_mod_cast NeZero.ne d : (d:ℤ)≠0)).mp e)
private def bump (t : F d) : (R d)ˣ where
  val := 1+j d t
  inv := 1-j d t
  val_inv := by have z := act d (j d t) t; rw [redj,zero_mul,map_zero] at z; linear_combination -z
  inv_val := by have z := act d (j d t) t; rw [redj,zero_mul,map_zero] at z; linear_combination -z
omit [NeZero d] in
private lemma rub (t : F d) : ru d (bump d t)=1 := by
  apply Units.ext; change red d (1+j d t)=1; rw [map_add,map_one,redj,add_zero]
private noncomputable def liftU (y : (F d)ˣ) : (R d)ˣ :=
  (ZMod.unitsMap_surjective (dvd_pow_self d (by decide : 2≠0)) y).choose
private lemma liftOk (y : (F d)ˣ) : ru d (liftU d y)=y :=
  (ZMod.unitsMap_surjective (dvd_pow_self d (by decide : 2≠0)) y).choose_spec
private def deck (l : (F d)ˣ → (R d)ˣ) (v : (F d)ˣ × F d) := l v.1*bump d v.2
private lemma deckBij (l : (F d)ˣ → (R d)ˣ) (hl : ∀ y, ru d (l y) = y) :
    Function.Bijective (deck d l) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr; constructor
  · rintro ⟨y,t⟩ ⟨z,s⟩ e; change l y*bump d t=l z*bump d s at e
    have h := congrArg (ru d) e; simp only [map_mul,hl,rub,mul_one] at h
    subst z; have H := congrArg Units.val (mul_left_cancel e)
    exact Prod.ext rfl ((jinj d) (add_left_cancel H))
  · simp [Fintype.card_prod,ZMod.card_units_eq_totient,sq,
      Nat.totient_mul_of_dvd (dvd_refl d),mul_comm]
private lemma orth (c : F d) : (∑ t : F d,ZMod.stdAddChar (j d (c*t)))=
    if c=0 then (d:ℂ) else 0 := by
  by_cases h : c=0
  · simp [h]
  · rw [ite_eq_right h]; let ψ : AddChar (F d) ℂ := {
      toFun := fun t => ZMod.stdAddChar (j d (c*t))
      map_zero_eq_one' := by simp
      map_add_eq_mul' := fun x y => by simp [mul_add,AddChar.map_add_eq_mul] }
    apply AddChar.sum_eq_zero_of_ne_one (ψ:=ψ); intro eq
    have H := congrArg (fun f : AddChar (F d) ℂ => f 1) eq
    change ZMod.stdAddChar (j d (c*1))=1 at H
    rw [mul_one,←(ZMod.stdAddChar (N:=d^2)).map_zero_eq_one] at H
    exact h ((jinj d) ((ZMod.injective_stdAddChar H).trans (map_zero _).symm))
private lemma fibers (a b : (R d)ˣ) (l : (F d)ˣ → (R d)ˣ) (hl : ∀ y, ru d (l y) = y) :
    Farey.inverseCharSum (q := d^2) a b=(d:ℂ)*∑ y : (F d)ˣ,if ru d a*y=ru d b*y⁻¹ then
        ZMod.stdAddChar ((a*l y).val+(b*(l y)⁻¹).val) else 0 := by
  classical
  let e := Equiv.ofBijective (deck d l) (deckBij d l hl)
  rw [Farey.inverseCharSum,←e.sum_comp,Fintype.sum_prod_type,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro y _
  let A := a*l y; let B := b*(l y)⁻¹
  let c := red d A.val-red d B.val
  have c0 : c=0 ↔ ru d a*y=ru d b*y⁻¹ := by
    rw [sub_eq_zero,←Units.val_inj]; change (ru d A).val=(ru d B).val ↔ _
    simp [A,B,hl]
  have E (t : F d) : a.val*(e (y,t)).val+b.val*(↑(e (y,t))⁻¹ : R d)=A.val+B.val+j d (c*t) := by
    change a.val*((l y).val*(1+j d t))+b.val*((1-j d t)*(l y).inv)=_
    have cE : j d (c*t)=A.val*j d t-B.val*j d t := by
      rw [show c*t=(red d A.val*t)-(red d B.val*t) by dsimp [c]; ring,map_sub,←act,←act]
    rw [cE]; change _=a.val*(l y).val+b.val*(l y).inv+_
    change a.val*((l y).val*(1+j d t))+b.val*((1-j d t)*(l y).inv)=
      a.val*(l y).val+b.val*(l y).inv+((a.val*(l y).val)*j d t-(b.val*(l y).inv)*j d t)
    ring
  simp only [E,AddChar.map_add_eq_mul,←Finset.mul_sum,orth]
  by_cases h : c=0
  · rw [ite_eq_left h,ite_eq_left (c0.mp h)]; ring
  · rw [ite_eq_right h,ite_eq_right (fun H => h (c0.mpr H)),mul_zero,mul_zero]
end Fibers

private lemma sqLift {p n q : ℕ} [Fact p.Prime] (hn : n ≠ 0) (e : q = p ^ n) (ho : Odd p)
    (c : (ZMod q)ˣ) (hd : p ∣ q) (h : IsSquare (ZMod.unitsMap hd c)) : IsSquare c := by
  subst q
  let f := ZMod.unitsMap (dvd_pow_self p hn)
  have onto : Function.Surjective f := ZMod.unitsMap_surjective _
  obtain ⟨s,hs⟩ := h; obtain ⟨b,hb⟩ := onto s
  let u := c/(b*b)
  have hu : u ∈ f.ker := by change f (c/(b*b))=1; rw [map_div,map_mul,hb,hs,div_self']
  have card : Nat.card f.ker=p^(n-1) := by
    have eq := Subgroup.card_ker_mul_card_of_surjective onto
    simp only [Nat.card_eq_fintype_card,ZMod.card_units_eq_totient,Nat.totient_prime Fact.out,
      Nat.totient_prime_pow Fact.out (Nat.pos_of_ne_zero hn)] at eq
    rw [Nat.card_eq_fintype_card]
    have hp : p.Prime := Fact.out
    exact Nat.eq_of_mul_eq_mul_right (by have := hp.two_le; omega : 0<p-1) eq
  obtain ⟨k,hk⟩ := (ho.pow : Odd (p^(n-1)))
  have z := orderOf_dvd_iff_pow_eq_one.mp (f.ker.orderOf_dvd_natCard hu)
  rw [card,hk] at z
  refine ⟨b*u^(k+1),?_⟩
  calc c = b*b*u := by simp [u]
       _ = b*b*(u^(2*k+1)*u) := by rw [z,one_mul]
       _ = _ := by
         rw [show 2*k+1=k+(k+1) by omega,pow_add,pow_succ]; ac_rfl
private lemma sqClasses {D : Type*} [CommRing D] [IsLocalRing D] (two : IsUnit (2 : D))
    (x y : Dˣ) : x^2=y^2 ↔ x=y ∨ x= -y := by
  constructor
  · intro e; have h := congrArg Units.val e
    change x.val^2=y.val^2 at h
    have E : (x.val+y.val)*(x.val-y.val)=0 := by linear_combination h
    have U : IsUnit ((x.val+y.val)+(x.val-y.val)) := by
      rw [show x.val+y.val+(x.val-y.val)=2*x.val by ring]; exact two.mul x.isUnit
    rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add U with a|a
    · left; apply Units.ext; exact sub_eq_zero.mp (a.mul_right_inj.mp (E.trans (mul_zero _).symm))
    · right; apply Units.ext
      exact eq_neg_of_add_eq_zero_left (a.mul_left_inj.mp (E.trans (zero_mul _).symm))
  · rintro (rfl|rfl) <;> simp
private lemma evaluated (d : ℕ) [NeZero d] [IsLocalRing (F d)] (two : IsUnit (2 : F d))
    (a b s : (R d)ˣ) (h : s ^ 2 = a * b) (dn : 1 < d) :
    Farey.inverseCharSum (q := d^2) a b=
      (d:ℂ)*(ZMod.stdAddChar (2*s.val)+ZMod.stdAddChar (-(2*s.val))) := by
  classical
  let v := a⁻¹*s; let y := ru d v
  have eq (u : (F d)ˣ) : ru d a*u=ru d b*u⁻¹ ↔ u=y ∨ u= -y := by
    rw [←sqClasses two]; have HH := congrArg (ru d) h; rw [map_pow,map_mul] at HH
    have sy : y=(ru d a)⁻¹*ru d s := by simp [y,v]
    rw [sy,mul_pow,HH]; constructor
    · intro e; calc u^2 = (ru d a)⁻¹*(ru d a*u)*u := by simp [sq]
                    _ = _ := by rw [e]; group
    · intro e; calc ru d a*u = ru d a*u^2*u⁻¹ := by group
                    _ = _ := by rw [e]; group
  have ne : y≠ -y := by
    intro e; have t : (2:F d)*y.val=0 := by
      have h := congrArg Units.val e; change y.val= -y.val at h; linear_combination h
    have := y.isUnit.mul_left_inj.mp (t.trans (zero_mul _).symm)
    have nn : Nontrivial (F d) := ZMod.nontrivial_iff.mpr (by omega)
    exact two.ne_zero this
  let l (k : (F d)ˣ) := if k=y then v else if k= -y then -v else liftU d k
  have hl (k) : ru d (l k)=k := by
    by_cases h : k=y
    · subst k; simp [l,y]
    by_cases e : k= -y
    · subst k; rw [show l (-y)= -v by simp only [l,ite_eq_right ne.symm,ite_true]]
      apply Units.ext; exact map_neg (red d) v.val
    · simp [l,h,e,liftOk]
  have av : a*v=s := by simp [v]
  have bv : b*v⁻¹=s := by
    apply mul_right_cancel (b:=v); rw [inv_mul_cancel_right]
    calc b = a⁻¹*(a*b) := by group
         _ = s*v := by rw [←h]; dsimp [v]; simp [sq,mul_comm,mul_assoc]
  rw [fibers d a b l hl]; congr 1
  calc _ = ∑ k ∈ ({y,-y}:Finset _), ZMod.stdAddChar ((a*l k).val+(b*(l k)⁻¹).val) := by
         have iff (u : (F d)ˣ) : ru d a*u=ru d b*u⁻¹ ↔ u ∈ ({y,-y}:Finset _) := by simp [eq]
         simp only [iff,Finset.sum_ite_mem,Finset.univ_inter]
       _ = _ := by
         rw [Finset.sum_pair ne,show l y=v by simp only [l,ite_true],
           show l (-y)= -v by simp only [l,ite_eq_right ne.symm,ite_true]]
         simp only [av,bv,mul_neg,inv_neg,Units.val_neg,←two_mul]
private lemma vanish {p h : ℕ} [Fact p.Prime] [NeZero h] (a b : (R (p ^ h))ˣ)
    (nonsq : ¬IsSquare (ZMod.unitsMap (dvd_trans (dvd_pow_self p (NeZero.ne h))
      (dvd_pow_self (p^h) (by decide : 2≠0))) (a*b))) :
    Farey.inverseCharSum (q := (p^h)^2) a b=0 := by
  let d := p^h
  rw [fibers d a b (liftU d) (liftOk d)]
  have no (y : (F d)ˣ) (e : ru d a*y=ru d b*y⁻¹) : False := by
    let f := ZMod.unitsMap (dvd_pow_self p (NeZero.ne h)); apply nonsq
    have comp := ZMod.unitsMap_comp (dvd_pow_self p (NeZero.ne h))
      (dvd_pow_self (p^h) (by decide : 2≠0))
    change IsSquare ((ZMod.unitsMap _ ) (a*b)); rw [←comp]; change IsSquare (f (ru d (a*b)))
    use f (ru d a*y); rw [←map_mul, (ru d).map_mul]; apply congrArg f
    calc ru d a*ru d b = (ru d a)*(ru d b*y⁻¹)*y := by group
         _ = _ := by rw [←e]; ac_rfl
  simp [fun y => show ru d a*y≠ru d b*y⁻¹ from no y]
private def sec15 (y : (ZMod 15)ˣ) : (ZMod (15^2))ˣ := ZMod.unitOfCoprime y.val.val
  ((ZMod.val_coe_unit_coprime y).pow_right 2)
private lemma sec15ok (y : (ZMod 15)ˣ) : ru 15 (sec15 y)=y := by
  apply Units.ext; change red 15 ((y.val.val:ℕ):ZMod (15^2))=y.val
  rw [map_natCast,ZMod.natCast_zmod_val]
private lemma concrete : Farey.inverseCharSum (q := 225) 1 1=
    15*(ZMod.stdAddChar (8:ZMod 9)+ZMod.stdAddChar (-8:ZMod 9))*
    (ZMod.stdAddChar (3:ZMod 25)+ZMod.stdAddChar (-3:ZMod 25)) := by
  let T : Finset (ZMod 15)ˣ := {1,ZMod.unitOfCoprime 4 (by decide),
    ZMod.unitOfCoprime 11 (by decide),-1}
  have roots : ∀ x : (ZMod 15)ˣ,x=x⁻¹ ↔ x ∈ T := by decide +kernel
  have H := fibers 15 1 1 sec15 sec15ok
  simp only [map_one,one_mul,roots,Finset.sum_ite_mem,Finset.univ_inter] at H
  let E (x : ZMod 225) := ZMod.stdAddChar x
  have F : ∑ y ∈ T,E ((sec15 y).val+(sec15 y).inv)=E 2+E 173+E 52+E 223 := by
    dsimp only [T]; rw [Finset.sum_insert (by decide +kernel),Finset.sum_insert (by decide +kernel),
      Finset.sum_insert (by decide +kernel),Finset.sum_singleton]
    let g (u : (ZMod 15)ˣ) := (sec15 u).val+(sec15 u).inv
    have eq : g 1=2 ∧ g (ZMod.unitOfCoprime 4 (by decide))=173 ∧
        g (ZMod.unitOfCoprime 11 (by decide))=52 ∧ g (-1)=223 := by decide +kernel
    change E (g 1)+(E (g _)+(E (g _)+E (g _)))=_
    rw [eq.1,eq.2.1,eq.2.2.1,eq.2.2.2]; abel
  change Farey.inverseCharSum (q := 225) 1 1=(15:ℂ)*_ at H
  rw [H]; change (15:ℂ)*(∑ y ∈ T,E ((sec15 y).val+(sec15 y).inv))=_
  rw [F]
  have lift (m q : ℕ) [NeZero m] (z : ℤ) (eq : m*q=225) :
      ZMod.stdAddChar (z:ZMod m)=E (((q:ℤ)*z:ℤ):ZMod 225) := by
    change ZMod.stdAddChar (z:ZMod m)=ZMod.stdAddChar (((q:ℤ)*z:ℤ):ZMod 225)
    rw [ZMod.stdAddChar_coe,ZMod.stdAddChar_coe]; apply congrArg Complex.exp; push_cast
    have := congrArg (Nat.cast (R:=ℂ)) eq; push_cast at this
    have nz : (m:ℂ)≠0 := by exact_mod_cast NeZero.ne m
    field_simp; linear_combination -(z:ℂ)*this
  have a := lift 9 25 8 (by decide); have b := lift 9 25 (-8) (by decide)
  have c := lift 25 9 3 (by decide); have d := lift 25 9 (-3) (by decide)
  change ZMod.stdAddChar (8:ZMod 9)=E 200 at a; change ZMod.stdAddChar (-8:ZMod 9)=E (-200) at b
  change ZMod.stdAddChar (3:ZMod 25)=E 27 at c; change ZMod.stdAddChar (-3:ZMod 25)=E (-27) at d
  have pair (j k : ZMod 225) (v : ZMod 225) (eq : j+k=v) : E j*E k=E v :=
    ((ZMod.stdAddChar (N:=225)).map_add_eq_mul j k).symm.trans (congrArg E eq)
  rw [a,b,c,d,←pair 200 27 2 (by decide +kernel),
    ←pair 200 (-27) 173 (by decide +kernel),←pair (-200) 27 52 (by decide +kernel),
    ←pair (-200) (-27) 223 (by decide +kernel)]; ring

/-- **Even prime-power Kloosterman sums and the twisted product at 225.**
For an odd prime p and positive h put d=pʰ, n=d², and take units a,b modulo n. Write e(t)
for exp(2πit/n). The sum of e(ax+b/x) over units x modulo n vanishes if ab is a nonsquare
modulo p. Otherwise ab has a square root s modulo n and the sum equals d(e(2s)+e(−2s))
for either choice of s. Grouping the summands by their reductions modulo d cancels every
group except the two where ax and b/x agree modulo d. At modulus 225 and a=b=1 the sum
factors as 15 times the product of the sums of the exponentials at ±8/9 and ±3/25, using
exp(2πit) for each phase t. The inverse CRT multipliers are 4 modulo 9 and 14 modulo 25.

Source: Noam Elkies, *An application of Kloosterman sums*, [p. 1 and Exercise 3, p. 3](https://people.math.harvard.edu/~elkies/M229.19/kloos.pdf#page=3).
The prime-power evaluation and the example with these additive characters are derived here. -/
public theorem
    _root_.MetaMathlibExt.even_prime_power_kloosterman_sums_and_the_twisted_product_at_225 :
    (∀ (p h : ℕ) [Fact p.Prime] [NeZero h], Odd p → ∀ a b : (ZMod ((p^h)^2))ˣ,
      let c := ZMod.unitsMap (dvd_trans (dvd_pow_self p (NeZero.ne h))
        (dvd_pow_self (p^h) (by decide : 2≠0))) (a*b)
      (¬IsSquare c → Farey.inverseCharSum (q := (p^h)^2) a b=0) ∧
      (IsSquare c → ∃ s : (ZMod ((p^h)^2))ˣ,s^2=a*b) ∧
      (∀ s : (ZMod ((p^h)^2))ˣ,s^2=a*b → Farey.inverseCharSum (q := (p^h)^2) a b=(p^h:ℕ)*
        (ZMod.stdAddChar (2*s.val)+ZMod.stdAddChar (-(2*s.val))))) ∧
    Farey.inverseCharSum (q := 225) 1 1=15*(ZMod.stdAddChar (8:ZMod 9)+ZMod.stdAddChar (-8:ZMod 9))*
      (ZMod.stdAddChar (3:ZMod 25)+ZMod.stdAddChar (-3:ZMod 25)) := by
  refine ⟨?_,concrete⟩; intro p h _ _ odd a b
  have gp : p.Prime := Fact.out; have pos := gp.one_lt
  refine ⟨vanish a b,?_,?_⟩
  · intro sqc; obtain ⟨v,hv⟩ := sqLift (p:=p) (n:=h*2) (q:=(p^h)^2)
      (Nat.mul_ne_zero (NeZero.ne h) (by decide)) (pow_mul p h 2).symm odd (a*b) _ sqc
    exact ⟨v,(sq v).trans hv.symm⟩
  · intro s hs
    have two : IsUnit (2:ZMod (p^h)) := by
      exact (ZMod.unitOfCoprime 2 (Nat.coprime_two_left.mpr (odd.pow : Odd (p^h)))).isUnit
    exact evaluated _ two a b s hs (Nat.one_lt_pow (NeZero.ne h) pos)

end SquareModulusSums
end MetaMathlibExt
