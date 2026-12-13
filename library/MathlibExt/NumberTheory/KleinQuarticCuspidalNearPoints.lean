/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Tactic

namespace MetaMathlibExt
namespace KleinCusp
public abbrev V := ℕ×ℕ×ℕ
/-- Evaluate the quartic at signed coordinates $(x,y,z)$. When the stored second coordinate
is the magnitude $y$ of a negative coordinate, the caller supplies $-y$. -/
public def K (x y z : ℤ) := x^3*y+y^3*z+z^3*x
public def par (u : ℕ × ℕ) : V := (u.1 ^ 3, u.1 * u.2 ^ 2, u.2 ^ 3)
public abbrev primitive (v : V) := Nat.gcd v.1 (Nat.gcd v.2.1 v.2.2)=1
public abbrev cusp (v : V) := 0<v.1 ∧ 0<v.2.2 ∧ v.2.1^3=v.1*v.2.2^2 ∧ primitive v
private lemma inj : Function.Injective par := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  have e : a^3=c^3 := congrArg Prod.fst h; have f : b^3=d^3 := congrArg (fun z:V => z.2.2) h
  exact Prod.ext ((Nat.pow_left_inj (by decide : 3≠0)).mp e) ((Nat.pow_left_inj
    (by decide : 3≠0)).mp f)
private lemma norm (a b : ℕ) : cusp (par (a,b)) ↔ 0<a ∧ 0<b ∧ a.Coprime b := by
  have g : (a*b^2).gcd (b^3)=b^2*(a.gcd b) := by
    rw [mul_comm a,show b^3=b^2*b by ring,Nat.gcd_mul_left]
  change (0<a^3 ∧ 0<b^3 ∧ (a*b^2)^3=a^3*(b^3)^2 ∧ (a^3).gcd ((a*b^2).gcd (b^3))=1) ↔ _
  rw [g]; constructor
  · rintro ⟨a0,b0,_,hp⟩; refine ⟨Nat.pos_of_ne_zero (fun e => by
      simp [e] at a0),Nat.pos_of_ne_zero (fun e => by simp [e] at b0),?_⟩
    have da : a.gcd b ∣ a^3 := (Nat.gcd_dvd_left a b).trans (dvd_pow_self a (by decide : 3≠0))
    exact Nat.eq_one_of_dvd_coprimes hp da (dvd_mul_left ..)
  · rintro ⟨a0,b0,h⟩; rw [h.gcd_eq_one,mul_one]
    exact ⟨by positivity,by positivity,by ring,Nat.Coprime.pow_right 2 (Nat.Coprime.pow_left 3 h)⟩
private lemma classify (v : V) : cusp v ↔ ∃! u : ℕ×ℕ,0<u.1 ∧ 0<u.2 ∧ u.1.Coprime u.2 ∧ par u=v := by
  rcases v with ⟨x,y,z⟩; constructor
  · rintro ⟨hx,hz,e,hp⟩; change 0<x at hx; change 0<z at hz; change y^3=x*z^2 at e
    change x.gcd (y.gcd z)=1 at hp
    let g:=y.gcd z; let a:=y/g; let b:=z/g
    have gp : 0<g := Nat.gcd_pos_of_pos_right _ hz
    have ya : a*g=y := Nat.div_mul_cancel (Nat.gcd_dvd_left ..)
    have zb : b*g=z := Nat.div_mul_cancel (Nat.gcd_dvd_right ..)
    have bp : 0<b := Nat.pos_of_ne_zero (fun h => (Nat.ne_of_gt hz) (by simpa only [h,
      zero_mul] using zb.symm))
    have yp : 0<y := Nat.pos_of_ne_zero (fun h => by
        rw [h] at e; exact (Nat.ne_of_gt (Nat.mul_pos hx (pow_pos hz 2))) (by simpa using e.symm))
    have ap : 0<a := Nat.pos_of_ne_zero (fun h => (Nat.ne_of_gt yp) (by simpa only [h,
      zero_mul] using ya.symm))
    have cop : a.Coprime b := Nat.coprime_div_gcd_div_gcd gp
    have e1 : (a^3*g)*g^2=(x*b^2)*g^2 := by rw [←ya,←zb] at e; linear_combination e
    have eq := Nat.mul_right_cancel (pow_pos gp 2) e1
    have db : b^2 ∣ a^3*g := ⟨x,by rw [eq,mul_comm]⟩
    obtain ⟨k,hk⟩ := (Nat.Coprime.pow_right 3 (Nat.Coprime.pow_left 2
      cop.symm)).dvd_of_dvd_mul_left db
    have xx : x=a^3*k := by apply Nat.mul_right_cancel (pow_pos bp 2); rw [←eq,hk]; ring
    have yy : y=a*b^2*k := by rw [←ya,hk]; ring
    have zz : z=b^3*k := by rw [←zb,hk]; ring
    have dk : k ∣ g := hk ▸ dvd_mul_left ..
    have dx : k∣x := by rw [xx]; exact dvd_mul_left ..
    have kk := Nat.eq_one_of_dvd_coprimes (show x.Coprime g from hp) dx dk
    rw [kk,mul_one] at xx yy zz
    have pv : par (a,b)=(x,y,z) := by rw [xx,yy,zz]; rfl
    exact ⟨(a,b),⟨ap,bp,cop,pv⟩,fun _ h => inj (h.2.2.2.trans pv.symm)⟩
  · rintro ⟨⟨a,b⟩,⟨ha,hb,h,e⟩,_⟩; rw [←e]; exact (norm a b).mpr ⟨ha,hb,h⟩
private lemma valK (a b : ℕ) : K (a^3) (-((a:ℤ)*b^2)) (b^3)= -((a:ℤ)^10*b^2) := by unfold K; ring
private abbrev pairA (b : ℕ) : ℕ×ℕ := (1,b)
private abbrev pairB (i : ℕ) : ℕ×ℕ := (2,1025+2*i)
public def pairs := (Finset.Icc 2 10000).image pairA ∪ (Finset.range 4488).image pairB
public def points := pairs.image par
private lemma pairCond (a b : ℕ) : (a,b)∈pairs ↔
    (a=1 ∧ 2≤b ∧ b≤10000) ∨ (a=2 ∧ 1025≤b ∧ b≤10000 ∧ b%2=1) := by
  simp only [pairs,Finset.mem_union,Finset.mem_image,Finset.mem_Icc,Finset.mem_range,pairA,
    pairB,Prod.mk.injEq]; constructor
  · rintro (⟨i,⟨il,iu⟩,rfl,rfl⟩|⟨i,hi,rfl,rfl⟩)
    · exact Or.inl ⟨rfl,il,iu⟩
    · right; omega
  · rintro (⟨rfl,lo,hi⟩|⟨rfl,lo,hi,h⟩)
    · exact Or.inl ⟨b,⟨lo,hi⟩,rfl,rfl⟩
    · exact Or.inr ⟨(b-1025)/2,by omega,rfl,by omega⟩
private lemma cnt : points.card=14487 := by
  have a : Function.Injective pairA := fun _ _ h => congrArg Prod.snd h
  have b : Function.Injective pairB := by
    intro i j h; have e : 1025+2*i=1025+2*j := congrArg Prod.snd h; omega
  have ds : Disjoint ((Finset.Icc 2 10000).image pairA) ((Finset.range 4488).image pairB) := by
    rw [Finset.disjoint_left]; intro u hu hv; obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨j,_,e⟩ := Finset.mem_image.mp hv; exact (by decide : (2:ℕ)≠1) (congrArg Prod.fst e)
  rw [points,Finset.card_image_of_injective _ inj,pairs,Finset.card_union_of_disjoint ds,
    Finset.card_image_of_injective _ a,Finset.card_image_of_injective _ b,Finset.card_range,
      Nat.card_Icc]
public abbrev good (v : V) := cusp v ∧ v.1≤v.2.2 ∧ v.2.2≤10^12 ∧ |K v.1 (-v.2.1) v.2.2|<(v.2.2:ℤ)
private lemma target (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b) : good (par (a,b)) ↔
    (a,b)∈pairs := by
  have cs := (norm a b).mpr ⟨ha,hb,hc⟩
  have sz : b^3≤10^12 ↔ b≤10000 := by
    rw [show 10^12=(10000:ℕ)^3 by decide]; exact Nat.pow_le_pow_iff_left (by decide : 3≠0)
  have k : |K (a^3) (-((a:ℤ)*b^2)) (b^3)|<(b:ℤ)^3 ↔ a^10<b := by
    rw [valK,abs_neg,abs_of_nonneg (by positivity)]; norm_cast
    rw [pow_succ b 2,mul_comm (b^2),Nat.mul_lt_mul_right (pow_pos hb 2)]
  change cusp (par (a,b)) ∧ a^3≤b^3 ∧ b^3≤10^12 ∧ |K (a^3:ℕ) (-((a*b^2:ℕ):ℤ)) (b^3:ℕ)|<(b^3:ℕ) ↔ _
  norm_num at sz
  push_cast; rw [k,sz,Nat.pow_le_pow_iff_left (by decide : 3≠0),pairCond]; constructor
  · rintro ⟨_,_,h,ab⟩; have a2 : a<3 := by
      by_contra! ge; have l := Nat.pow_le_pow_left ge 10; norm_num at l; omega
    rcases (show a=1 ∨ a=2 by omega) with rfl|rfl
    · norm_num at ab; left; omega
    · have odd : ¬2 ∣ b := by intro dv; have := Nat.eq_one_of_dvd_coprimes hc (dvd_refl 2) dv; omega
      norm_num at ab; right; omega
  · rintro (⟨rfl,lo,hi⟩|⟨rfl,lo,hi,_⟩) <;> exact ⟨cs,by omega,hi,by norm_num; omega⟩
private lemma allPts (v : V) : v∈points ↔ good v := by
  constructor
  · intro h; obtain ⟨⟨a,b⟩,hp,rfl⟩ := Finset.mem_image.mp h
    have e := (pairCond a b).mp hp; have hb : 0<b := by rcases e with e|e <;> omega
    rcases e with ⟨rfl,_,_⟩|⟨rfl,_,_,odd⟩
    · exact (target _ _ (by decide) hb (Nat.coprime_one_left _)).mpr hp
    · have cop : Nat.Coprime 2 b := by rw [Nat.coprime_two_left]; exact Nat.odd_iff.mpr odd
      exact (target _ _ (by decide) hb cop).mpr hp
  · intro h; obtain ⟨⟨a,b⟩,⟨ha,hb,hc,rfl⟩,_⟩ := (classify v).mp h.1
    exact Finset.mem_image.mpr ⟨_,(target a b ha hb hc).mp h,rfl⟩
end KleinCusp
open KleinCusp

/-- **Primitive near points on a cuspidal section of the Klein quartic form.**
For K(X,Y,Z)=X³Y+Y³Z+Z³X, restrict to Y³+XZ²=0 with X,Z positive and gcd(X,|Y|,Z)=1.
The primitive triples are uniquely (a³,−ab²,b³) with a,b positive and coprime. Here
K=−a¹⁰b², so Z>|K| is exactly b>a¹⁰. With X≤Z≤10¹² this leaves a=1 and 2≤b≤10000
or a=2 and odd b with 1025≤b≤10000, giving exactly 14,487 points on this auxiliary cubic.
Off the cubic, K takes the respective values −49,−121,245,122741 at (1421,−1057,1501),
(7211,−8381,11010),(−1550,11817,32615),(−7871,175577,829244).

Source: Noam D. Elkies, *Rational points near curves and small nonzero |x³−y²| via lattice
reduction*, [§3.3, equations (28)–(29), pp. 21–22](https://arxiv.org/pdf/math/0005139#page=22). -/
public theorem primitive_near_points_on_a_cuspidal_section_of_the_klein_quartic_form :
    (∀ v,cusp v ↔ ∃! u : ℕ×ℕ,0<u.1 ∧ 0<u.2 ∧ u.1.Coprime u.2 ∧ par u=v) ∧
    (∀ a b : ℕ,K (a^3) (-((a:ℤ)*b^2)) (b^3)= -((a:ℤ)^10*b^2)) ∧
    (∀ v,v∈points ↔ good v) ∧ points.card=14487 ∧ K 1421 (-1057) 1501= -49 ∧
    K 7211 (-8381) 11010= -121 ∧ K (-1550) 11817 32615=245 ∧ K (-7871) 175577 829244=122741 :=
  ⟨classify,valK,allPts,cnt,by decide +kernel⟩
end MetaMathlibExt
