/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace MetaMathlibExt
namespace Quartic650
open Finset
/-- The first quadratic factor of the plane quartic. -/
@[expose] public def f {R : Type*} [CommRing R] (x z : R) := x^2-2*x*z-z^2
/-- The factor x²+z², positive over the integers when x>0. -/
@[expose] public def g {R : Type*} [CommRing R] (x z : R) := x^2+z^2
private lemma pair {p : ℕ} (hp : p.Prime) {x z : ℤ} (cop : x.natAbs.Coprime z.natAbs)
    (x0 : (x : ZMod p) = 0) (z0 : (z : ZMod p) = 0) : False := by
  have h (a : ℤ) (e : (a:ZMod p)=0) : p∣a.natAbs := by
    have t := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp e
    simpa using Int.natAbs_dvd_natAbs.mpr t
  exact hp.not_dvd_one (cop ▸ Nat.dvd_gcd (h x x0) (h z z0))
private def red2 := ZMod.castHom (by decide : 2∣8) (ZMod 2)
private lemma modEight (X Y Z : ZMod 8) (e : Y ^ 4 = f X Z * g X Z) (h : g (red2 X)
    (red2 Z) = 0) : red2 X = 0 ∧ red2 Z = 0 :=
  (by decide +kernel : ∀ U V W : ZMod 8,V^4=f U W*g U W → g (red2 U) (red2 W)=0 → red2 U=0 ∧
    red2 W=0) X Y Z e h
private lemma common {x y z : ℤ} (cop : x.natAbs.Coprime z.natAbs) (eq : y ^ 4 = f x z * g x z) :
    (f x z).natAbs.Coprime (g x z).natAbs := by
  by_contra bad; obtain ⟨p,hp,a,b⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
  have prime : Fact p.Prime := ⟨hp⟩
  have red (t : ℤ) (h : p∣t.natAbs) : (t:ZMod p)=0 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr; apply Int.natAbs_dvd_natAbs.mp; simpa using h
  have a' := red _ a; have b' := red _ b
  simp only [f,g,Int.cast_sub,Int.cast_pow,Int.cast_mul,Int.cast_add,Int.cast_ofNat] at a' b'
  by_cases two : p=2
  · subst p; have e := congrArg (fun n : ℤ => (n:ZMod 8)) eq
    simp only [f,g,Int.cast_pow,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_ofNat] at e
    have test := modEight x y z e
    have zz (v : ℤ) : red2 (v:ZMod 8)=(v:ZMod 2) := map_intCast _ _
    rw [zz,zz] at test; obtain ⟨u,v⟩ := test b'; exact pair Nat.prime_two cop u v
  · have nd : (2:ZMod p)≠0 := fun k => two ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
    ((ZMod.natCast_eq_zero_iff 2 p).mp k))
    have t : (2:ZMod p)*z*(x+z)=0 := by linear_combination b'-a'
    have zz : (z:ZMod p)=0 := by
      rcases mul_eq_zero.mp t with ch|ch
      · exact (mul_eq_zero.mp ch).resolve_left nd
      · have e : (x:ZMod p)= -z := eq_neg_of_add_eq_zero_left ch
        rw [e,neg_sq] at b'; have w : (2:ZMod p)*z^2=0 := by linear_combination b'
        exact sq_eq_zero_iff.mp ((mul_eq_zero.mp w).resolve_left nd)
    rw [zz,zero_pow (by decide : 2≠0),add_zero] at b'; exact pair hp cop (sq_eq_zero_iff.mp b') zz
private lemma separate {a b c : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (cop : a.Coprime b)
    (e : a * b = c ^ 4) : ∃ r, a = r ^ 4 := by
  refine ⟨∏ p∈a.primeFactors,p^(a.factorization p/4),?_⟩
  rw [←prod_pow]; conv_lhs => rw [Nat.prod_primeFactors_pow_factorization ha]
  apply prod_congr rfl; intro p mem; have dv := Nat.dvd_of_mem_primeFactors mem
  have hp := Nat.prime_of_mem_primeFactors mem
  have nb : ¬p∣b := fun h => hp.not_dvd_one (cop ▸ Nat.dvd_gcd dv h)
  have eq := congrArg (fun n : ℕ => n.factorization p) e
  rw [Nat.factorization_mul ha hb,Nat.factorization_pow,Finsupp.add_apply,Finsupp.smul_apply,
    Nat.factorization_eq_zero_of_not_dvd nb,add_zero,smul_eq_mul] at eq
  rw [←pow_mul,show a.factorization p/4*4=a.factorization p by omega]
private lemma fourths {x y z : ℤ} (hx : 0 < x) (cop : x.natAbs.Coprime z.natAbs)
    (e : y ^ 4 = f x z * g x z) : ∃ a b : ℤ, 0<a ∧ 0<b ∧ f x z = a ^ 4 ∧ g x z = b ^ 4 := by
  have cg := common cop e; have gp : 0<g x z := by dsimp [g]; positivity
  have fp : 0≤f x z := nonneg_of_mul_nonneg_left (show 0≤f x z*g x z by rw [←e]; positivity) gp
  have fn : f x z≠0 := by
    intro zero; rw [zero,Int.natAbs_zero,Nat.coprime_zero_left] at cg
    have v : g x z=1 := by have h := Int.natAbs_of_nonneg gp.le; rw [cg] at h; exact h.symm
    unfold f at zero; unfold g at v
    have x1 : x=1 := by nlinarith [sq_nonneg z]
    rw [x1] at zero v; have z0 : z=0 := by nlinarith
    subst z; norm_num at zero
  have nav := congrArg Int.natAbs e; rw [Int.natAbs_pow,Int.natAbs_mul] at nav
  obtain ⟨a,ha⟩ := separate (Int.natAbs_ne_zero.mpr fn) (Int.natAbs_ne_zero.mpr gp.ne') cg nav.symm
  obtain ⟨b,hb⟩ := separate (Int.natAbs_ne_zero.mpr gp.ne') (Int.natAbs_ne_zero.mpr fn)
    cg.symm ((Nat.mul_comm ..).trans nav.symm)
  have A : f x z=(a:ℤ)^4 := by rw [←Int.natAbs_of_nonneg fp,ha]; norm_cast
  have B : g x z=(b:ℤ)^4 := by rw [←Int.natAbs_of_nonneg gp.le,hb]; norm_cast
  have ap : a≠0 := by rintro rfl; simp at A; contradiction
  have bp : b≠0 := by rintro rfl; simp at B; omega
  exact ⟨a,b,by exact_mod_cast Nat.pos_of_ne_zero ap,by exact_mod_cast Nat.pos_of_ne_zero bp,A,B⟩
private lemma residues {x y z : ℤ} (hx : 0 < x) (cop : x.natAbs.Coprime z.natAbs)
    (eq : y ^ 4 = f x z * g x z) : (x%8 = 1 ∨ x%8 = 7) ∧ 8 ∣ z := by
  obtain ⟨a,b,_,_,ha,hb⟩ := fourths hx cop eq
  let X : ZMod 16 := x; let Z : ZMod 16 := z
  let r := ZMod.castHom (by decide : 2∣16) (ZMod 2); let t := ZMod.castHom (by decide : 8∣16)
    (ZMod 8)
  have prim : ¬(r X=0 ∧ r Z=0) := by
    rintro ⟨h,k⟩; apply pair Nat.prime_two cop
    · simpa only [r,X,map_intCast] using h
    · simpa only [r,Z,map_intCast] using k
  have chk := (by dsimp only [r,t]; decide +kernel : ∀ (u v : ZMod 16),¬(r u=0 ∧ r v=0) →
    (∃ w : ZMod 16,f u v=w^4) → (∃ w : ZMod 16,g u v=w^4) → (t u=1 ∨ t u=7) ∧ t v=0) X Z prim
  have a16 : f X Z=(a:ZMod 16)^4 := by
    simpa only [X,Z,f,Int.cast_sub,Int.cast_mul,Int.cast_pow,Int.cast_ofNat] using
      congrArg (fun n : ℤ => (n:ZMod 16)) ha
  have b16 : g X Z=(b:ZMod 16)^4 := by
    simpa only [X,Z,g,Int.cast_add,Int.cast_pow] using congrArg (fun n : ℤ => (n:ZMod 16)) hb
  have e := chk ⟨_,a16⟩ ⟨_,b16⟩
  simp only [t,X,Z,map_intCast] at e; have v := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp e.2
  refine ⟨?_,v⟩; rcases e.1 with h|h
  · left; exact (ZMod.intCast_eq_intCast_iff x 1 8).mp h
  · right; exact (ZMod.intCast_eq_intCast_iff x 7 8).mp h

private lemma integral {u : ℚ} {N : ℤ} (h : u ^ 4 = (N : ℚ)) : ∃ y : ℤ, (y:ℚ) = u := by
  have d := congrArg Rat.den h; rw [Rat.den_pow,Rat.den_intCast] at d
  refine ⟨u.num,(Rat.den_eq_one_iff u).mp ?_⟩
  have pos := u.den_pos
  by_contra hn
  have v : 1<u.den := by omega
  exact (Nat.one_lt_pow (by decide : 4≠0) v).ne' d
private lemma liftRat {r w : ℚ} (h : w ^ 4 = f 1 r * g 1 r) : ∃ v : ℚ, v ^ 2 = 1 + r ^ 2 := by
  let x : ℤ := r.den; let z := r.num
  have dx : 0<x := by dsimp [x]; exact_mod_cast r.den_pos
  have cop : x.natAbs.Coprime z.natAbs := r.reduced.symm
  have ex : (x:ℚ)*r=z := r.den_mul_eq_num
  have eq : ((x:ℚ)*w)^4=(f x z*g x z:ℤ) := by
    push_cast [f,g]; rw [←ex]; unfold f g at h; linear_combination (x:ℚ)^4*h
  obtain ⟨y,Y⟩ := integral eq
  have e : y^4=f x z*g x z := by exact_mod_cast (show (y:ℚ)^4=(f x z*g x z:ℤ) by rw [Y,eq])
  obtain ⟨a,b,_,_,_,B⟩ := fourths dx cop e
  refine ⟨(b:ℚ)^2/x,?_⟩; have nz : (x:ℚ)≠0 := by exact_mod_cast dx.ne'
  have bz : (x:ℚ)^2+(z:ℚ)^2=(b:ℚ)^4 := by exact_mod_cast B
  rw [←ex] at bz; field_simp [nz]; linear_combination -bz
private lemma quotient (r w : ℚ) : w^4=f 1 r*g 1 r ↔ ∃ t s v : ℚ,
    s^2=2-t^8 ∧ (1+t^4)*r=s-1 ∧ v^2=1+r^2 ∧ w=t*v := by
  constructor
  · intro h; obtain ⟨v,b⟩ := liftRat h
    have nz : v≠0 := by intro z; rw [z] at b; nlinarith [sq_nonneg r]
    let t := w/v; let s := (1+t^4)*r+1
    have wv : w=t*v := (div_mul_cancel₀ w nz).symm
    have tg : t^4*(1+r^2)=1-2*r-r^2 := by
      apply mul_right_cancel₀ (show v^2≠0 from pow_ne_zero _ nz)
      rw [wv] at h; dsimp [f,g] at h; linear_combination h - (1-2*r-r^2+t^4*v^2)*b
    refine ⟨t,s,v,?_,by dsimp [s]; ring,b,wv⟩
    dsimp [s]; linear_combination (1+t^4)*tg
  · rintro ⟨t,s,v,hs,hr,hv,rfl⟩
    have ep : s=(1+t^4)*r+1 := by linarith
    rw [ep] at hs; have ht : 1+t^4≠0 := by positivity
    have k : t^4*(1+r^2)=1-2*r-r^2 := by apply mul_left_cancel₀ ht; linear_combination hs
    unfold f g; linear_combination (1+r^2)*k+t^4*(v^2+1+r^2)*hv
private def isFourth (a : ℤ) := decide (0≤a) && a.toNat.sqrt.sqrt^4 == a.toNat
private lemma isFourth_true (b : ℤ) : isFourth (b^4)=true := by
  have nn : 0≤b^4 := by positivity
  have e : (b^4).toNat=b.natAbs^4 := by
    rw [←Int.natAbs_pow]
    exact_mod_cast (Int.toNat_of_nonneg nn).trans (Int.natAbs_of_nonneg nn).symm
  unfold isFourth; rw [e]; simp only [decide_eq_true nn,Bool.true_and,beq_iff_eq]
  have s (r : ℕ) : (r^4).sqrt.sqrt=r := by
    rw [show r^4=(r*r)*(r*r) by ring,Nat.sqrt_eq,Nat.sqrt_eq]
  rw [s]
private def checkHeight (x j : ℕ) := j==32 || !(x%8==1 || x%8==7) ||
  !(isFourth (f (x:ℤ) (8*((j:ℤ)-32))) && isFourth (g (x:ℤ) (8*((j:ℤ)-32))))
private lemma bounded {x y z : ℤ} (hx : 0 < x) (cop : x.natAbs.Coprime z.natAbs)
    (eq : y ^ 4 = f x z * g x z) (bx : x ≤ 256) (bz : -256 ≤ z ∧ z ≤ 256) : x = 1 ∧ z = 0
      ∧ (y = 1 ∨ y = -1) := by
  obtain ⟨a,b,_,_,A,B⟩ := fourths hx cop eq; obtain ⟨res,⟨k,ek⟩⟩ := residues hx cop eq
  let i : Fin 257 := ⟨x.toNat,by omega⟩; let j : Fin 65 := ⟨(k+32).toNat,by omega⟩
  have chk := (by decide +kernel : ∀ i : Fin 257,∀ j : Fin 65,checkHeight i j=true) i j
  have xi : (i.val:ℤ)=x := by dsimp [i]; omega
  have zi : 8*((j.val:ℤ)-32)=z := by dsimp [j]; omega
  have r : i.val%8=1 ∨ i.val%8=7 := by dsimp [i]; omega
  simp only [checkHeight,xi,zi,A,B,isFourth_true,Bool.and_self,Bool.not_true,Bool.or_false] at chk
  have j32 : j.val=32 := by rcases r with h|h <;> simpa [h] using chk
  have z0 : z=0 := by dsimp [j] at j32; omega
  rw [z0] at cop eq; change x.natAbs.Coprime 0 at cop; have cp : x.natAbs=1 := by
    simpa [Nat.Coprime] using cop
  have x1 : x=1 := by have v := Int.natAbs_of_nonneg hx.le; rw [cp] at v; omega
  rw [x1] at eq; norm_num [f,g] at eq
  have v : (y-1)*(y+1)*(y^2+1)=0 := by linear_combination eq
  have v1 := (mul_eq_zero.mp v).resolve_right (by positivity : y^2+1≠0)
  exact ⟨x1,z0,by rcases mul_eq_zero.mp v1 with hv|hv <;> omega⟩
end Quartic650
open Quartic650

/-- **Coprime fourth powers and rational lifts on the modular quartic X650.**
The plane quartic is Y⁴=(X²−2XZ−Z²)(X²+Z²). For a rational projective point, normalize X,Z to
coprime integers x,z, x>0. The resulting ordinate is an integer since its fourth power is
integral. Both factors are then positive, coprime fourth powers. In particular x≡1 or 7 mod 8 and
8 divides z. In the exhaustive range max(|x|,|z|)≤256 the projective points are exactly (1:1:0)
and (1:−1:0). This completeness assertion is limited to that height.

On the chart X=1 put r=Z/X and w=Y/X. Write v²=1+r², t=w/v, s=(1+t⁴)r+1.
Then s²=2−t⁸ and (U,V)=(t²,ts) satisfies V²=−U⁵+2U. Conversely take
r=(s−1)/(1+t⁴); a rational v with v²=1+r² gives the lift w=tv. Among d=1,−1,2,−2
only 1 permits a primitive solution modulo 8 of x²−2xz−z²=du², x²+z²=dv², y²=duv.

Source: J. Rouse and D. Zureick-Brown, *Elliptic curves over Q and 2-adic images of Galois*,
[§9, p. 28](https://arxiv.org/pdf/1402.5997#page=28), gives the quartic and its covers.
The fourth-power refinement, return criterion and bounded count are derived here. -/
public theorem coprime_fourth_powers_and_rational_lifts_on_the_modular_quartic_x650 :
    (∀ (x z : ℤ) (q : ℚ),0<x → x.natAbs.Coprime z.natAbs → q^4=(f x z*g x z:ℤ) →
      ∃ y : ℤ,(y:ℚ)=q ∧ (f x z).natAbs.Coprime (g x z).natAbs ∧
      (∃ a b : ℤ,0<a ∧ 0<b ∧ f x z=a^4 ∧ g x z=b^4) ∧
      ((x%8=1 ∨ x%8=7) ∧ 8∣z) ∧ (x≤256 → -256≤z ∧ z≤256 → x=1 ∧ z=0 ∧ (y=1 ∨ y= -1))) ∧
    (∀ r w : ℚ,w^4=f 1 r*g 1 r ↔ ∃ t s v : ℚ,s^2=2-t^8 ∧ (1+t^4)*r=s-1 ∧ v^2=1+r^2 ∧ w=t*v) ∧
    (∀ t s : ℚ,s^2=2-t^8 → (t*s)^2= -(t^2)^5+2*t^2) ∧
    (∀ d ∈ ([1,-1,2,-2] : List (ZMod 8)), ∀ x z u v y : ZMod 8,
      (x.val%2=1 ∨ z.val%2=1) → f x z=d*u^2 → g x z=d*v^2 → y^2=d*u*v → d=1) := by
  refine ⟨?_,quotient,fun t s h => by linear_combination t^2*h,?_⟩
  · intro x z q hx cp h; obtain ⟨y,rfl⟩ := integral h
    have e : y^4=f x z*g x z := by exact_mod_cast h
    exact ⟨y,rfl,common cp e,fourths hx cp e,residues hx cp e,bounded hx cp e⟩
  · decide +kernel
end MetaMathlibExt
