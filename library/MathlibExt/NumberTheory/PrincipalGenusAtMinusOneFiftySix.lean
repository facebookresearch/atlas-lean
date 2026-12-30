/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.GaussClassNumberTotient
public import MathlibExt.NumberTheory.QuadraticForms.AlignedForms
public import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic

namespace MetaMathlibExt
namespace GenusOneFiftySix

private abbrev T := ℤ × ℤ × ℤ
private abbrev U := Fin 4
private def E {R : Type*} [CommRing R] (F G : T) (v : U → R) : Prop :=
  let (a,b,c) := F; let (d,e,f) := G; let p := v 0; let q := v 1; let r := v 2; let s := v 3
  p*s-q*r=1 ∧ d=a*p^2+b*p*r+c*r^2 ∧ e=2*a*p*q+b*(p*s+q*r)+2*c*r*s ∧ f=a*q^2+b*q*s+c*s^2
/-- Proper equivalence of integral forms after reduction modulo a positive integer. -/
public def modEq (n : ℕ) (F G : ℤ × ℤ × ℤ) : Prop := ∃ v : Fin 4 → ZMod n,E F G v
private lemma liftE {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (F G : T) (v : U → R)
    (h : E F G v) : E F G (f ∘ v) := by
  rcases F with ⟨a,b,c⟩; rcases G with ⟨d,e,g⟩; obtain ⟨p,q,r,s⟩ := h
  dsimp [E] at p q r s ⊢; exact ⟨by simpa using congrArg f p,by simpa using congrArg f q,
    by simpa [map_ofNat] using congrArg f r,by simpa using congrArg f s⟩
private lemma compE {R : Type*} [CommRing R] {F G H : T} {v w : U → R} (a : E F G v) (b : E G H w) :
    ∃ u : U → R,E F H u := by
  obtain ⟨p,q,r,s⟩ := a; obtain ⟨i,j,k,l⟩ := b
  use ![v 0*w 0+v 1*w 2,v 0*w 1+v 1*w 3,v 2*w 0+v 3*w 2,v 2*w 1+v 3*w 3]
  dsimp [E] at *; refine ⟨?_,?_,?_,?_⟩
  · linear_combination (w 0*w 3-w 1*w 2)*p+i
  all_goals rw [q,r,s] at j k l
  all_goals first | linear_combination j | linear_combination k | linear_combination l
private lemma fromZ {F G : T} (h : BinaryQuadraticForm.ProperlyEquivalent F G) (n : ℕ) :
    modEq n F G := by
  obtain ⟨p,q,r,s,hd,eq⟩ := BinaryQuadraticForm.properlyEquivalent_iff_exists.mp h
  subst G; exact ⟨_,liftE (Int.castRingHom (ZMod n)) _ _ ![p,q,r,s] ⟨hd,rfl,rfl,rfl⟩⟩
private def F : T := (1,0,39)
private def G : T := (3,0,13)
private lemma split4 {R : Type*} [CommRing R] (u : R) (h : 4 * u = 1) : ∃ v : U → R,E F G v := by
  use ![3*u,-13*u,u,u]; dsimp [E,F,G]; have hh := congrArg (·^2) h
  refine ⟨?_,?_,?_,?_⟩ <;>
    first | linear_combination hh | linear_combination -3*hh
          | linear_combination -13*hh | ring
private lemma split5 {R : Type*} [CommRing R] (u : R) (h : 5 * u = 1) : ∃ v : U → R,E F G v := by
  use ![6*u,-13*u,u,2*u]; dsimp [E,F,G]; have hh := congrArg (·^2) h
  refine ⟨?_,?_,?_,?_⟩ <;>
    first | linear_combination hh | linear_combination -3*hh
          | linear_combination -13*hh | ring
private lemma allMod (n : ℕ) (hn : n ≠ 0) : modEq n F G := by
  obtain ⟨a,b,hb,rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn
  have cop : (2^a).Coprime b := (Nat.coprime_two_left.mpr hb).pow_left a
  have c5 : Nat.Coprime 5 (2^a) := (show Nat.Coprime 5 2 by decide).pow_right a
  have c4 : Nat.Coprime 4 b := (Nat.coprime_two_left.mpr hb).pow_left 2
  obtain ⟨v,hv⟩ := split5 (R:=ZMod (2^a)) _ (ZMod.coe_mul_inv_eq_one 5 c5)
  obtain ⟨w,hw⟩ := split4 (R:=ZMod b) _ (ZMod.coe_mul_inv_eq_one 4 c4)
  let V (i : U) := (v i,w i)
  have H : E F G V := by
    obtain ⟨a,b,c,d⟩ := hv; obtain ⟨e,f,g,h⟩ := hw
    exact ⟨Prod.ext a e,Prod.ext b f,Prod.ext c g,Prod.ext d h⟩
  exact ⟨_,liftE (ZMod.chineseRemainder cop).symm.toRingHom F G V H⟩
private def red : Finset T := (reducedFormsOfDiscriminant (-156)).filter
  (fun t => Int.gcd (Int.gcd t.1 t.2.1 : ℤ) t.2.2=1)
private lemma listAll : red={F,G,(5,2,8),(5,-2,8)} := by decide +kernel
private lemma obstruction (b : ℤ) : ¬modEq 3 F (5,b,8) := by
  rintro ⟨v,_,ha,_⟩; change (5:ZMod 3)=1*(v 0)^2+0*v 0*v 2+39*(v 2)^2 at ha
  exact (by decide +kernel : ∀ p r : ZMod 3,¬(5=1*p^2+0*p*r+39*r^2)) _ _ ha
private lemma classify (f : T) (pr : Int.gcd (Int.gcd f.1 f.2.1 : ℤ) f.2.2 = 1) (a : 0 < f.1)
    (d : discrim f.1 f.2.1 f.2.2 = -156) : (∀ n,n ≠ 0 → modEq n F f) ↔
    BinaryQuadraticForm.ProperlyEquivalent F f ∨ BinaryQuadraticForm.ProperlyEquivalent G f := by
  constructor
  · intro all; obtain ⟨g,h,r⟩ := GaussClassNumberTotient.exists_reduced f a (by rw [d]; decide)
    have dg : discrim g.1 g.2.1 g.2.2= -156 := h.discrim_eq.trans d
    have m : g ∈ red := Finset.mem_filter.mpr
      ⟨GaussClassNumberTotient.mem_reducedForms.mpr ⟨r,dg⟩,h.gcd_eq_one pr⟩
    rw [listAll] at m; simp only [Finset.mem_insert,Finset.mem_singleton] at m
    have K : modEq 3 F g := by
      obtain ⟨v,hv⟩ := all 3 (by decide); obtain ⟨w,hw⟩ := fromZ h 3; exact compE hv hw
    rcases m with rfl|rfl|rfl|rfl
    · exact Or.inl h.symm
    · exact Or.inr h.symm
    · exact False.elim (obstruction 2 K)
    · exact False.elim (obstruction (-2) K)
  · rintro (h|h) n hn
    · exact fromZ h n
    · obtain ⟨v,hv⟩ := allMod n hn; obtain ⟨w,hw⟩ := fromZ h n; exact compE hv hw
private lemma distinct : ¬BinaryQuadraticForm.ProperlyEquivalent F G := by
  intro h; have e := GaussClassNumberTotient.eq_of_equiv_of_reduced (F:=F) (G:=G)
    (by norm_num [F,BinaryQuadraticForm.IsGaussReduced,discrim])
    (by norm_num [G,BinaryQuadraticForm.IsGaussReduced,discrim]) h
  exact (by decide : F≠G) e
private lemma no61 (x y : ℤ) : x^2+39*y^2≠61 := by
  intro h; have by' : -1≤y ∧ y≤1 := by constructor <;> nlinarith [sq_nonneg x]
  obtain ⟨lo,hi⟩ := by'
  have bound : -8≤x ∧ x≤8 := by constructor <;> nlinarith [sq_nonneg y]
  obtain ⟨L,H⟩ := bound; interval_cases y <;> interval_cases x <;> norm_num at h

end GenusOneFiftySix

open GenusOneFiftySix BinaryQuadraticForm in
/-- **The two proper classes in the principal genus of discriminant minus 156.**
For primitive positive binary quadratic forms of discriminant −156, the principal form x²+39y²
and the form 3x²+13y² are properly equivalent modulo every positive integer but not over the
integers. Their proper classes are exactly those locally equivalent to the principal form. The
other two primitive reduced forms are (5,2,8) and (5,−2,8), with the middle coefficient multiplying
xy. The number 61 is represented integrally by the second form and rationally, but not integrally,
by the first.

Source: Franz Lemmermeyer, *The Development of the Principal Genus Theorem*, [pp. 3–4](https://arxiv.org/pdf/math/0207306#page=4).
The full list and the proper substitutions for every modulus are deductions from the example. -/
public theorem the_two_proper_classes_in_the_principal_genus_of_discriminant_minus_156 :
    let F : ℤ × ℤ × ℤ := (1,0,39); let G : ℤ × ℤ × ℤ := (3,0,13)
    ((reducedFormsOfDiscriminant (-156)).filter
      (fun t => Int.gcd (Int.gcd t.1 t.2.1 : ℤ) t.2.2=1))={F,G,(5,2,8),(5,-2,8)} ∧
    (∀ n : ℕ,n≠0 → modEq n F G) ∧ ¬ProperlyEquivalent F G ∧
    (∀ f : ℤ × ℤ × ℤ, Int.gcd (Int.gcd f.1 f.2.1 : ℤ) f.2.2=1 → 0<f.1 →
      discrim f.1 f.2.1 f.2.2= -156 → ((∀ n,n≠0 → modEq n F f) ↔
      ProperlyEquivalent F f ∨ ProperlyEquivalent G f)) ∧
    (3:ℤ)*4^2+13*1^2=61 ∧ (25/4:ℚ)^2+39*(3/4)^2=61 ∧ ∀ x y : ℤ,x^2+39*y^2≠61 :=
  ⟨listAll,allMod,distinct,classify,by decide,by norm_num,no61⟩

end MetaMathlibExt
