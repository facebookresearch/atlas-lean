/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Factoring a Legendre polynomial modulo the product of its coefficients

The mixed coefficients in a product of two linear forms exhibit square roots of the
negative pair products. Conversely, over each coefficient modulus the polynomial becomes
binary. Factor the binary forms and combine their coefficients by the Chinese remainder
theorem. This gives a polynomial identity, not only an equality of functions on residues.

## References

* Pete L. Clark, *Quadratic Forms over Global Fields*, §2.4, proof of Theorem 12, p. 7,
  <https://web.archive.org/web/20210107203231id_/http://math.uga.edu/~pete/qforms-global.pdf>.
-/

namespace MathlibExt.NumberTheory

open MvPolynomial

private def cert {R : Type*} [CommRing R] (a b c : R) := ∃ l m : Fin 3 → R,
  l 0*m 0=a ∧ l 1*m 1=b ∧ l 2*m 2=c ∧ l 0*m 1+l 1*m 0=0 ∧ l 0*m 2+l 2*m 0=0 ∧ l 1*m 2+l 2*m 1=0
private noncomputable def linear {R : Type*} [CommRing R] (x : Fin 3 → R) :
    MvPolynomial (Fin 3) R :=
  C (x 0)*X 0+C (x 1)*X 1+C (x 2)*X 2
private lemma factors {R : Type*} [CommRing R] (a b c : R) : cert a b c ↔ ∃ l m : Fin 3 → R,
    C a*X 0^2+C b*X 1^2+C c*X 2^2=linear l*linear m := by
  constructor
  · rintro ⟨l,m,h0,h1,h2,h01,h02,h12⟩
    refine ⟨l,m,?_⟩; dsimp only [linear]
    calc
      C a*X (0:Fin 3)^2+C b*X 1^2+C c*X 2^2 =
          C (l 0*m 0)*X 0^2+C (l 1*m 1)*X 1^2+C (l 2*m 2)*X 2^2 +
            C (l 0*m 1+l 1*m 0)*X 0*X 1+C (l 0*m 2+l 2*m 0)*X 0*X 2+
            C (l 1*m 2+l 2*m 1)*X 1*X 2 := by rw [h0,h1,h2,h01,h02,h12]; simp
      _ = (C (l 0)*X 0+C (l 1)*X 1+C (l 2)*X 2)*(C (m 0)*X 0+C (m 1)*X 1+C (m 2)*X 2) := by
        simp only [map_add,map_mul]; ring
  · rintro ⟨l,m,H⟩
    have ev (x y z : R) := congrArg (eval ![x,y,z]) H
    simp only [linear,map_mul,map_add,map_pow,eval_C,eval_X,Matrix.cons_val_zero,
      Matrix.cons_val_one,Matrix.cons_val_two] at ev
    change ∀ x y z : R, a*x^2+b*y^2+c*z^2 =
      (l 0*x+l 1*y+l 2*z)*(m 0*x+m 1*y+m 2*z) at ev
    have h0 := ev 1 0 0; have h1 := ev 0 1 0; have h2 := ev 0 0 1
    have h01 := ev 1 1 0; have h02 := ev 1 0 1; have h12 := ev 0 1 1
    simp only [zero_pow (by decide : 2≠0),one_pow,mul_zero,mul_one,zero_add,add_zero]
      at h0 h1 h2 h01 h02 h12
    exact ⟨l,m,h0.symm,h1.symm,h2.symm,by linear_combination h0+h1-h01,
      by linear_combination h0+h2-h02,by linear_combination h1+h2-h12⟩
private lemma certMap {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {a b c : R}
    (h : cert a b c) : cert (f a) (f b) (f c) := by
  obtain ⟨l,m,h0,h1,h2,h01,h02,h12⟩ := h; refine ⟨f ∘ l,f ∘ m,?_,?_,?_,?_,?_,?_⟩ <;>
    simp only [Function.comp_apply,← map_mul,← map_add,← map_zero f] <;> simp_all
private lemma prodCert {R S : Type*} [CommRing R] [CommRing S] (a b c : R × S) :
    cert a b c ↔ cert a.1 b.1 c.1 ∧ cert a.2 b.2 c.2 := by
  constructor
  · intro h; exact ⟨certMap (RingHom.fst R S) h,certMap (RingHom.snd R S) h⟩
  · rintro ⟨⟨l,m,e1,e2,e3,e4,e5,e6⟩,⟨u,v,h1,h2,h3,h4,h5,h6⟩⟩
    refine ⟨fun i ↦ (l i,u i),fun i ↦ (m i,v i),?_,?_,?_,?_,?_,?_⟩ <;>
      exact Prod.ext (by assumption) (by assumption)
private lemma crt {n m : ℕ} (h : n.Coprime m) (a b c : ℤ) :
    cert (a : ZMod (n*m)) b c ↔ cert (a : ZMod n) b c ∧ cert (a : ZMod m) b c := by
  let e := ZMod.chineseRemainder h
  constructor
  · intro H; have v := certMap e.toRingHom H
    simpa using (prodCert ..).mp v
  · intro H
    have v : cert (a : ZMod n × ZMod m) b c := (prodCert ..).mpr H
    simpa using certMap e.symm.toRingHom v
private lemma rotate {R : Type*} [CommRing R] {a b c : R} (h : cert a b c) : cert b c a := by
  obtain ⟨l,m,h0,h1,h2,h01,h02,h12⟩ := h
  exact ⟨![l 1,l 2,l 0],![m 1,m 2,m 0],h1,h2,h0,h12,by simpa [add_comm] using h01,
    by simpa [add_comm] using h02⟩
private lemma localCert {R : Type*} [CommRing R] (a b : R) (ha : IsUnit a) :
    cert a b 0 ↔ IsSquare (-(a*b)) := by
  constructor
  · rintro ⟨l,m,h0,h1,_,h01,-⟩; refine ⟨l 0*m 1,?_⟩
    rw [← h0,← h1]; linear_combination -(l 0*m 1)*h01
  · rintro ⟨r,hr⟩; obtain ⟨u,rfl⟩ := ha
    refine ⟨![1,r*(u⁻¹:Rˣ),0],![(u:R),-r,0],by simp,?_,by simp,by simp,by simp,by simp⟩
    change r*↑u⁻¹*(-r)=b
    calc r*(↑u⁻¹:R)*(-r) = (↑u⁻¹:R)*(-(r*r)) := by ring
         _ = b := by rw [← hr,neg_neg,← mul_assoc]; simp

/-- **The Legendre square-class conditions detect linear factorization modulo the discriminant.**
For positive pairwise coprime coefficients, the form $aX^2-bY^2-cZ^2$ factors into two
homogeneous linear forms modulo $abc$ exactly when the three pair products have the
prescribed square classes modulo the respective coefficients.

Source: Pete L. Clark, *Quadratic Forms over Global Fields*, §2.4, proof of Theorem 12, p. 7,
<https://web.archive.org/web/20210107203231id_/http://math.uga.edu/~pete/qforms-global.pdf>.
Clark uses squarefree coefficients; the factorization argument does not require squarefreeness. -/
public theorem legendre_congruence_linear_factors (a b c : ℕ) (hab : a.Coprime b)
    (hac : a.Coprime c) (hbc : b.Coprime c) :
    (∃ l m : Fin 3 → ZMod (a*b*c),
      C (a : ZMod (a*b*c))*X 0^2-C (b : ZMod (a*b*c))*X 1^2-C (c : ZMod (a*b*c))*X 2^2 =
      (∑ j, C (l j)*X j)*(∑ j, C (m j)*X j)) ↔
    IsSquare (-(b*c : ZMod a)) ∧ IsSquare (a*c : ZMod b) ∧ IsSquare (a*b : ZMod c) := by
  have eq := factors (a : ZMod (a*b*c)) (-(b:ZMod (a*b*c))) (-(c:ZMod (a*b*c))) |>.symm
  simp only [linear,map_neg,neg_mul,← sub_eq_add_neg] at eq
  simp only [Fin.sum_univ_three]; rw [eq]
  have e := (crt (hac.mul_left hbc) (a:ℤ) (-(b:ℤ)) (-(c:ℤ))).trans
    (and_congr (crt hab (a:ℤ) (-(b:ℤ)) (-(c:ℤ))) Iff.rfl)
  push_cast at e; rw [e]; simp only [ZMod.natCast_self,neg_zero]
  have ra : cert (0:ZMod a) (-b) (-c) ↔ IsSquare (-(b*c : ZMod a)) := by
    constructor
    · intro H; simpa using
        (localCert _ _ ((ZMod.isUnit_iff_coprime b a).mpr hab.symm).neg).mp (rotate H)
    · intro H; apply rotate; apply rotate
      apply (localCert _ _ ((ZMod.isUnit_iff_coprime b a).mpr hab.symm).neg).mpr
      simpa using H
  have rb : cert (a:ZMod b) 0 (-c) ↔ IsSquare (a*c : ZMod b) := by
    constructor
    · intro H; simpa [mul_comm] using
        (localCert _ _ ((ZMod.isUnit_iff_coprime c b).mpr hbc.symm).neg).mp (rotate (rotate H))
    · intro H; apply rotate
      apply (localCert _ _ ((ZMod.isUnit_iff_coprime c b).mpr hbc.symm).neg).mpr
      simpa [mul_comm] using H
  rw [ra,rb,localCert _ _ ((ZMod.isUnit_iff_coprime a c).mpr hac)]; simp [and_assoc]

end MathlibExt.NumberTheory
