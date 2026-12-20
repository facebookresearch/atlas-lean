/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.DedekindDomain.SInteger
public import Mathlib.NumberTheory.Padics.HeightOneSpectrum
import Mathlib.Tactic

/-!
# Rational S-units at two, three, and five

## References

* J. S. Milne, *Algebraic Number Theory*, v3.08, example following Theorem 5.11.
-/

namespace Rat
open IsDedekindDomain

private def term (s : Bool) (a b c : ℤ) : ℚ :=
  (if s then -1 else 1) * 2^a * 3^b * 5^c
private lemma nonzeroTerm (s : Bool) (a b c : ℤ) : term s a b c ≠ 0 := by
  cases s <;> simp [term,zpow_ne_zero]
private lemma primeVal (p k : ℕ) [Fact p.Prime] (hk : k.Prime) :
    padicValRat p (k : ℚ) = if p=k then 1 else 0 := by
  split_ifs with h
  · subst k; exact padicValRat.self hk.one_lt
  · have nd : ¬p ∣ k := fun d => h ((Nat.prime_dvd_prime_iff_eq Fact.out hk).mp d)
    simp [padicValRat.of_nat,multiplicity_eq_zero_of_not_dvd nd]
private lemma valTerm (p : ℕ) [Fact p.Prime] (s : Bool) (a b c : ℤ) :
    padicValRat p (term s a b c) =
      (if p=2 then a else 0)+(if p=3 then b else 0)+(if p=5 then c else 0) := by
  have v2 := primeVal p 2 (by decide); have v3 := primeVal p 3 (by decide)
  have v5 := primeVal p 5 (by decide)
  norm_num only [Nat.cast_ofNat] at v2 v3 v5
  cases s <;> simp [term,padicValRat.mul,zpow_ne_zero,v2,v3,v5,mul_ite]


private lemma padicOne {x : ℚ} (hx : x ≠ 0) (p : ℕ) [Fact p.Prime] :
    padicValuation p x = 1 ↔ padicValRat p x=0 := by
  change (if x=0 then 0 else WithZero.exp (-padicValRat p x)) = 1 ↔ _
  rw [ite_eq_right hx,←WithZero.exp_zero,WithZero.exp_injective.eq_iff,neg_eq_zero]
private lemma globalSign {x : ℚ} (hx : x ≠ 0) (H : ∀ p : ℕ, p.Prime → padicValRat p x=0) :
    x=1 ∨ x= -1 := by
  have den (w : ℚ) (hw : w ≠ 0) (h : ∀ p : ℕ, p.Prime → padicValRat p w=0) : w.den=1 := by
    apply Nat.eq_one_iff_not_exists_prime_dvd.mpr; intro p hp; let : Fact p.Prime := ⟨hp⟩
    exact padicValuation_le_one_iff.mp (((padicOne hw p).mpr (h _ hp)).le)
  have hd := den x hx H
  have hn := den x⁻¹ (inv_ne_zero hx) (fun p hp => by
    let : Fact p.Prime := ⟨hp⟩; rw [padicValRat.inv,H _ hp]; decide)
  rw [den_inv_of_ne_zero hx] at hn
  have hnum : x.num=1 ∨ x.num= -1 := by omega
  rw [←x.num_div_den,hd]; rcases hnum with h|h <;> simp [h]

/-- **Unique signed prime-power coordinates for the rational units away from two, three and five.**
Take $S$ to consist of the three prime ideals $(2),(3),(5)$ in the integers. A nonzero
rational is an $S$-unit exactly when it has a unique expression $s2^a3^b5^c$ with
$s=\pm1$ and $a,b,c$ integers.

Source: J. S. Milne, [*Algebraic Number Theory*](https://www.jmilne.org/math/CourseNotes/ANT.pdf), version 3.08, p. 90, example following Theorem 5.11, identifies this rational $S$-unit group with the signed products. Uniqueness of these coordinates is derived here. -/
public theorem rational_s_units_two_three_five (x : ℚˣ) :
    let S : Set (HeightOneSpectrum ℤ) := {v | Rat.HeightOneSpectrum.natGenerator v ∈
      ({2,3,5} : Finset ℕ)}
    x ∈ S.unit ℚ ↔ ∃! t : Bool × ℤ × ℤ × ℤ, (x:ℚ) =
      (if t.1 then -1 else 1) * 2 ^ t.2.1 * 3 ^ t.2.2.1 * 5 ^ t.2.2.2 := by
  classical
  intro S
  let E := Rat.HeightOneSpectrum.primesEquiv (R := ℤ)
  have outside : x ∈ S.unit ℚ ↔ ∀ p : ℕ, p.Prime → p≠2 → p≠3 → p≠5 → padicValRat p x=0 := by
    change (∀ v : HeightOneSpectrum ℤ, v ∉ S → v.valuation ℚ (x:ℚ) = 1) ↔ _
    have one (v : HeightOneSpectrum ℤ) : v.valuation ℚ (x:ℚ)=1 ↔ padicValRat (E v).1 x=0 := by
      let : Fact (E v).1.Prime := ⟨(E v).2⟩
      exact (Valuation.isEquiv_iff_val_eq_one.mp
        (Rat.HeightOneSpectrum.valuation_equiv_padicValuation v)).trans (padicOne x.ne_zero _)
    constructor
    · intro H p hp n2 n3 n5; let v := E.symm ⟨p,hp⟩
      have he : (E v).1=p := congrArg Subtype.val (E.apply_symm_apply _)
      rw [←he]; apply (one v).mp; apply H; change (E v).1 ∉ ({2,3,5}:Finset ℕ); simp [he,n2,n3,n5]
    · intro H v hv; apply (one v).mpr; apply H _ (E v).2 <;>
        (intro e; apply hv; change (E v).1 ∈ ({2,3,5}:Finset ℕ); simp [e])
  rw [outside]
  let a := padicValRat 2 x; let b := padicValRat 3 x; let c := padicValRat 5 x
  let t := term false a b c
  have ht : t ≠ 0 := nonzeroTerm false a b c
  have proj (s : Bool) (i j k : ℤ) (e : (x:ℚ)=term s i j k) : i=a ∧ j=b ∧ k=c := by
    let : Fact (Nat.Prime 5) := ⟨by decide⟩
    dsimp [a,b,c]; rw [e]; simp [valTerm]
  constructor
  · intro H
    have W (p : ℕ) (hp : p.Prime) : padicValRat p ((x:ℚ)/t)=0 := by
      let : Fact p.Prime := ⟨hp⟩; rw [padicValRat.div x.ne_zero ht,valTerm]
      by_cases h₂ : p=2
      · subst p; simp [a]
      by_cases h₃ : p=3
      · subst p; simp [b]
      by_cases h₅ : p=5
      · subst p; simp [c]
      simp [h₂,h₃,h₅,H _ hp h₂ h₃ h₅]
    have sign := globalSign (div_ne_zero x.ne_zero ht) W
    have choice : ∃ s : Bool, (x:ℚ)=term s a b c := by
      rcases sign with pos|neg
      · exact ⟨false,(div_eq_iff ht).mp pos |>.trans (one_mul t)⟩
      · refine ⟨true,?_⟩; rw [(div_eq_iff ht).mp neg]; simp [t,term]
    obtain ⟨s,hs⟩ := choice; refine ⟨⟨s,a,b,c⟩,hs,?_⟩
    rintro ⟨s',i,j,k⟩ he
    change (x:ℚ)=term s' i j k at he
    obtain ⟨rfl,rfl,rfl⟩ := proj s' i j k he
    have eqs := he.symm.trans hs
    cases s <;> cases s' <;> try rfl
    all_goals exfalso; apply ht; dsimp [t,term]; simp only [term,Bool.false_eq_true,
      ↓reduceIte,one_mul,neg_mul] at eqs; linarith
  · rintro ⟨⟨s,i,j,k⟩,he,_⟩ p hp n2 n3 n5
    let : Fact p.Prime := ⟨hp⟩; change (x:ℚ)=term s i j k at he
    rw [he,valTerm]; simp [n2,n3,n5]

end Rat
