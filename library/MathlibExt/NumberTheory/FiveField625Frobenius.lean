/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.Finite.Extension
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Factorization
import Mathlib.Tactic

/-!
# Frobenius factors of the polynomial of the field with 625 elements

## References

* J. S. Milne, *Fields and Galois Theory*, Chapter 4, p. 54.
-/

open Polynomial Module Set
namespace FiniteField
private abbrev k := ZMod 5
private instance ff6fInst1 : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
private abbrev L := GaloisField 5 4
private noncomputable abbrev f (n : ℕ) : k[X] := X^(5^n)-X
private noncomputable abbrev polys (d : ℕ) := {g : k[X] // g.Monic ∧ Irreducible g ∧ g.natDegree=d}
private noncomputable abbrev elems (d : ℕ) := {x : L // (minpoly k x).natDegree=d}
private lemma factor {g : k[X]} (hi : Irreducible g) (n : ℕ) : g∣f n ↔ g.natDegree∣n := by
  simpa [f,Nat.card_eq_fintype_card] using
    (hi.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X (n := n)).symm
private lemma spl : ((f 4).map (algebraMap k L)).Splits := SplittingField.splits _
private lemma cardFix (n : ℕ) (hn : n = 1 ∨ n = 2 ∨ n = 4) :
    Nat.card {x : L // x^(5^n)=x}=5^n := by
  classical
  have nn : n≠0 := by rcases hn with rfl|rfl|rfl <;> decide
  have dvd : n∣4 := by rcases hn with rfl|rfl|rfl <;> decide
  have h := spl.of_dvd (map_ne_zero (X_pow_sub_X_ne_zero (by decide : 1<5^4)))
    (map_dvd (algebraMap k L) (dvd_pow_pow_sub_self_of_dvd (r := (X : k[X])) (p := 5) dvd))
  have nz : f n≠0 := X_pow_sub_X_ne_zero (Nat.one_lt_pow nn (by decide))
  have sq := galois_poly_separable (K := k) 5 (5^n) (dvd_pow_self 5 nn)
  have eq : (f n).rootSet L={x : L | x^(5^n)=x} := by
    ext x; simp [mem_rootSet_of_ne nz,f,sub_eq_zero]
  change Nat.card ↥({x : L | x^(5^n)=x})=_
  rw [←eq,Nat.card_eq_fintype_card,card_rootSet_eq_natDegree sq h]
  exact natDegree_X_pow_sub_X (Nat.one_lt_pow nn (by decide))
private lemma crit (x : L) (n : ℕ) : x^(5^n)=x ↔ (minpoly k x).natDegree∣n := by
  rw [←factor (minpoly.irreducible (IsIntegral.of_finite k x)),minpoly.dvd_iff]
  simp [f,sub_eq_zero]
private lemma count (d : ℕ) (hd : d ∣ 4) : Nat.card (elems d)=Nat.card (polys d)*d := by
  classical
  let g := fun x : elems d => (⟨minpoly k x.val,minpoly.monic (IsIntegral.of_finite _ _),
    minpoly.irreducible (IsIntegral.of_finite _ _),x.2⟩ : polys d)
  have c (b : polys d) : Nat.card {x // g x=b}=d := by
    let e : {x // g x=b} ≃ (b.val.rootSet L) := {
      toFun := fun x => ⟨x.1.1,by
        apply (mem_rootSet_of_ne b.2.2.1.ne_zero).mpr
        have h : minpoly k x.1.1=b.val := congrArg Subtype.val x.2; rw [←h]; exact minpoly.aeval ..⟩
      invFun := fun x => ⟨⟨x.1,by
        rw [←minpoly.eq_of_irreducible_of_monic b.2.2.1
          ((mem_rootSet_of_ne b.2.2.1.ne_zero).mp x.2) b.2.1]; exact b.2.2.2⟩,
        Subtype.ext (minpoly.eq_of_irreducible_of_monic b.2.2.1
          ((mem_rootSet_of_ne b.2.2.1.ne_zero).mp x.2) b.2.1).symm⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
    have dv := (factor b.2.2.1 4).mpr (b.2.2.2.symm ▸ hd)
    have sp := spl.of_dvd (map_ne_zero (X_pow_sub_X_ne_zero (by decide : 1<5^4))) (map_dvd _ dv)
    rw [Nat.card_congr e,Nat.card_eq_fintype_card,card_rootSet_eq_natDegree
      ((galois_poly_separable 5 _ (by decide : 5∣5^4)).of_dvd dv) sp,b.2.2.2]
  have onto : Function.Surjective g := fun b => by
    by_contra! empty
    have : IsEmpty {x // g x=b} := ⟨fun x => empty _ x.2⟩
    have eq := c b; simp only [Nat.card_of_isEmpty] at eq
    exact (by decide : ¬0∣4) (eq ▸ hd)
  let := Fintype.ofFinite (elems d); let := Fintype.ofSurjective g onto
  rw [←Nat.card_congr (Equiv.sigmaFiberEquiv g),Nat.card_eq_fintype_card,Fintype.card_sigma]
  simp_rw [←Nat.card_eq_fintype_card,c]; simp

/-- **The Frobenius factor inventory over the field of five elements.**
The irreducible factors of $X^{625}-X$ occur once, in degrees one, two, and four. The
fourth-degree elements form 150 Frobenius orbits, each of size four.

Source: J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf),
v5.10, Chapter 4, after Remark 4.25, p. 54. The counts are derived from this worked
factorization example and its preceding finite-field criterion. -/
public theorem five_field_625_frobenius_factor_inventory :
    letI : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    let E := GaloisField 5 4
    let C := fun d => Nat.card {g : (ZMod 5)[X] // g.Monic ∧ Irreducible g ∧ g.natDegree=d}
    let k := ZMod 5
    let F := (X^625-X : k[X])
    F.Separable ∧ (∀ g : k[X], Irreducible g → (g∣F ↔ g.natDegree∣4)) ∧
      C 1=5 ∧ C 2=10 ∧ C 4=150 ∧ Nat.card {x : E // (minpoly k x).natDegree=4}=600 ∧
      (∀ x : E, x^25=x ↔ (minpoly k x).natDegree∣2) ∧
      ∀ x y : E, minpoly k x=minpoly k y ↔ ∃ i : Fin 4, y=x^(5^i.val) := by
  classical
  intro E C K F
  let := Fintype.ofFinite L
  have all (x : L) : (minpoly k x).natDegree∣4 := (crit x 4).mp (by
    have card : Fintype.card L=5^4 := by
      rw [←Nat.card_eq_fintype_card]; exact GaloisField.card 5 4 (by decide)
    rw [←card]; exact FiniteField.pow_card x)
  have union (n : ℕ) (d : ℕ) (hn : n=2 ∨ n=4) (hd : n=2*d) :
      Nat.card {x : L // x^(5^n)=x}=Nat.card {x : L // x^(5^d)=x}+Nat.card (elems n) := by
    let A := {x : L | x^(5^d)=x}; let B := {x : L | (minpoly k x).natDegree=n}
    have eq : {x : L | x^(5^n)=x}=A∪B := by
      ext x; change x^(5^n)=x ↔ x^(5^d)=x ∨ (minpoly k x).natDegree=n
      rw [crit,crit]; have D := all x
      have vals : (minpoly k x).natDegree ∈ (Nat.divisors 4) := Nat.mem_divisors.mpr ⟨D,by decide⟩
      have vb : Nat.divisors 4={1,2,4} := by decide
      rw [vb] at vals; simp only [Finset.mem_insert,Finset.mem_singleton] at vals
      rcases hn with rfl|rfl <;> rcases vals with h|h|h <;> rw [h] <;> omega
    have dis : Disjoint A B := Set.disjoint_left.mpr (by
      intro x a b; have h := (crit x d).mp a; change _=n at b
      rw [b] at h; rcases hn with rfl|rfl <;> omega)
    change Nat.card ↥({x : L | x^(5^n)=x})=_
    rw [eq,Nat.card_coe_set_eq,Set.ncard_union_eq dis]
    rw [←Nat.card_coe_set_eq,←Nat.card_coe_set_eq]; rfl
  have c1 : Nat.card (elems 1)=5 := by
    have eq : {x : L | (minpoly k x).natDegree=1}={x : L | x^5=x} := by
      ext x; simpa using (crit x 1).symm
    change Nat.card ↥({x : L | (minpoly k x).natDegree=1})=_; rw [eq]; exact cardFix 1 (by simp)
  have U := union 2 1 (by simp) rfl; have V := union 4 2 (by simp) rfl
  rw [cardFix 2 (by simp),cardFix 1 (by simp)] at U
  rw [cardFix 4 (by simp),cardFix 2 (by simp)] at V
  have H := count 1 (by decide); have J := count 2 (by decide); have Q := count 4 (by decide)
  change Nat.card (elems 2)=Nat.card (polys 2)*2 at J
  change Nat.card (elems 4)=Nat.card (polys 4)*4 at Q
  change Nat.card (elems 1)=Nat.card (polys 1)*1 at H
  change (f 4).Separable ∧ _ ∧ Nat.card (polys 1)=5 ∧ Nat.card (polys 2)=10 ∧
    Nat.card (polys 4)=150 ∧
    Nat.card (elems 4)=600 ∧ _
  refine ⟨galois_poly_separable 5 _ (by decide : 5∣625),fun g h => factor h 4,
    by omega,by omega,by omega,by omega,fun x => crit x 2,?_⟩
  intro x y; constructor
  · intro eq; obtain ⟨σ,hσ⟩ := (Normal.minpoly_eq_iff_mem_orbit (F := k) L).mp eq.symm
    obtain ⟨n,hn⟩ := (bijective_frobeniusAlgEquivOfAlgebraic_pow k L).surjective σ
    refine ⟨⟨n.val,by simpa [GaloisField.finrank 5 (by decide : 4≠0)] using n.isLt⟩,?_⟩
    simpa [←hn,AlgEquiv.coe_pow,coe_frobeniusAlgEquivOfAlgebraic_iterate] using
      (show σ x=y from hσ).symm
  · rintro ⟨n,rfl⟩; let σ := frobeniusAlgEquivOfAlgebraic k L ^ n.val
    have e : σ x=x^(5^n.val) := by
      simp [σ,AlgEquiv.coe_pow,coe_frobeniusAlgEquivOfAlgebraic_iterate]
    rw [←e,minpoly.algEquiv_eq]

end FiniteField
