/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Projectivization.Cardinality
public import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Tactic

/-!
# The number of points of the projective Hermitian curve

## References

* J. S. Milne, *Elliptic Curves*, second edition, Chapter IV, Lemma 11.3(b).
-/

namespace Projectivization
open scoped LinearAlgebra.Projectivization
open Finset

private def form {L : Type*} [Field L] (n : ℕ) (v : Fin 3 → L) := v 0 ^ n + v 1 ^ n + v 2 ^ n
private lemma form_smul {L : Type*} [Field L] (n : ℕ) (v : Fin 3 → L) (c : L) :
    form n (c • v) = c ^ n * form n v := by simp [form,mul_pow,mul_add]
private abbrev Cpts (L : Type*) [Field L] (n : ℕ) := {P : ℙ L (Fin 3 → L) // form n P.rep=0}
private abbrev chart (L : Type*) [Field L] (n : ℕ) :=
  (Σ t : L, {s : L // 1+t^n+s^n=0}) ⊕ {s : L // 1+s^n=0}
private def vec {L : Type*} [Field L] {n : ℕ} : chart L n → Fin 3 → L
  | .inl ⟨t,s⟩ => ![1,t,s.val]
  | .inr s => ![0,1,s.val]
private lemma vec_ne {L : Type*} [Field L] {n : ℕ} (u : chart L n) : vec u ≠ 0 := by
  cases u with
  | inl u => intro h; exact one_ne_zero (congrFun h 0)
  | inr u => intro h; exact one_ne_zero (congrFun h 1)
private noncomputable def chartMap {L : Type*} [Field L] (n : ℕ) (hn : n ≠ 0) (u : chart L n) :
    Cpts L n := by
  refine ⟨mk L (vec u) (vec_ne u),?_⟩
  obtain ⟨c,hc⟩ := exists_smul_eq_mk_rep (K := L) (vec u) (vec_ne u)
  rw [←hc]; change form n ((c:L) • vec u) = 0; rw [form_smul]
  suffices H : form n (vec u)=0 by rw [H,mul_zero]
  cases u with
  | inl u => simpa [form,vec] using u.2.2
  | inr u => simpa [form,vec,hn] using u.2

private lemma chart_bij {L : Type*} [Field L] (n : ℕ) (hn : n ≠ 0) :
    Function.Bijective (chartMap (L := L) n hn) := by
  constructor
  · intro u v h
    have H := congrArg Subtype.val h
    obtain ⟨c,hc⟩ := (mk_eq_mk_iff L _ _ _ _).mp H
    change (c:L) • vec v = vec u at hc
    have e (j : Fin 3) := congrFun hc j
    cases u with
    | inl u =>
      cases v with
      | inl v =>
        have h1 : (c:L)=1 := by simpa [vec] using e 0
        have ht : v.1=u.1 := by simpa [h1,vec] using e 1
        have hs : v.2.val=u.2.val := by simpa [h1,vec] using e 2
        rcases u with ⟨a,⟨b,hb⟩⟩; rcases v with ⟨d,⟨f,hf⟩⟩; dsimp at ht hs; subst_vars; rfl
      | inr v => have H := e 0; simp [vec] at H
    | inr u =>
      cases v with
      | inl v => have H := e 0; simp [vec] at H
      | inr v =>
        have h1 : (c:L)=1 := by simpa [vec] using e 1
        exact congrArg Sum.inr (Subtype.ext (by simpa [h1,vec] using (e 2).symm))
  · rintro ⟨P,hP⟩; let v := P.rep
    have H : v 0^n+v 1^n+v 2^n=0 := hP
    have liftPt (u : chart L n) (a : Lˣ) (ha : (a:L) • vec u = v) :
        chartMap n hn u = ⟨P,hP⟩ := by
      apply Subtype.ext; change mk L _ _ = P; rw [←mk_rep P,eq_comm]
      exact (mk_eq_mk_iff L _ _ _ _).mpr ⟨a,ha⟩
    by_cases hx : v 0 = 0
    · have hy : v 1 ≠ 0 := by
        intro hy; have hZ : v 2 = 0 := by simpa [hx,hy,hn] using H
        exact P.rep_ne_zero (by funext j; fin_cases j <;> assumption)
      have hz : 1+(v 2 / v 1)^n=0 := by
        rw [div_pow]; field_simp [hy]; simpa [hx,hn,add_comm] using H
      refine ⟨.inr ⟨_,hz⟩,liftPt _ (Units.mk0 _ hy) ?_⟩
      funext j; fin_cases j <;> simp [vec,hx]; field_simp [hy]
    · have e : 1+(v 1/v 0)^n+(v 2/v 0)^n=0 := by
        rw [div_pow,div_pow]; field_simp [hx]; linear_combination H
      refine ⟨.inl ⟨_,⟨_,e⟩⟩,liftPt _ (Units.mk0 _ hx) ?_⟩
      funext j; fin_cases j <;> simp [vec] <;> field_simp [hx]

open Classical in
private lemma fibers {K L : Type*} [Field K] [Field L] [Algebra K L] [Fintype K] [Fintype L]
    (q : ℕ) (hk : Fintype.card K = q) (hl : Fintype.card L = q ^ 2) (a : K) :
    Nat.card {s : L // Algebra.norm K s=a} = if a=0 then 1 else q+1 := by
  classical
  have hq : 1<q := hk ▸ Fintype.one_lt_card
  split_ifs with ha
  · subst a; simp [Algebra.norm_eq_zero_iff]
  · let N := Units.map (Algebra.norm K (S := L))
    let v := Units.mk0 a ha
    have sur : Function.Surjective N := FiniteField.unitsMap_norm_surjective K L
    let e : {s : L // Algebra.norm K s=a} ≃ (N ⁻¹' {v}) := {
      toFun := fun s => ⟨Units.mk0 s (fun h => ha (by simpa [h] using s.2.symm)),Units.ext s.2⟩
      invFun := fun t => ⟨t.val.val,congrArg Units.val (show N t.val=v from t.2)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => Subtype.ext (Units.ext rfl) }
    rw [Nat.card_congr (e.trans (MonoidHom.fiberEquivKerOfSurjective sur v))]
    have H := Subgroup.card_ker_mul_card_of_surjective sur
    rw [Nat.card_units,Nat.card_units,Nat.card_eq_fintype_card (α := K),
      Nat.card_eq_fintype_card (α := L),hk,hl] at H
    apply Nat.eq_of_mul_eq_mul_right (by omega : 0 < q-1)
    rw [H]; have hq' : q-1+1=q := by omega
    have hs : 1 ≤ q^2 := by nlinarith
    nlinarith [congrArg (q*·) hq',Nat.sub_add_cancel hs]

/-- **Projective point count of the Hermitian curve over a quadratic finite field.**
Let $K$ be a finite field of order $q$ and $L$ its degree-two extension, of order $q^2$.
The projective plane curve $X^{q+1}+Y^{q+1}+Z^{q+1}=0$ has $q^3+1$ points over $L$.
Here a point is a projective class of nonzero triples over $L$, not an affine solution or
a nonzero triple counted separately for each scalar multiple.

Source: J. S. Milne, [*Elliptic Curves*, second edition](https://www.jmilne.org/math/Books/EC2.pdf), 2021, Chapter IV, Lemma 11.3(b), p. 172. -/
public theorem hermitian_projective_curve_point_count (K L : Type*) [Field K] [Field L]
    [Fintype K] [Fintype L] [Algebra K L] (q : ℕ) (hk : Fintype.card K = q)
    (hl : Fintype.card L = q ^ 2) :
    Nat.card {P : ℙ L (Fin 3 → L) // P.rep 0 ^ (q+1) + P.rep 1 ^ (q+1) + P.rep 2 ^ (q+1) = 0} =
      q ^ 3 + 1 := by
  classical
  have hq : 1<q := hk ▸ Fintype.one_lt_card
  have hsub : q-1+1=q := by omega
  have div : (q^2-1)/(q-1)=q+1 := by
    have hs : 1 ≤ q^2 := by nlinarith
    have e : q^2-1 = (q+1)*(q-1) := by nlinarith [congrArg (q*·) hsub,Nat.sub_add_cancel hs]
    rw [e,Nat.mul_div_cancel _ (by omega)]
  let N := Algebra.norm K (S := L)
  have powN (x : L) : x^(q+1)=algebraMap K L (N x) := by
    rw [FiniteField.algebraMap_norm_eq_pow,Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card,hl,hk,div]
  have hchart := Nat.card_congr (Equiv.ofBijective _ (chart_bij (L := L) (q+1) (by omega)))
  change Nat.card (Cpts L (q+1)) = _; rw [←hchart,Nat.card_sum,Nat.card_sigma]
  have one (z : L) : 1+z^(q+1)=0 ↔ N z= -1 := by
    rw [powN]; constructor
    · intro h; apply (algebraMap K L).injective; rw [map_neg,map_one]; linear_combination h
    · rintro e; simp [e]
  have two (t s : L) : 1+t^(q+1)+s^(q+1)=0 ↔ N s= -1-N t := by
    rw [powN,powN]; constructor
    · intro h; apply (algebraMap K L).injective; rw [map_sub,map_neg,map_one]; linear_combination h
    · rintro e; rw [e,map_sub,map_neg,map_one]; ring
  have lone : Nat.card {s : L // 1+s^(q+1)=0}=q+1 := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight one),fibers q hk hl]; simp
  have cf (t : L) : Nat.card {s : L // 1+t^(q+1)+s^(q+1)=0} =
      if N t= -1 then 1 else q+1 := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight (two t)),fibers q hk hl]
    rw [sub_eq_zero,eq_comm (a := (-1 : K)) (b := N t)]
  rw [lone]; simp_rw [cf]
  have good : (univ.filter (fun t : L => N t= -1)).card=q+1 := by
    rw [←Fintype.card_subtype,←Nat.card_eq_fintype_card,fibers q hk hl]; simp
  have H : (univ.filter (fun t : L => ¬N t= -1)).card = q^2-(q+1) := by
    rw [Finset.filter_not,Finset.card_sdiff_of_subset (Finset.filter_subset ..),good,card_univ,hl]
  rw [Finset.sum_ite]; simp [good,H]
  have he : q^2-(q+1)+(q+1)=q^2 := by apply Nat.sub_add_cancel; nlinarith
  nlinarith [congrArg (q*·) he]

end Projectivization
