/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.FieldTheory.SplittingField.IsSplittingField
public import Mathlib.FieldTheory.LinearDisjoint
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.Algebra.Field.ZMod
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.FieldTheory.KummerExtension
import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Tactic

/-!
# The Galois action on the fifth roots of two

## References

* J. S. Milne, *Fields and Galois Theory*, v5.10, Example 3.23.
-/

namespace IntermediateField
open Polynomial Module
open scoped IntermediateField

private lemma irrfive : Irreducible (X^5-2 : ℚ[X]) := by
  let f : ℤ[X] := X^5-2
  let I : Ideal ℤ := Ideal.span {2}
  have hm : f.Monic := by dsimp [f]; monicity!
  have d : f.natDegree=5 := by dsimp [f]; compute_degree!
  have he : f.IsEisensteinAt I := by
    refine ⟨?_,?_,?_⟩
    · rw [hm.leadingCoeff,Ideal.mem_span_singleton]; decide
    · intro i hi; rw [d] at hi; rw [Ideal.mem_span_singleton]; interval_cases i <;>
        norm_num [f,coeff_X_pow]
    · rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton]; norm_num [f]
  have H := (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hm.isPrimitive).mp
    (he.irreducible ((Ideal.span_singleton_prime (by decide : (2:ℤ)≠0)).mpr
      (Nat.prime_iff_prime_int.mp Nat.prime_two)) hm.isPrimitive (by omega))
  simpa [f] using H

/-- **The affine Galois action on the five fifth roots of two.**
Let $\alpha^5=2$ and let $\zeta$ be a primitive fifth root of unity in $\mathbb C$.
Then $E=\mathbb Q(\zeta,\alpha)$ is a splitting field of $X^5-2$ over $\mathbb Q$, of degree
twenty. There is a bijection $e$ from the automorphisms of $E/\mathbb Q$ to the pairs $(u,v)$
with $u\in\mathbb F_5^\times$ and $v\in\mathbb F_5$ such that every automorphism $\sigma$ with
$e(\sigma)=(u,v)$ sends $\zeta^j\alpha$ to $\zeta^{uj+v}\alpha$ for every $j\in\mathbb F_5$
(exponents read as representatives in $\{0,\dots,4\}$).

Source: J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf), version 5.10, Example 3.23, p. 43, gives the degree, group order and actions of two generators. The affine-coordinate bijection is derived here. -/
public theorem fifth_radical_two_affine_root_action {ζ α : ℂ} (hz : IsPrimitiveRoot ζ 5)
    (ha : α ^ 5 = 2) :
    let E := ℚ⟮ζ,α⟯
    let z : E := ⟨ζ,subset_adjoin ℚ _ (by simp)⟩
    let x : E := ⟨α,subset_adjoin ℚ _ (by simp)⟩
    let root := fun j : ZMod 5 => z^j.val*x
    (X^5-2 : ℚ[X]).IsSplittingField ℚ E ∧ finrank ℚ E=20 ∧
      ∃ e : (E ≃ₐ[ℚ] E) ≃ (ZMod 5)ˣ × ZMod 5, ∀ σ j,
        σ (root j) = root ((e σ).1.val*j+(e σ).2) := by
  classical
  intro E z x root
  let A := ℚ⟮α⟯; let Z := ℚ⟮ζ⟯
  let f : ℚ[X] := X^5-2
  have hm : f.Monic := by dsimp [f]; monicity!
  have hr : aeval α f=0 := by simp [f,map_ofNat,ha]
  have hi : IsIntegral ℚ α := ⟨f,hm,hr⟩
  let := adjoin.finiteDimensional hi
  let := hz.intermediateField_adjoin_isCyclotomicExtension ℚ
  have da : finrank ℚ A=5 := by
    rw [adjoin.finrank hi,←minpoly.eq_of_irreducible_of_monic irrfive hr hm]
    compute_degree!
  have dz : finrank ℚ Z=4 := (IsCyclotomicExtension.Rat.finrank 5 Z).trans (by decide)
  have sup : Z ⊔ A=E := by dsimp [Z,A,E]; rw [←adjoin_union]; rfl
  have dim : finrank ℚ E=20 := by
    have D := LinearDisjoint.of_finrank_coprime (A := Z) (L := A) (by rw [da,dz]; decide)
    rw [←sup,D.finrank_sup,dz,da]
  have hα : x^5=2 := Subtype.ext ha
  have nz : x≠0 := by intro e; rw [e] at hα; norm_num at hα
  have zn : IsPrimitiveRoot z 5 :=
    IsPrimitiveRoot.of_map_of_injective (f := E.val) hz E.val.injective
  have split : f.IsSplittingField ℚ E := by
    apply IntermediateField.isSplittingField_iff.mpr
    refine ⟨by simpa [f,map_ofNat] using X_pow_sub_C_splits_of_isPrimitiveRoot zn hα,?_⟩
    have mem (t : ℂ) (ht : t^5=2) : t ∈ adjoin ℚ (f.rootSet ℂ) := subset_adjoin ℚ _
      (hm.mem_rootSet.mpr (by simp [f,map_ofNat,ht]))
    have an : α≠0 := by intro e; rw [e] at ha; norm_num at ha
    apply le_antisymm
    · apply adjoin_le_iff.mpr; intro t ht; rcases ht with hEq|ht
      · rw [hEq]; rw [show ζ=(ζ*α)/α by field_simp]; exact (adjoin ℚ (f.rootSet ℂ)).div_mem
          (mem _ (by rw [mul_pow,hz.pow_eq_one,ha,one_mul])) (mem _ ha)
      · obtain rfl := Set.mem_singleton_iff.mp ht; exact mem _ ha
    · apply adjoin_le_iff.mpr
      apply (IntermediateField.splits_iff_mem (F := E) (IsAlgClosed.splits _)).mp
      simpa [f,map_ofNat] using X_pow_sub_C_splits_of_isPrimitiveRoot zn hα
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let : FiniteDimensional ℚ E := FiniteDimensional.of_finrank_pos (by omega)
  let := split
  let _ : IsGalois ℚ E := IsGalois.of_separable_splitting_field (p := f) irrfive.separable
  have card : Nat.card (E ≃ₐ[ℚ] E)=20 := (IsGalois.card_aut_eq_finrank ℚ E).trans dim
  have ex (u : E) (hu : u^5=1) : ∃ j : ZMod 5, z^j.val=u := by
    obtain ⟨i,hi,e⟩ := zn.eq_pow_of_pow_eq_one hu; exact ⟨i,by rwa [ZMod.val_natCast_of_lt hi]⟩
  have coords (σ : E ≃ₐ[ℚ] E) : ∃ u : (ZMod 5)ˣ, ∃ v : ZMod 5,
      σ z=z^(u.val.val) ∧ σ x=z^v.val*x := by
    obtain ⟨k,hk⟩ := ex (σ z) (by rw [←map_pow,zn.pow_eq_one,map_one])
    have nk : k≠0 := by
      intro e; rw [e] at hk; simp at hk
      exact zn.ne_one (by decide) (σ.injective (by simpa using hk.symm))
    obtain ⟨v,hv⟩ := ex (σ x/x) (by rw [div_pow,←map_pow,hα,map_ofNat]; norm_num)
    exact ⟨Units.mk0 k nk,v,hk.symm,((eq_div_iff nz).mp hv).symm⟩
  choose u v hzσ hxσ using coords
  let F := fun σ => (u σ,v σ)
  have inj : Function.Injective F := by
    intro σ τ e
    have eu : u σ=u τ := congrArg Prod.fst e; have ev : v σ=v τ := congrArg Prod.snd e
    apply AlgEquiv.coe_toAlgHom_injective; apply adjoin_algHom_ext ℚ
    intro t ht; rcases ht with rfl|ht
    · change σ z=τ z; rw [hzσ,hzσ,eu]
    · obtain rfl := Set.mem_singleton_iff.mp ht; change σ x=τ x; rw [hxσ,hxσ,ev]
  have size : Nat.card ((ZMod 5)ˣ × ZMod 5)=20 := by
    simpa using (show Nat.totient 5 * 5 = 20 by decide)
  let e := Equiv.ofBijective F
    ((Nat.bijective_iff_injective_and_card F).mpr ⟨inj,card.trans size.symm⟩)
  refine ⟨split,dim,e,?_⟩; intro σ j
  change σ (z^j.val*x)=z^(((u σ).val*j+v σ).val)*x
  rw [map_mul,map_pow,hzσ,hxσ,←pow_mul,←mul_assoc,←pow_add]
  have red (m : ℕ) : z^(m%5)=z^m := by rw [zn.eq_orderOf,pow_mod_orderOf]
  rw [ZMod.val_add,ZMod.val_mul,Nat.mod_add_mod,red]

end IntermediateField
