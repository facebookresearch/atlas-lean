/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.NumberField.Cyclotomic.Galois
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
import Mathlib.Tactic

namespace MetaMathlibExt
open NumberField Ideal IntermediateField Module IsGalois
noncomputable section

private instance conradPrimeThirtyOne : Fact (Nat.Prime 31) := ⟨by decide⟩

private lemma no_pair {R : Type*} [CommRing R] (h : R →+* (Fin 6 → ZMod 2))
    (surj : Function.Surjective h) (a b : R) : Algebra.adjoin ℤ {a,b} ≠ ⊤ := by
  classical
  intro gen
  let v (i : Fin 6) := (h a i, h b i)
  have inject : Function.Injective v := by
    intro i j eq
    let e (i : Fin 6) := ((Pi.evalRingHom (fun _ : Fin 6 ↦ ZMod 2) i).comp h).toIntAlgHom
    have same : e i = e j := AlgHom.ext_of_adjoin_eq_top gen (by
      rintro x (rfl | hx)
      · exact congrArg Prod.fst eq
      · obtain rfl := Set.mem_singleton_iff.mp hx; exact congrArg Prod.snd eq)
    obtain ⟨t, ht⟩ := surj (Pi.single i 1)
    by_contra ne
    have e' : h t i = h t j := DFunLike.congr_fun same t
    simp [ht, Pi.single_eq_of_ne (Ne.symm ne)] at e'
  have bad := Fintype.card_le_of_injective v inject
  norm_num at bad

private instance conradSexticPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

private lemma two_order : orderOf (ZMod.unitOfCoprime 2 (by decide : Nat.Coprime 2 31)) = 5 := by
  apply orderOf_eq_prime (by decide) (by decide)

private lemma split_fiber (L : Type*) [Field L] [NumberField L] [IsGalois ℚ L]
    (I : Ideal ℤ) (hI : I = span {(2:ℤ)})
    (e : I.ramificationIdxIn (𝓞 L) = 1) (f : I.inertiaDegIn (𝓞 L) = 1)
    (g : (I.primesOver (𝓞 L)).ncard = 6) :
    Nonempty (((𝓞 L) ⧸ span {(2:𝓞 L)}) ≃+* (Fin 6 → ZMod 2)) := by
  classical
  subst I
  let I : Ideal ℤ := span {(2:ℤ)}
  have hmax : I.IsMaximal := Int.ideal_span_isMaximal_of_prime 2
  let T : Type _ := I.primesOver (𝓞 L)
  let J (q : T) := q.val
  have mx (q : T) : (J q).IsMaximal := by
    exact Ideal.IsMaximal.of_liesOver_isMaximal q.val I
  have co (i j : T) (h : i ≠ j) : IsCoprime (J i) (J j) :=
    Ideal.isCoprime_of_isMaximal (fun eq ↦ h (Subtype.ext eq))
  have he (q : T) : (J q).ramificationIdx ℤ=1 :=
    (ramificationIdxIn_eq_ramificationIdx I q.val Gal(L/ℚ)).symm.trans e
  have hf (q : T) : (J q).inertiaDeg ℤ=1 :=
    (inertiaDegIn_eq_inertiaDeg I q.val Gal(L/ℚ)).symm.trans f
  have fac := Ideal.map_algebraMap_eq_finsetProd_pow (R:=𝓞 L) (p:=I) (by simp [I])
  rw [←Finset.prod_set_coe] at fac
  have same : span {(2:𝓞 L)} = ⨅ q : T, J q := by
    have E : span {(2:𝓞 L)} = ∏ q : T, J q := by
      simpa [I, Ideal.map_span, Set.image_singleton, J, he] using fac
    rw [E, Ideal.prod_eq_iInf_of_pairwise_isCoprime (fun i _ j _ h ↦ co i j h)]
    simp
  let crt := (Ideal.quotEquivOfEq same).trans (quotientInfRingEquivPiQuotient J co)
  have size (q : T) : Nat.card ((𝓞 L) ⧸ J q)=2 := by
    have h := Ideal.cardQuot_pow_inertiaDeg I q.val
    rw [show q.val.inertiaDeg ℤ=1 from hf q,pow_one] at h
    exact h.symm.trans (Nat.card_congr (Int.quotientSpanNatEquivZMod 2).toEquiv |>.trans
      (Nat.card_zmod _))
  let eqv (q : T) : ((𝓞 L) ⧸ J q) ≃+* ZMod 2 := by
    letI := Fintype.ofFinite ((𝓞 L) ⧸ J q)
    have sz := (Nat.card_eq_fintype_card).symm.trans (size q)
    exact (ZMod.ringEquivOfPrime _ Nat.prime_two sz).symm
  let bij : T ≃ Fin 6 := Fintype.equivFinOfCardEq ((Nat.card_eq_fintype_card).symm.trans g)
  exact ⟨(crt.trans (RingEquiv.piCongrRight eqv)).trans
    (RingEquiv.piCongrLeft (fun _ : Fin 6 ↦ ZMod 2) bij)⟩

/-- **The sextic subfield of the conductor-31 cyclotomic field needs at least three generators.**
Six distinct maps from its ring of integers to the field with two elements cannot be
separated by the values of only two algebra generators.

Source: posed as an exercise in Brian Conrad, Stanford Math 248A, Homework 5, Exercise 2(iii),
p. 1, <https://math.stanford.edu/~conrad/248APage/homework/hmwk5.pdf#page=1>. -/
public theorem conductor_thirty_one_sextic_two_generators (K : Type*) [Field K] [NumberField K]
    [IsCyclotomicExtension {31} ℚ K] :
    let σ := (IsCyclotomicExtension.Rat.galEquivZMod 31 K).symm (ZMod.unitOfCoprime 2 (by decide))
    let L := fixedField (Subgroup.zpowers σ)
    finrank ℚ L = 6 ∧ (∀ M : IntermediateField ℚ K, finrank ℚ M = 6 → M = L) ∧
    ((span {(2:ℤ)}).primesOver (𝓞 L)).ncard = 6 ∧
    Nonempty (((𝓞 L) ⧸ span {(2:𝓞 L)}) ≃+* (Fin 6 → ZMod 2)) ∧
    ∀ a b : 𝓞 L, Algebra.adjoin ℤ {a,b} ≠ ⊤ := by
  classical
  intro σ L
  let γ := IsCyclotomicExtension.Rat.galEquivZMod 31 K
  have cyc : IsCyclic Gal(K/ℚ) := isCyclic_of_surjective γ.symm γ.symm.surjective
  have gal : IsGalois ℚ K := IsCyclotomicExtension.isGalois {31} ℚ K
  have upper : finrank L K = 5 := by
    rw [finrank_fixedField_eq_card, Nat.card_zpowers]
    exact (γ.symm.orderOf_eq _).trans two_order
  have tot : finrank ℚ K = 30 := (IsCyclotomicExtension.Rat.finrank 31 K).trans (by decide)
  have six : finrank ℚ L=6 := by have t := finrank_mul_finrank ℚ L K; rw [upper,tot] at t; omega
  have galL : IsGalois ℚ L := inferInstanceAs (IsGalois ℚ (fixedField (Subgroup.zpowers σ)))
  let I : Ideal ℤ := span {(2:ℤ)}
  have hm : I.IsMaximal := Int.ideal_span_isMaximal_of_prime 2
  obtain ⟨P⟩ := (inferInstance : Nonempty (I.primesOver (𝓞 L)))
  let Q := P.val
  have E := Ideal.ramificationIdxIn_mul_ramificationIdxIn (p:=I) Q Gal(L/ℚ) (𝓞 K) Gal(K/ℚ) Gal(K/L)
  have F := Ideal.inertiaDegIn_mul_inertiaDegIn I Q Gal(L/ℚ) (𝓞 K) Gal(K/ℚ) Gal(K/L)
  have eK : I.ramificationIdxIn (𝓞 K)=1 :=
    IsCyclotomicExtension.Rat.ramificationIdxIn_eq_of_not_dvd 2 K (by decide : ¬2 ∣ 31)
  rw [eK] at E
  have fK : I.inertiaDegIn (𝓞 K)=5 :=
    (IsCyclotomicExtension.Rat.inertiaDegIn_eq_of_not_dvd 2 K (by decide : ¬2 ∣ 31)).trans
      (orderOf_units.trans two_order)
  rw [fK] at F
  have e := Nat.eq_one_of_mul_eq_one_right E
  have count := I.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn (𝓞 L) Gal(L/ℚ)
  rw [IsGalois.card_aut_eq_finrank, six, e, one_mul] at count
  have dv₅ : I.inertiaDegIn (𝓞 L) ∣ 5 := ⟨_,F.symm⟩
  have dv₆ : I.inertiaDegIn (𝓞 L) ∣ 6 := ⟨_,count.symm.trans (mul_comm ..)⟩
  have f := Nat.eq_one_of_dvd_one (show _ ∣ 1 from Nat.dvd_gcd dv₅ dv₆)
  rw [f,mul_one] at count
  obtain ⟨fiber⟩ := split_fiber L I rfl e f count
  refine ⟨six, ?_, count, ⟨fiber⟩, fun a b ↦ no_pair (fiber.toRingHom.comp (Ideal.Quotient.mk _))
    (fiber.surjective.comp Ideal.Quotient.mk_surjective) a b⟩
  intro M deg
  have t := finrank_mul_finrank ℚ M K; rw [deg,tot] at t
  have card : Nat.card M.fixingSubgroup = 5 := (card_fixingSubgroup_eq_finrank M).trans (by omega)
  rw [←fixedField_fixingSubgroup M]; apply congrArg fixedField
  apply (IsCyclic.subgroup_eq_iff_card_eq ..).2
  exact card.trans (upper.symm.trans (finrank_fixedField_eq_card _))

end
end MetaMathlibExt
