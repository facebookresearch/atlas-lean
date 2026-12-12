/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
import Mathlib.RingTheory.Polynomial.Cyclotomic.Factorization
import Mathlib.Tactic

/-!
# Six fibers of the thirteenth cyclotomic field

The two-generator ideals are obtained by evaluating the integral lifts of the factors.
The order of the residue characteristic modulo thirteen certifies irreducibility, rather
than assuming that a displayed factorization has no further factors.
-/

namespace MetaMathlibExt
open Polynomial NumberField NumberField.RingOfIntegers NumberField.Ideal Ideal Finset
noncomputable section

/-- The four integral cubic lifts at three. -/
public def thirteenCubics : Fin 4 → ℤ[X] :=
  ![X^3+X^2+2,X^3+X^2+X+2,X^3+2*X+2,X^3+2*X^2+2*X+2]
/-- The three integral quartic lifts at five. -/
public def thirteenQuartics : Fin 3 → ℤ[X] :=
  ![X^4+X^3+4*X^2+X+1,X^4+2*X^3+X^2+2*X+1,X^4+3*X^3+3*X+1]

private instance steinFiveFiberPrime : Fact (Nat.Prime 5) := ⟨by decide⟩
private instance steinThirteenPrime : Fact (Nat.Prime 13) := ⟨by decide⟩
private instance steinElevenPrime : Fact (Nat.Prime 11) := ⟨by decide⟩
private instance steinSevenFiberPrime : Fact (Nat.Prime 7) := ⟨by decide⟩
private def red (p : ℕ) (h : ℤ[X]) := h.map (Int.castRingHom (ZMod p))

private lemma ordCert (p f : ℕ) (hc : p.Coprime 13) (hf : f > 0)
    (h : (p : ZMod 13) ^ f = 1) (min : ∀ i : Fin f, 0 < i.val → (p : ZMod 13)^i.val≠1) :
    orderOf (ZMod.unitOfCoprime p hc)=f := by
  rw [←orderOf_units]; change orderOf (p:ZMod 13)=f
  apply le_antisymm (orderOf_le_of_pow_eq_one hf h); by_contra! lt
  apply min ⟨_,lt⟩ _ (pow_orderOf_eq_one _)
  change 0 < orderOf ((ZMod.unitOfCoprime p hc : (ZMod 13)ˣ) : ZMod 13)
  rw [orderOf_units]; exact orderOf_pos _

variable {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {13} ℚ K]
private abbrev fiberIdeal (θ : 𝓞 K) (p : ℕ) (h : ℤ[X]) : Ideal (𝓞 K) := span {(p:𝓞 K),aeval θ h}
private def complete (θ : 𝓞 K) (p n d : ℕ) (v : Fin n → ℤ[X]) : Prop :=
    (∀ i, (fiberIdeal θ p (v i)).IsPrime ∧ (fiberIdeal θ p (v i)).inertiaDeg ℤ=d) ∧
    Function.Injective (fun i ↦ fiberIdeal θ p (v i)) ∧
    (span {(p:𝓞 K)} = ∏ i, fiberIdeal θ p (v i))

private lemma fiber {ζ : K} (hz : IsPrimitiveRoot ζ 13) {p n d : ℕ} [Fact p.Prime]
    (h13 : ¬ p ∣ 13) (ord : orderOf (ZMod.unitOfCoprime p
      ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr h13)) = d)
    (nd : n * d = 12) (v : Fin n → ℤ[X]) (mon : ∀ i, (red p (v i)).Monic)
    (deg : ∀ i, (red p (v i)).natDegree = d) (inj : Function.Injective (red p ∘ v))
    (prod : (∏ i, red p (v i)) = cyclotomic 13 (ZMod p)) : complete hz.toInteger p n d v := by
  classical
  let θ := hz.toInteger
  let P : Ideal ℤ := span {(p:ℤ)}
  have nz : ¬ p∣exponent θ := by
    rw [exponent_eq_one_iff.mpr (IsCyclotomicExtension.Rat.adjoin_singleton_eq_top hz)]
    exact (Fact.out : p.Prime).not_dvd_one
  have min : minpoly ℤ θ=cyclotomic 13 ℤ := by
    rw [cyclotomic_eq_minpoly hz (by decide),←hz.coe_toInteger,←RingOfIntegers.minpoly_coe]; rfl
  have mem (i) : red p (v i)∈monicFactorsMod θ p := by
    have dvd : red p (v i) ∣ cyclotomic 13 (ZMod p) := prod ▸ dvd_prod_of_mem _ (mem_univ i)
    rw [mem_monicFactorsMod_iff,min,map_cyclotomic_int]
    exact ⟨ZMod.irreducible_of_dvd_cyclotomic_of_natDegree h13 dvd ((deg i).trans ord.symm),
      mon i,dvd⟩
  let E := primesOverSpanEquivMonicFactorsMod nz
  let F (i : Fin n) : P.primesOver (𝓞 K) := E.symm ⟨red p (v i),mem i⟩
  have ident (i) : (F i).val=fiberIdeal θ p (v i) :=
    primesOverSpanEquivMonicFactorsMod_symm_apply_eq_span nz (mem i)
  have inject : Function.Injective F := fun i j h ↦ inj (congrArg Subtype.val (E.symm.injective h))
  have order' : orderOf (p:ZMod 13)=d := orderOf_units.trans ord
  have gal : IsGalois ℚ K := IsCyclotomicExtension.isGalois {13} ℚ K
  have size := P.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn (𝓞 K) Gal(K/ℚ)
  rw [IsCyclotomicExtension.Rat.ramificationIdxIn_eq_of_not_dvd p K h13,
    IsCyclotomicExtension.Rat.inertiaDegIn_eq_of_not_dvd p K h13,one_mul,order',
    IsGalois.card_aut_eq_finrank,IsCyclotomicExtension.Rat.finrank 13 K] at size
  have cnt : Fintype.card (P.primesOver (𝓞 K))=n := by
    rw [←Nat.card_eq_fintype_card]
    apply Nat.eq_of_mul_eq_mul_right (show 0<d by rw [←ord]; exact orderOf_pos _)
    exact size.trans (show (13:ℕ).totient=n*d by rw [nd]; decide)
  let e := Equiv.ofBijective F
    ((Fintype.bijective_iff_injective_and_card F).2 ⟨inject,by simp [cnt]⟩)
  refine ⟨fun i ↦ ⟨ident i ▸ (F i).2.1,?_⟩,
    fun i j h ↦ inject (Subtype.ext ((ident i).trans (h.trans (ident j).symm))),?_⟩
  · rw [←ident]
    exact (inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply nz (mem i)).trans (deg i)
  · have H := Ideal.map_algebraMap_eq_finsetProd_pow (R:=𝓞 K) (p:=P)
      (by simp [P,(Fact.out : p.Prime).ne_zero])
    rw [Ideal.map_span,Set.image_singleton,map_natCast] at H
    rw [H,←Finset.prod_set_coe,← e.prod_comp]
    apply prod_congr rfl; intro i _
    have hP := (F i).2.1; have lie := (F i).2.2
    change (F i).val ^ (F i).val.ramificationIdx ℤ = _
    rw [IsCyclotomicExtension.Rat.ramificationIdx_eq_of_not_dvd p K _ h13,pow_one,ident]

private lemma inert (ζ : K) (hz : IsPrimitiveRoot ζ 13) (p : ℕ) [Fact p.Prime] (hp : ¬p∣13)
    (ord : orderOf (ZMod.unitOfCoprime p ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hp)) = 12) :
    (span {(p:𝓞 K)}).IsPrime ∧ (span {(p:𝓞 K)}).inertiaDeg ℤ=12 := by
  let v (_ : Fin 1) := cyclotomic 13 ℤ
  have d (i : Fin 1) : red p (v i)=cyclotomic 13 (ZMod p) := map_cyclotomic_int ..
  have H := fiber hz hp ord (show 1*12=12 by decide) v
    (fun i ↦ by rw [d i]; exact cyclotomic.monic 13 _)
    (fun i ↦ by rw [d i,natDegree_cyclotomic]; decide) (fun _ _ _ ↦ Subsingleton.elim ..)
    (by rw [Fin.prod_univ_one,d 0])
  have one := H.2.2; simp only [Fin.prod_univ_one] at one; rw [one]; exact H.1 0

/-- **Six prime factorizations in the thirteenth cyclotomic field.**
Two, seven and eleven remain prime. The primes above $3$ are $(3,h(\zeta))$ for $h=X^3+X^2+2,\
X^3+X^2+X+2,\ X^3+2X+2,\ X^3+2X^2+2X+2$, and those above $5$ are $(5,h(\zeta))$ for
$h=X^4+X^3+4X^2+X+1,\ X^4+2X^3+X^2+2X+1,\ X^4+3X^3+3X+1$, while thirteen is totally ramified at the
prime generated by $1-ζ$.

Source: posed as an exercise in William Stein, *Algebraic Number Theory, a Computational
Approach* (November 14, 2012), Exercise 23(a–c), p. 204,
<https://wstein.org/books/ant/ant.pdf#page=204>. The integral lifts and the calculation
are derived here using the Dedekind–Kummer theorem. -/
public theorem thirteenth_cyclotomic_six_prime_factorizations (ζ : K) (hz : IsPrimitiveRoot ζ 13) :
    let θ := hz.toInteger
    (∀ p ∈ ({2,7,11}:Finset ℕ), (span {(p:𝓞 K)}).IsPrime ∧ (span {(p:𝓞 K)}).inertiaDeg ℤ=12) ∧
    (∀ i, (span {(3:𝓞 K),aeval θ (thirteenCubics i)}).IsPrime ∧
      (span {(3:𝓞 K),aeval θ (thirteenCubics i)}).inertiaDeg ℤ=3) ∧
    Function.Injective (fun i ↦ span {(3:𝓞 K),aeval θ (thirteenCubics i)}) ∧
    span {(3:𝓞 K)}=(∏ i, span {(3:𝓞 K),aeval θ (thirteenCubics i)}) ∧
    (∀ i, (span {(5:𝓞 K),aeval θ (thirteenQuartics i)}).IsPrime ∧
      (span {(5:𝓞 K),aeval θ (thirteenQuartics i)}).inertiaDeg ℤ=4) ∧
    Function.Injective (fun i ↦ span {(5:𝓞 K),aeval θ (thirteenQuartics i)}) ∧
    span {(5:𝓞 K)}=(∏ i, span {(5:𝓞 K),aeval θ (thirteenQuartics i)}) ∧
    (span {1-θ}).IsPrime ∧ span {(13:𝓞 K)}=(span {1-θ})^12 := by
  classical
  intro θ
  have c := fiber hz (by decide : ¬3∣13)
    (ordCert 3 3 (by decide) (by decide) (by decide) (by decide))
    (by decide : 4*3=12) thirteenCubics
    (by intro i; fin_cases i
        · simp only [red, thirteenCubics, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero,
            Polynomial.map_add, Polynomial.map_pow, map_X, Polynomial.map_ofNat]
          monicity!
        · simp only [red, thirteenCubics, Fin.mk_one, Fin.isValue, Matrix.cons_val_one,
            Matrix.cons_val_zero, Polynomial.map_add, Polynomial.map_pow, map_X,
            Polynomial.map_ofNat]
          monicity!
        · simp only [red, thirteenCubics, Fin.reduceFinMk, Matrix.cons_val, Polynomial.map_add,
            Polynomial.map_pow, map_X, Polynomial.map_mul, Polynomial.map_ofNat]
          monicity!
        · simp only [red, thirteenCubics, Fin.reduceFinMk, Matrix.cons_val, Polynomial.map_add,
            Polynomial.map_pow, map_X, Polynomial.map_mul, Polynomial.map_ofNat]
          monicity!)
    (by intro i; fin_cases i
        · simp only [red, thirteenCubics, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero,
            Polynomial.map_add, Polynomial.map_pow, map_X, Polynomial.map_ofNat]
          compute_degree!
        · simp only [red, thirteenCubics, Fin.mk_one, Fin.isValue, Matrix.cons_val_one,
            Matrix.cons_val_zero, Polynomial.map_add, Polynomial.map_pow, map_X,
            Polynomial.map_ofNat]
          compute_degree!
        · simp only [red, thirteenCubics, Fin.reduceFinMk, Matrix.cons_val, Polynomial.map_add,
            Polynomial.map_pow, map_X, Polynomial.map_mul, Polynomial.map_ofNat]
          compute_degree!
        · simp only [red, thirteenCubics, Fin.reduceFinMk, Matrix.cons_val, Polynomial.map_add,
            Polynomial.map_pow, map_X, Polynomial.map_mul, Polynomial.map_ofNat]
          compute_degree!)
    (by intro i j H
        have test (t : ZMod 3) := congrArg (Polynomial.eval t) H
        have A := test 1; have B := test 2
        fin_cases i <;> fin_cases j <;> first | rfl | (
          norm_num [Function.comp_def,red,thirteenCubics] at A B
          first | exact False.elim (of_decide_eq_false rfl A)
                | exact False.elim (of_decide_eq_false rfl B)))
    (by rw [cyclotomic_prime]; rw [Fin.prod_univ_four]
        norm_num [red,thirteenCubics,Finset.sum_range_succ]; ring_nf; reduce_mod_char)
  have q := fiber hz (by decide : ¬5∣13)
    (ordCert 5 4 (by decide) (by decide) (by decide) (by decide))
    (by decide : 3*4=12) thirteenQuartics
    (by intro i; fin_cases i
        · simp only [red, thirteenQuartics, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero,
            Polynomial.map_add, Polynomial.map_pow, map_X, Polynomial.map_mul,
            Polynomial.map_ofNat, Polynomial.map_one]
          monicity!
        · simp only [red, thirteenQuartics, Fin.mk_one, Fin.isValue, Matrix.cons_val_one,
            Matrix.cons_val_zero, Polynomial.map_add, Polynomial.map_pow, map_X,
            Polynomial.map_mul, Polynomial.map_ofNat, Polynomial.map_one]
          monicity!
        · simp only [red, thirteenQuartics, Fin.reduceFinMk, Matrix.cons_val,
            Polynomial.map_add, Polynomial.map_pow, map_X, Polynomial.map_mul,
            Polynomial.map_ofNat, Polynomial.map_one]
          monicity!)
    (by intro i; fin_cases i
        · simp only [red, thirteenQuartics, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero,
            Polynomial.map_add, Polynomial.map_pow, map_X, Polynomial.map_mul,
            Polynomial.map_ofNat, Polynomial.map_one, natDegree_add_one]
          compute_degree!
        · simp only [red, thirteenQuartics, Fin.mk_one, Fin.isValue, Matrix.cons_val_one,
            Matrix.cons_val_zero, Polynomial.map_add, Polynomial.map_pow, map_X,
            Polynomial.map_mul, Polynomial.map_ofNat, Polynomial.map_one, natDegree_add_one]
          compute_degree!
        · simp only [red, thirteenQuartics, Fin.reduceFinMk, Matrix.cons_val,
            Polynomial.map_add, Polynomial.map_pow, map_X, Polynomial.map_mul,
            Polynomial.map_ofNat, Polynomial.map_one, natDegree_add_one]
          compute_degree!)
    (by intro i j H
        have test (t : ZMod 5) := congrArg (Polynomial.eval t) H
        have A := test 1; have B := test 2
        fin_cases i <;> fin_cases j <;> first | rfl | (
          norm_num [Function.comp_def,red,thirteenQuartics] at A B
          first | exact False.elim (of_decide_eq_false rfl A)
                | exact False.elim (of_decide_eq_false rfl B)))
    (by rw [cyclotomic_prime]; rw [Fin.prod_univ_three]
        norm_num [red,thirteenQuartics,Finset.sum_range_succ]; ring_nf; reduce_mod_char)
  have pr : (span {θ-1}).IsPrime :=
    (span_singleton_prime hz.zeta_sub_one_prime'.ne_zero).mpr hz.zeta_sub_one_prime'
  have same : span {1-θ}=span {θ-1} := by rw [←neg_sub (θ:𝓞 K) 1,Ideal.span_singleton_neg]
  rw [same]; refine ⟨?_,c.1,c.2.1,c.2.2,q.1,q.2.1,q.2.2,pr,?_⟩
  · intro p hp; simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> apply inert ζ hz _ (by decide) <;> apply ordCert <;> decide
  · rw [Ideal.span_singleton_pow]; exact Ideal.span_singleton_eq_span_singleton.mpr
      (IsCyclotomicExtension.Rat.associated_zeta_sub_one_pow_prime 13 hz).symm

end
end MetaMathlibExt
