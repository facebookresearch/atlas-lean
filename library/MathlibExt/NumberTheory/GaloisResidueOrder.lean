/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.PolynomialGaloisGroup
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.Frobenius
import Mathlib.FieldTheory.Galois.IsGaloisGroup
import Mathlib.RingTheory.Ideal.Int

/-!
# Factor degrees modulo a prime and the order of a Frobenius element

For a monic integer polynomial $F$ that is separable over $\mathbb{Q}$ and a prime $p$, a lift of
the Frobenius automorphism of a residue field above $p$ of the splitting field is an arithmetic
Frobenius element of the Galois group of $F$, and the degree of every irreducible factor of $F$
modulo $p$ divides its order.
-/

open Polynomial Module Ideal NumberField
open scoped NumberField

namespace Polynomial

/-- **Factor degrees modulo $p$ divide the order of a Frobenius element.** Let $F \in \mathbb{Z}[X]$
be monic and separable over $\mathbb{Q}$, let $p$ be a prime, and let $L$ be the splitting field of
$F$ over $\mathbb{Q}$, with ring of integers $\mathcal{O}_L$. Then there are a maximal ideal $Q$ of
$\mathcal{O}_L$ lying over $p\mathbb{Z}$ and an element $\sigma$ of the Galois group of $F$ over
$\mathbb{Q}$ with $\sigma(x) - x^{p} \in Q$ for every $x \in \mathcal{O}_L$, such that the degree
of every irreducible factor of the reduction of $F$ modulo $p$ divides the order of $\sigma$. -/
public theorem exists_isArithFrobAt_natDegree_dvd_orderOf {F : ℤ[X]} (hm : F.Monic)
    (sep : (F.map (Int.castRingHom ℚ)).Separable) (p : ℕ) [Fact p.Prime] :
    let L := (F.map (Int.castRingHom ℚ)).SplittingField
    letI _residualNumberField : NumberField L :=
      { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
    ∃ (Q : Ideal (𝓞 L)) (σ : (F.map (Int.castRingHom ℚ)).Gal),
      Q.IsMaximal ∧
        Q.LiesOver (Ideal.span {(p : ℤ)}) ∧
          IsArithFrobAt ℤ σ Q ∧
            ∀ g : (ZMod p)[X],
              Irreducible g →
                g ∣ F.map (Int.castRingHom (ZMod p)) → g.natDegree ∣ orderOf σ := by
  classical
  let f := F.map (Int.castRingHom ℚ); let L := f.SplittingField; let G := L ≃ₐ[ℚ] L
  let : NumberField L :=
    { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
  let : IsGalois ℚ L := IsGalois.of_separable_splitting_field sep
  let P : Ideal ℤ := Ideal.span {(p : ℤ)}; let := Int.ideal_span_isMaximal_of_prime p
  obtain ⟨Q, mQ, lies⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) P
  let := mQ; let := lies; let := mQ.isPrime; let := Ideal.Quotient.field Q
  let := Ideal.Quotient.field P
  let T := (𝓞 L) ⧸ Q; let B := ℤ ⧸ P
  have equiv := Int.quotientSpanNatEquivZMod p
  let := Fintype.ofEquiv (ZMod p) equiv.symm.toEquiv
  have cardB : Fintype.card B = p := by rw [Fintype.card_congr equiv.toEquiv, ZMod.card]
  have qnz : Q ≠ ⊥ := by
    have hp := Ideal.map_le_of_le_comap (Q.over_def P).le
    intro h; rw [h] at hp; simp [P, Ideal.map_span, NeZero.ne p] at hp
  let := Fintype.ofFinite T
  let := IsGaloisGroup.of_isFractionRing G ℤ (𝓞 L) ℚ L
  let τ := FiniteField.frobeniusAlgEquivOfAlgebraic B T
  obtain ⟨a, ha⟩ := Ideal.Quotient.stabilizerHom_surjective G P Q τ
  have fr : IsArithFrobAt ℤ a.val Q := by
    intro x; apply Ideal.Quotient.eq.mp
    change Ideal.Quotient.mk Q (a • x) = Ideal.Quotient.mk Q (x ^ Nat.card (ℤ ⧸ Q.under ℤ))
    rw [← Ideal.Quotient.stabilizerHom_apply Q P G a x, ha,
      FiniteField.frobeniusAlgEquivOfAlgebraic_apply, map_pow, ← Q.over_def P,
      Nat.card_eq_fintype_card]
  refine ⟨Q, a.val, mQ, lies, fr, ?_⟩
  let z : ZMod p →+* T := (algebraMap B T).comp equiv.symm.toRingHom
  let : Algebra (ZMod p) T := z.toAlgebra
  have spL : ((F.map (algebraMap ℤ (𝓞 L))).map (algebraMap (𝓞 L) L)).Splits := by
    convert SplittingField.splits f using 1
    simp only [f, Polynomial.map_map, ← IsScalarTower.algebraMap_eq]; congr 1
  have spO :=
    spL.of_splits_algebraMap
      (by
        intro x hx; refine ⟨⟨x, F, hm, ?_⟩, rfl⟩
        have H := aeval_eq_zero_of_mem_rootSet hx
        simp only [aeval_def, eval₂_map] at H ⊢
        convert H using 2; exact Subsingleton.elim _ _)
  have red : ((F.map (Int.castRingHom (ZMod p))).map z).Splits := by
    convert spO.map (Ideal.Quotient.mk Q) using 1; simp only [Polynomial.map_map]; congr 1
    exact Subsingleton.elim _ _
  intro g irr dvd
  have sp := red.of_dvd (map_ne_zero (hm.map _).ne_zero) (map_dvd z dvd)
  have d := irr.natDegree_dvd_finrank (L := T) sp
  have Bdim : finrank (ZMod p) T = finrank B T := by
    apply Nat.pow_right_injective (Fact.out : p.Prime).one_lt
    calc
      p ^ finrank (ZMod p) T = Fintype.card T := by
        simpa using (Module.card_eq_pow_finrank (K := ZMod p) (V := T)).symm
      _ = p ^ finrank B T := by
        simpa only [cardB] using (Module.card_eq_pow_finrank (K := B) (V := T))
  have r := orderOf_map_dvd (Ideal.Quotient.stabilizerHom Q P G) a
  rw [ha, FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic] at r
  exact (Bdim ▸ d).trans (r.trans (dvd_of_eq (Subgroup.orderOf_coe a).symm))

end Polynomial
