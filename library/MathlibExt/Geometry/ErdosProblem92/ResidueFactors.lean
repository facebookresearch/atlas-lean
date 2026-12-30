/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.ErdosProblem92.RealBase
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Algebra.CharP.Invertible

/-!
# Pairing the residue fields

The fourth Frobenius identity gives a radical ideal and bounds the size of each
residue field. The two possible images of the imaginary unit distinguish the two
members of a conjugate pair, even when the number field is not Galois.
-/

open Module NumberField Polynomial

namespace NumberField.RadicalTower

variable {K : Type} [Field K] [NumberField K]

/-- The norm of an ideal of the integers of a number field is unchanged by taking
its inverse image under a ring automorphism of the integers. -/
public theorem norm_comap (c : 𝓞 K ≃+* 𝓞 K) (P : Ideal (𝓞 K)) :
    (Ideal.comap c P).absNorm = P.absNorm := by
  rw [Ideal.absNorm_eq_natCard, Ideal.absNorm_eq_natCard]
  exact Nat.card_congr (Ideal.quotientEquiv _ _ c
    (Ideal.map_comap_of_surjective c c.surjective P).symm).toEquiv

omit [NumberField K] in
/-- By `Ideal.prod_eq_iInf_of_pairwise_isCoprime`, a product of distinct maximal ideals
in the integral closure of `ℤ` in `K` contains an element exactly when each ideal does. -/
public theorem mem_product {s : Finset (Ideal (𝓞 K))} (hm : ∀ P ∈ s, P.IsMaximal) (x : 𝓞 K) :
    x ∈ (∏ P ∈ s, P) ↔ ∀ P ∈ s, x ∈ P := by
  rw [Ideal.prod_eq_iInf_of_pairwise_isCoprime]
  · simp only [Ideal.mem_iInf]
  · intro P hP Q hQ hne
    let := hm P hP
    let := hm Q hQ
    exact Ideal.isCoprime_of_isMaximal hne

omit [NumberField K] in
private theorem fixed_radical {p : ℕ} (hp : p.Prime) (h : Fixed K p 4) :
    (Ideal.span {(p : 𝓞 K)}).IsRadical := by
  let I := Ideal.span {(p : 𝓞 K)}
  let f := Ideal.Quotient.mk I
  apply (Ideal.isRadical_iff_pow_one_lt (p ^ 4) (Nat.one_lt_pow (by decide) hp.one_lt)).mpr
  intro x hx
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rcases subsingleton_or_nontrivial (𝓞 K ⧸ I) with hR | hR
  · exact Subsingleton.elim _ _
  let : CharP (𝓞 K ⧸ I) p := (CharP.charP_iff_prime_eq_zero hp).mpr (by
    rw [← map_natCast f]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp)))
  change f x = 0
  rw [← h f x, ← map_pow]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr hx

private theorem factor_bound {p : ℕ} (hp : p.Prime) (h : Fixed K p 4) (P : Ideal (𝓞 K))
    (hP : P.IsMaximal) (hm : (p : 𝓞 K) ∈ P) : P.absNorm ≤ p ^ 4 := by
  classical
  let R := 𝓞 K ⧸ P
  let f := Ideal.Quotient.mk P
  let : CharP R p := (CharP.charP_iff_prime_eq_zero hp).mpr (by
    rw [← map_natCast f]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hm)
  have hpn : P ≠ ⊥ := by
    intro he
    rw [he, Ideal.mem_bot] at hm
    exact Nat.cast_ne_zero.mpr hp.ne_zero hm
  have : Finite R := (Ideal.absNorm_ne_zero_iff P).mp (mt Ideal.absNorm_eq_zero_iff.mp hpn)
  let := Fintype.ofFinite R
  have hn := Nat.one_lt_pow (n := 4) (by decide) hp.one_lt
  rw [Ideal.absNorm_eq_natCard, Nat.card_eq_fintype_card, ← Finset.card_univ,
    ← natDegree_X_pow_sub_X (R := R) hn]
  apply card_le_degree_of_subset_roots
  intro y _
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [mem_roots (X_pow_sub_X_ne_zero hn), IsRoot.def, eval_sub, eval_pow, eval_X, sub_eq_zero]
  exact h f x

private theorem prime_factors {p : ℕ} (hp : p.Prime) (h : Fixed K p 4) :
    ∃ T : Finset (Ideal (𝓞 K)), (∀ P, P ∈ T ↔ P.IsMaximal ∧ (p : 𝓞 K) ∈ P) ∧
      (∏ P ∈ T, P) = Ideal.span {(p : 𝓞 K)} := by
  classical
  let I := Ideal.span {(p : 𝓞 K)}
  let t : Set (Ideal (𝓞 K)) := {P | P.IsMaximal ∧ (p : 𝓞 K) ∈ P}
  have ht : t.Finite := (Ring.HasFiniteQuotients.finite_absNorm_le (S := 𝓞 K) (p ^ 4)).subset
    (fun P hP ↦ factor_bound hp h P hP.1 hP.2)
  let T := ht.toFinset
  have he : ∀ P, P ∈ T ↔ P.IsMaximal ∧ (p : 𝓞 K) ∈ P := fun _ ↦ ht.mem_toFinset
  refine ⟨T, he, ?_⟩
  have heq : (sInf {P : Ideal (𝓞 K) | I ≤ P ∧ P.IsPrime}) = I :=
    (Ideal.radical_eq_sInf I).symm.trans (fixed_radical hp h).radical
  ext x
  rw [mem_product (fun P hP ↦ ((he P).mp hP).1)]
  change _ ↔ x ∈ I
  rw [← heq, Ideal.mem_sInf]
  constructor
  · intro hx P hP
    have hm := (Ideal.span_singleton_le_iff_mem P).mp hP.1
    refine hx P ((he P).mpr ⟨hP.2.isMaximal ?_, hm⟩)
    intro h0
    rw [h0, Ideal.mem_bot] at hm
    exact Nat.cast_ne_zero.mpr hp.ne_zero hm
  · intro hx P hP
    obtain ⟨hm, hp'⟩ := (he P).mp hP
    exact hx ⟨(Ideal.span_singleton_le_iff_mem P).mpr hp', hm.isPrime⟩

omit [NumberField K] in
private theorem sign_split {p r : ℕ} (hp : p.Prime) (ho : p ≠ 2) (hr : p ∣ r ^ 2 + 1)
    (i : 𝓞 K) (hi : i ^ 2 = -1) (P : Ideal (𝓞 K)) (hP : P.IsMaximal) (hm : (p : 𝓞 K) ∈ P) :
    i - r ∈ P ↔ ¬ -i - r ∈ P := by
  let R := 𝓞 K ⧸ P
  let f := Ideal.Quotient.mk P
  let : CharP R p := (CharP.charP_iff_prime_eq_zero hp).mpr (by
    rw [← map_natCast f]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hm)
  have hi' : f i ^ 2 = -1 := by rw [← map_pow, hi, map_neg, map_one]
  have hr' : (r : R) ^ 2 = -1 := by
    have he := (CharP.cast_eq_zero_iff R p (r ^ 2 + 1)).mpr hr
    rw [Nat.cast_add, Nat.cast_one, Nat.cast_pow] at he
    exact eq_neg_of_add_eq_zero_left he
  have hne : f i ≠ -f i := by
    intro he
    have h2 : IsUnit (2 : R) := by
      simpa using (CharP.isUnit_natCast_iff (R := R) hp).mpr
        (fun hd ↦ ho ((Nat.prime_two.dvd_iff_eq hp.ne_one).mp hd).symm)
    have hz : f i = 0 := by
      apply h2.mul_right_inj.mp
      rw [mul_zero, two_mul, ← neg_eq_iff_add_eq_zero]
      exact he.symm
    simp [hz] at hi'
  rw [← Ideal.Quotient.eq, ← Ideal.Quotient.eq, map_neg, map_natCast]
  change f i = (r : R) ↔ ¬ -f i = (r : R)
  constructor
  · exact fun h₁ h₂ ↦ hne (h₁.trans h₂.symm)
  · intro h
    exact (eq_or_eq_neg_of_sq_eq_sq _ _ (hi'.trans hr'.symm)).resolve_right
      fun e ↦ h (neg_eq_iff_eq_neg.mpr e)

private theorem single_pairs (c : 𝓞 K ≃+* 𝓞 K) (hc : Function.Involutive c)
    (i : 𝓞 K) (hi : i ^ 2 = -1) (hci : c i = -i) {p r : ℕ}
    (hp : p.Prime) (ho : p ≠ 2) (hr : p ∣ r ^ 2 + 1) (hf : Fixed K p 4) :
    ∃ S : Finset (Ideal (𝓞 K)), finrank ℚ K ≤ 8 * S.card ∧
      (∀ P ∈ S, P.IsMaximal ∧ (p : 𝓞 K) ∈ P ∧ Ideal.comap c P ∉ S) ∧
      (∏ P ∈ S, P * Ideal.comap c P) = Ideal.span {(p : 𝓞 K)} := by
  classical
  obtain ⟨T, he, hprod⟩ := prime_factors hp hf
  let S := T.filter fun P ↦ i - r ∈ P
  have hm : ∀ P ∈ T, Ideal.comap c P ∈ T := by
    intro P hP
    obtain ⟨hm, hmem⟩ := (he P).mp hP
    exact (he _).mpr ⟨(Ideal.isMaximal_comap_iff_of_bijective c c.bijective).mpr hm,
      by rw [Ideal.mem_comap, map_natCast]; exact hmem⟩
  have hsign (P) (hP : P ∈ T) : P ∈ S ↔ Ideal.comap c P ∉ S := by
    obtain ⟨hm', hmem⟩ := (he P).mp hP
    simp only [S, Finset.mem_filter, hP, hm P hP, true_and, Ideal.mem_comap, map_sub,
      map_natCast, hci]
    exact sign_split hp ho hr i hi P hm' hmem
  have hpart : T = S ∪ S.image (Ideal.comap c) := by
    ext P
    rw [Finset.mem_union, Finset.mem_image]
    constructor
    · intro hP
      by_cases hs : P ∈ S
      · exact Or.inl hs
      · refine Or.inr ⟨Ideal.comap c P, not_not.mp (mt (hsign P hP).mpr hs), ?_⟩
        ext x
        rw [Ideal.mem_comap, Ideal.mem_comap, hc]
    · rintro (hP | ⟨Q, hQ, rfl⟩)
      · exact (Finset.mem_filter.mp hP).1
      · exact hm Q (Finset.mem_filter.mp hQ).1
  have hdis : Disjoint S (S.image (Ideal.comap c)) := by
    apply Finset.disjoint_left.mpr
    intro P hP hP'
    obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hP'
    exact (hsign Q (Finset.mem_filter.mp hQ).1).mp hQ hP
  have hinj := (Ideal.comap_injective_of_surjective c c.surjective).injOn (s := ↑S)
  refine ⟨S, ?_, ?_, ?_⟩
  · have hN : p ^ finrank ℚ K ≤ (p ^ 4) ^ T.card := by
      rw [← RingOfIntegers.rank K, ← Ideal.absNorm_span_natCast, ← hprod, map_prod,
        ← Finset.prod_const]
      exact Finset.prod_le_prod fun P hP ↦ factor_bound hp hf P ((he P).mp hP).1
        ((he P).mp hP).2
    rw [← pow_mul, Nat.pow_le_pow_iff_right hp.one_lt, hpart, Finset.card_union_of_disjoint hdis,
      Finset.card_image_of_injOn hinj] at hN
    omega
  · intro P hP
    have ht := (Finset.mem_filter.mp hP).1
    exact ⟨((he P).mp ht).1, ((he P).mp ht).2, (hsign P ht).mp hP⟩
  · rw [← hprod, hpart, Finset.prod_union hdis, Finset.prod_image hinj, Finset.prod_mul_distrib]

omit [NumberField K] in
private theorem unique_prime {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (P : Ideal (𝓞 K))
    (hP : P.IsMaximal) (h : (p : 𝓞 K) ∈ P) (h' : (q : 𝓞 K) ∈ P) : p = q := by
  let R := 𝓞 K ⧸ P
  let f := Ideal.Quotient.mk P
  let : CharP R p := (CharP.charP_iff_prime_eq_zero hp).mpr (by
    rw [← map_natCast f]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr h)
  symm
  exact (hq.dvd_iff_eq hp.ne_one).mp ((CharP.cast_eq_zero_iff R p q).mp (by
    rw [← map_natCast f]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr h'))

private theorem combine (c : 𝓞 K ≃+* 𝓞 K) (Q : Finset ℕ) (hq : ∀ p ∈ Q, p.Prime)
    (h : ∀ p ∈ Q, ∃ S : Finset (Ideal (𝓞 K)), finrank ℚ K ≤ 8 * S.card ∧
      (∀ P ∈ S, P.IsMaximal ∧ (p : 𝓞 K) ∈ P ∧ Ideal.comap c P ∉ S) ∧
      (∏ P ∈ S, P * Ideal.comap c P) = Ideal.span {(p : 𝓞 K)}) :
    ∃ S : Finset (Ideal (𝓞 K)), Q.card * finrank ℚ K ≤ 8 * S.card ∧
      (∀ P ∈ S, P.IsMaximal ∧ (∃ p ∈ Q, (p : 𝓞 K) ∈ P) ∧ Ideal.comap c P ∉ S) ∧
      (∏ P ∈ S, P * Ideal.comap c P) = Ideal.span {((∏ p ∈ Q, p : ℕ) : 𝓞 K)} := by
  classical
  induction Q using Finset.induction_on with
  | empty => exact ⟨∅, by simp, by simp, by simp⟩
  | @insert p Q hp ih =>
    have hpp := hq p (Finset.mem_insert_self _ _)
    have hq' := fun q (hq'' : q ∈ Q) ↦ hq q (Finset.mem_insert_of_mem hq'')
    obtain ⟨S, hn, hS, hs⟩ := h p (Finset.mem_insert_self _ _)
    obtain ⟨T, hm, hT, ht⟩ := ih hq' (fun q hq'' ↦ h q (Finset.mem_insert_of_mem hq''))
    have hnot (P : Ideal (𝓞 K)) (hP : P ∈ T) (he : (p : 𝓞 K) ∈ P) : False := by
      obtain ⟨hmax, ⟨q, hq'', hmem⟩, _⟩ := hT P hP
      exact hp ((unique_prime (hq' q hq'') hpp P hmax hmem he) ▸ hq'')
    have hdis : Disjoint S T := Finset.disjoint_left.mpr fun _ hP hP' ↦
      hnot _ hP' (hS _ hP).2.1
    refine ⟨S ∪ T, ?_, ?_, ?_⟩
    · rw [Finset.card_union_of_disjoint hdis, Finset.card_insert_of_notMem hp, add_mul, one_mul]
      omega
    · intro P hP
      rw [Finset.mem_union, not_or]
      rcases Finset.mem_union.mp hP with hP | hP
      · obtain ⟨hm', hmem, he⟩ := hS P hP
        refine ⟨hm', ⟨p, Finset.mem_insert_self _ _, hmem⟩, he, fun hP' ↦ hnot _ hP' ?_⟩
        rwa [Ideal.mem_comap, map_natCast]
      · obtain ⟨hm', ⟨q, hq'', hmem⟩, he⟩ := hT P hP
        refine ⟨hm', ⟨q, Finset.mem_insert_of_mem hq'', hmem⟩, ?_, he⟩
        intro hP'
        have he' := (hS _ hP').2.1
        rw [Ideal.mem_comap, map_natCast] at he'
        exact hnot P hP he'
    · rw [Finset.prod_union hdis, hs, ht, Ideal.span_singleton_mul_span_singleton,
        Finset.prod_insert hp, Nat.cast_mul]

/-- Let `c` be an involutive ring automorphism of the integers of `K` negating a
square root of `−1`. For a finite set `Q` of odd primes with `−1` a square modulo each,
suppose the fourth Frobenius fixes all reductions at those primes. The ideal of the product
factors into disjoint conjugate pairs of maximal ideals, with at least the degree of `K`
times the number of primes divided by eight pairs. -/
public theorem residue_pairs (c : 𝓞 K ≃+* 𝓞 K) (hc : Function.Involutive c)
    (i : 𝓞 K) (hi : i ^ 2 = -1) (hci : c i = -i) (Q : Finset ℕ)
    (hq : ∀ p ∈ Q, p.Prime ∧ p ≠ 2 ∧ (∃ r : ℕ, p ∣ r ^ 2 + 1) ∧ Fixed K p 4) :
    ∃ S : Finset (Ideal (𝓞 K)), Q.card * finrank ℚ K ≤ 8 * S.card ∧
      (∀ P ∈ S, P.IsMaximal ∧ 2 ≤ P.absNorm ∧ Ideal.comap c P ∉ S) ∧
      (∏ P ∈ S, P * Ideal.comap c P) = Ideal.span {((∏ p ∈ Q, p : ℕ) : 𝓞 K)} := by
  obtain ⟨S, hn, hS, he⟩ := combine c Q (fun p hp ↦ (hq p hp).1) (by
    intro p hp
    obtain ⟨h₁, h₂, ⟨r, hr⟩, hf⟩ := hq p hp
    exact single_pairs c hc i hi hci h₁ h₂ hr hf)
  refine ⟨S, hn, ?_, he⟩
  intro P hP
  obtain ⟨hm, ⟨p, hp, hmem⟩, hc'⟩ := hS P hP
  refine ⟨hm, ?_, hc'⟩
  have h1 : P.absNorm ≠ 1 := mt Ideal.absNorm_eq_one_iff.mp hm.ne_top
  have h0 : P.absNorm ≠ 0 := by
    intro h
    rw [Ideal.absNorm_eq_zero_iff.mp h, Ideal.mem_bot] at hmem
    exact (Nat.cast_ne_zero.mpr (hq p hp).1.ne_zero) hmem
  omega

end NumberField.RadicalTower
