/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticTower.Base

/-!
# Finite prime factorizations and the different in a tower
-/

@[expose] public section

open NumberField Module Finset
open scoped Pointwise ComplexConjugate

namespace NumberField.QuadraticTower.Internal

open scoped nonZeroDivisors

/- A prime ideal `P` of `𝓞 k` splits completely in `L / k`. -/
private def SplitsCompletelyIn {k : Type*} [Field k] (L : Type*) [Field L]
    [Algebra k L] (P : Ideal (𝓞 k)) : Prop :=
  ∃ Q : Fin (finrank k L) → Ideal (𝓞 L), (∀ j, (Q j).IsPrime) ∧ Function.Injective Q ∧
    ∏ j, Q j = P.map (algebraMap (𝓞 k) (𝓞 L))

/-! ### Inertia, decomposition groups, the different and splitting -/

section Conv

variable {k F : Type} [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F]
  [IsGalois k F]

attribute [local instance] FractionRing.liftAlgebra in
/- A prime with trivial inertia group does not divide the different. -/
private theorem not_dvd_differentIdeal_of_inertia (𝔔 : Ideal (𝓞 F)) [𝔔.IsPrime]
    (h : Ideal.inertia Gal(F/k) 𝔔 = ⊥) : ¬ 𝔔 ∣ differentIdeal (𝓞 k) (𝓞 F) := by
  rw [not_dvd_differentIdeal_iff, ← Ideal.ramificationIdx_eq_one_iff,
    ← Ideal.ramificationIdxIn_eq_ramificationIdx (𝔔.under (𝓞 k)) 𝔔 Gal(F/k),
    ← Ideal.card_inertia_eq_ramificationIdxIn (𝔔.under (𝓞 k)) 𝔔 (G := Gal(F/k)), h,
    Subgroup.card_bot]

/- If every nonzero prime has trivial inertia group, the different is trivial. -/
theorem differentIdeal_eq_top_of_ram (h : ∀ w : PrimeAt F, ram k w = 1) :
    differentIdeal (𝓞 k) (𝓞 F) = ⊤ := by
  by_contra hne
  obtain ⟨𝔔, h𝔔max, h𝔔le⟩ := Ideal.exists_le_maximal _ hne
  have hw : 𝔔 ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField h𝔔max
    (RingOfIntegers.not_isField F)
  have hi := h ⟨𝔔, h𝔔max.isPrime, hw⟩
  rw [ram, ram_eq_card, Subgroup.card_eq_one] at hi
  exact not_dvd_differentIdeal_of_inertia 𝔔 hi (Ideal.dvd_iff_le.mpr h𝔔le)

open UniqueFactorizationMonoid in
/- A squarefree factorization gives distinct primes indexed by `Fin`. -/
private theorem exists_fin_of_nodup {B : Type*} [CommRing B] [IsDedekindDomain B] (I : Ideal B)
    (hI : I ≠ ⊥) (hnodup : (normalizedFactors I).Nodup) :
    ∃ Q : Fin (Multiset.card (normalizedFactors I)) → Ideal B, (∀ j, (Q j).IsPrime) ∧
      Function.Injective Q ∧ ∏ j, Q j = I := by
  classical
  set Fs := normalizedFactors I with hFs
  have hI0 : I ≠ 0 := by rwa [Ne, Ideal.zero_eq_bot]
  have hprod : Fs.prod = I := associated_iff_eq.mp (prod_normalizedFactors hI0)
  set s := Fs.toFinset with hs
  have hscard : s.card = Multiset.card Fs := Multiset.toFinset_card_of_nodup hnodup
  let e : Fin (Multiset.card Fs) ≃ s := (finCongr hscard.symm).trans s.equivFin.symm
  refine ⟨fun j => (e j : Ideal B), fun j => Ideal.isPrime_of_prime
    (prime_of_normalized_factor _ (Multiset.mem_toFinset.mp (e j).2)),
    fun i j hij => e.injective (Subtype.ext hij), ?_⟩
  rw [Fintype.prod_equiv e (fun j => (e j : Ideal B)) (fun x : s => (x : Ideal B))
    (fun _ => rfl), Finset.prod_coe_sort s (fun x => x), Finset.prod_eq_multiset_prod, hs,
    Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnodup, Multiset.map_id', hprod]

open UniqueFactorizationMonoid in
/- Splitting from trivial decomposition groups. If every prime above `P` has trivial
decomposition group in the Galois extension `F / k`, then `P` is the product of `[F : k]`
distinct primes of `F`. -/
private theorem splitsCompletely_of_stabilizer (P : Ideal (𝓞 k)) [hPm : P.IsMaximal] (hP0 : P ≠ ⊥)
    (h : ∀ 𝔔 : Ideal (𝓞 F), 𝔔.IsPrime → 𝔔.LiesOver P →
      MulAction.stabilizer Gal(F/k) 𝔔 = ⊥) :
    ∃ Q : Fin (finrank k F) → Ideal (𝓞 F), (∀ j, (Q j).IsPrime) ∧ Function.Injective Q ∧
      ∏ j, Q j = P.map (algebraMap (𝓞 k) (𝓞 F)) := by
  classical
  set I := P.map (algebraMap (𝓞 k) (𝓞 F)) with hI
  have hI0 : I ≠ ⊥ := Ideal.map_ne_bot_of_ne_bot hP0
  obtain ⟨⟨𝔔₀, h𝔔₀p, h𝔔₀o⟩⟩ := P.nonempty_primesOver (S := 𝓞 F)
  have hef : P.ramificationIdxIn (𝓞 F) * P.inertiaDegIn (𝓞 F) = 1 := by
    rw [← Ideal.card_stabilizer_eq P 𝔔₀ (G := Gal(F/k)), h 𝔔₀ h𝔔₀p h𝔔₀o, Subgroup.card_bot]
  have he : P.ramificationIdxIn (𝓞 F) = 1 := Nat.eq_one_of_mul_eq_one_right hef
  have hcount : ∀ 𝔔 ∈ normalizedFactors I, (normalizedFactors I).count 𝔔 = 1 := by
    intro 𝔔 h𝔔
    obtain ⟨h1, h2⟩ := (Ideal.mem_primesOver_iff_mem_normalizedFactors (𝓞 F) hP0).mpr h𝔔
    rw [← Ideal.IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count P 𝔔 hI0,
      ← Ideal.ramificationIdxIn_eq_ramificationIdx P 𝔔 Gal(F/k), he]
  have hnodup : (normalizedFactors I).Nodup := Multiset.nodup_iff_count_le_one.mpr fun a => by
    by_cases ha : a ∈ normalizedFactors I
    · rw [hcount a ha]
    · rw [Multiset.count_eq_zero.mpr ha]
      exact zero_le_one
  have hcard : Multiset.card (normalizedFactors I) = finrank k F := by
    have h1 := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn P (𝓞 F) Gal(F/k)
    rw [hef, mul_one, IsGalois.card_aut_eq_finrank] at h1
    have h2 : (P.primesOver (𝓞 F)).ncard = Multiset.card (normalizedFactors I) := by
      rw [← IsDedekindDomain.coe_primesOverFinset hP0 (𝓞 F), Set.ncard_coe_finset,
        IsDedekindDomain.primesOverFinset, factors_eq_normalizedFactors,
        Multiset.toFinset_card_of_nodup hnodup]
    rw [← h2, h1]
  obtain ⟨Q, hQp, hQi, hQprod⟩ := exists_fin_of_nodup I hI0 hnodup
  refine ⟨Q ∘ finCongr hcard.symm, fun j => hQp _, hQi.comp (finCongr _).injective, ?_⟩
  exact (Fintype.prod_equiv (finCongr hcard.symm) _ _ (fun _ => rfl)).trans hQprod

end Conv

/- An unramified extension has the expected discriminant: if the different of `L / k` is
trivial, then `|d_L| = |d_k| ^ [L : k]`. -/
theorem natAbs_discr_of_differentIdeal_eq_top {k L : Type*} [Field k] [NumberField k] [Field L]
    [NumberField L] [Algebra k L] (h : differentIdeal (𝓞 k) (𝓞 L) = ⊤) :
    (discr L).natAbs = (discr k).natAbs ^ finrank k L := by
  rw [NumberField.natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow k (𝓞 k) L (𝓞 L),
    h, Ideal.absNorm_top, one_mul]

/- Splitting in a tower. If `q` splits completely in `k` and every prime of `k` above `q`
splits completely in `L / k`, then `q` splits completely in `L`. -/
private theorem splits_completely_trans {k L : Type*} [Field k] [NumberField k] [Field L]
    [NumberField L]
    [Algebra k L] (q : ℕ) (hq : q ≠ 0) (P : Fin (finrank ℚ k) → Ideal (𝓞 k))
    (hP : ∀ j, (P j).IsPrime) (hinj : Function.Injective P)
    (hprod : ∏ j, P j = Ideal.span {(q : 𝓞 k)}) (hsplit : ∀ j, SplitsCompletelyIn L (P j)) :
    ∃ Q : Fin (finrank ℚ L) → Ideal (𝓞 L), (∀ j, (Q j).IsPrime) ∧ Function.Injective Q ∧
      ∏ j, Q j = Ideal.span {(q : 𝓞 L)} := by
  classical
  choose Q hQp hQinj hQprod using hsplit
  have hspan : Ideal.span {(q : 𝓞 k)} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact_mod_cast hq
  have hP0 : ∀ j, P j ≠ ⊥ := by
    intro j h
    apply hspan
    rw [← hprod, ← Ideal.zero_eq_bot]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by rw [h, Ideal.zero_eq_bot])
  have hmax : ∀ j, (P j).IsMaximal := fun j => by
    have := hP j
    exact Ideal.isMaximal_of_isPrime_of_ne_bot (P j) (hP0 j)
  have hle : ∀ j l, P j ≤ (Q j l).comap (algebraMap (𝓞 k) (𝓞 L)) := by
    intro j l
    rw [← Ideal.map_le_iff_le_comap, ← hQprod j]
    exact Ideal.le_of_dvd (Finset.dvd_prod_of_mem _ (Finset.mem_univ l))
  set Q' : Fin (finrank ℚ k) × Fin (finrank k L) → Ideal (𝓞 L) := fun x => Q x.1 x.2 with hQ'
  have hQ'inj : Function.Injective Q' := by
    rintro ⟨j, l⟩ ⟨j', l'⟩ h
    simp only [hQ'] at h
    by_cases hjj : j = j'
    · subst hjj
      rw [hQinj j h]
    · exfalso
      have h1 := hle j l
      have h2 := hle j' l'
      rw [← h] at h2
      have htop : P j ⊔ P j' = ⊤ := (hmax j).coprime_of_ne (hmax j') (hinj.ne hjj)
      have : (Q j l).comap (algebraMap (𝓞 k) (𝓞 L)) = ⊤ := by
        rw [eq_top_iff, ← htop]
        exact sup_le h1 h2
      exact (Ideal.comap_isPrime (algebraMap (𝓞 k) (𝓞 L)) (Q j l) (H := hQp j l)).ne_top this
  have hcard : finrank ℚ k * finrank k L = finrank ℚ L := Module.finrank_mul_finrank ℚ k L
  set e : Fin (finrank ℚ L) ≃ Fin (finrank ℚ k) × Fin (finrank k L) :=
    (finCongr hcard.symm).trans finProdFinEquiv.symm with he
  refine ⟨Q' ∘ e, fun x => hQp _ _, hQ'inj.comp e.injective, ?_⟩
  rw [Fintype.prod_equiv e (Q' ∘ e) Q' (fun x => rfl), Fintype.prod_prod_type]
  simp only [hQ']
  rw [Finset.prod_congr rfl (fun j _ => hQprod j)]
  have h := map_prod (Ideal.mapHom (algebraMap (𝓞 k) (𝓞 L))) (fun j => P j) Finset.univ
  simp only [Ideal.mapHom_apply] at h
  rw [← h, hprod, Ideal.map_span, Set.image_singleton, map_natCast]

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

private theorem Split.factor {v : PrimeAt K} (hv : Split L v) : SplitsCompletelyIn L v.asIdeal := by
  apply splitsCompletely_of_stabilizer v.asIdeal v.ne_bot
  intro P hP ho
  let w : PrimeAt L := ⟨P, hP, Ideal.ne_bot_of_mem_primesOver v.ne_bot ⟨hP, ho⟩⟩
  have hw := (over_iff v w).mpr ho
  exact (split_iff w).mp (by rw [hw]; exact hv)

theorem marked_factor [IsGalois ℚ K] {q : ℕ} (hq : q.Prime)
    (hs : Split K (rationalPrime q hq))
    (hl : ∀ w : PrimeAt K, below ℚ w = rationalPrime q hq → Split L w) :
    ∃ P : Fin (finrank ℚ L) → Ideal (𝓞 L), (∀ j, (P j).IsPrime) ∧ Function.Injective P ∧
      ∏ j, P j = Ideal.span {(q : 𝓞 L)} := by
  obtain ⟨P, hP, hi, he⟩ := hs.factor
  have h₀ := Ideal.map_ne_bot_of_ne_bot (S := 𝓞 K) (rationalPrime q hq).ne_bot
  have he' : ∏ j, P j = Ideal.span {(q : 𝓞 K)} := by
    rw [he, show (rationalPrime q hq).asIdeal = Ideal.span {(q : 𝓞 ℚ)} from rfl,
      Ideal.map_span, Set.image_singleton, map_natCast]
  refine splits_completely_trans q hq.ne_zero P hP hi he' fun j => ?_
  have hdiv : P j ∣ (rationalPrime q hq).asIdeal.map (algebraMap (𝓞 ℚ) (𝓞 K)) :=
    he ▸ Finset.dvd_prod_of_mem P (mem_univ j)
  have hp : P j ≠ ⊥ := by
    intro h
    rw [h, ← Ideal.zero_eq_bot, zero_dvd_iff] at hdiv
    exact h₀ hdiv
  let w : PrimeAt K := ⟨P j, hP j, hp⟩
  have hw : below ℚ w = rationalPrime q hq := (over_iff _ _).mpr
    ((Ideal.liesOver_iff_dvd_map w.isPrime.ne_top).mpr hdiv)
  exact (hl w hw).factor

end NumberField.QuadraticTower.Internal
