/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.UnitDistance.Conjugates

/-!
# An exponential bound on the class number in bounded root discriminant
-/

@[expose] public section

open NumberField Module Finset
open scoped Pointwise ComplexConjugate

namespace UnitDistanceConstruction.Internal

section ClassNumberBound

open UniqueFactorizationMonoid NumberField.InfinitePlace
open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

theorem absNorm_span_natCast (m : ℕ) :
    Ideal.absNorm (Ideal.span {(m : 𝓞 K)}) = m ^ finrank ℚ K := by
  rw [Ideal.absNorm_span_singleton,
    show ((m : 𝓞 K)) = algebraMap ℤ (𝓞 K) (m : ℤ) by simp, Algebra.norm_algebraMap,
    RingOfIntegers.rank]
  simp

theorem two_le_absNorm_of_isPrime {P : Ideal (𝓞 K)} (hP : P.IsPrime) (hP0 : P ≠ ⊥) :
    2 ≤ Ideal.absNorm P := by
  have h1 : Ideal.absNorm P ≠ 1 := fun h => hP.ne_top (Ideal.absNorm_eq_one_iff.mp h)
  have h0 : Ideal.absNorm P ≠ 0 := fun h => hP0 (Ideal.absNorm_eq_zero_iff.mp h)
  omega

/- At most `[K : ℚ]` prime ideals have a given norm. -/
private theorem card_filter_absNorm_eq_le (Ps : Finset (Ideal (𝓞 K)))
    (hPs : ∀ P ∈ Ps, P.IsPrime ∧ P ≠ ⊥) (m : ℕ) (hm : 2 ≤ m) :
    #(Ps.filter fun P => Ideal.absNorm P = m) ≤ finrank ℚ K := by
  classical
  set Qs := Ps.filter fun P => Ideal.absNorm P = m with hQs
  have hmax : ∀ P ∈ Qs, P.IsMaximal := fun P hP => by
    have h := hPs P (Finset.mem_filter.mp hP).1
    have := h.1
    exact Ideal.isMaximal_of_isPrime_of_ne_bot P h.2
  have hdvd : ∏ P ∈ Qs, P ∣ Ideal.span {(m : 𝓞 K)} := by
    apply Finset.prod_dvd_of_coprime
    · intro P hP Q hQ hne
      exact Ideal.isCoprime_iff_sup_eq.mpr ((hmax P hP).coprime_of_ne (hmax Q hQ) hne)
    · intro P hP
      rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
      have := Ideal.absNorm_mem P
      rwa [(Finset.mem_filter.mp hP).2] at this
  have hnorm := map_dvd Ideal.absNorm hdvd
  rw [map_prod, Finset.prod_congr rfl (fun P hP => (Finset.mem_filter.mp hP).2),
    Finset.prod_const, absNorm_span_natCast] at hnorm
  exact (Nat.pow_dvd_pow_iff_le_right (by omega)).mp hnorm

/- The prime ideals contribute at most `[K : ℚ]` to `∑ N(P)⁻²`. -/
private theorem sum_inv_sq_absNorm_prime_le (Ps : Finset (Ideal (𝓞 K)))
    (hPs : ∀ P ∈ Ps, P.IsPrime ∧ P ≠ ⊥) :
    ∑ P ∈ Ps, ((Ideal.absNorm P : ℝ) ^ 2)⁻¹ ≤ finrank ℚ K := by
  classical
  have h2 : ∀ P ∈ Ps, 2 ≤ Ideal.absNorm P := fun P hP =>
    two_le_absNorm_of_isPrime (hPs P hP).1 (hPs P hP).2
  set t := Ps.image Ideal.absNorm with ht
  rw [← Finset.sum_fiberwise_of_maps_to (g := Ideal.absNorm) (t := t)
    (fun P hP => Finset.mem_image_of_mem _ hP)]
  have hfib : ∀ m ∈ t, ∑ P ∈ Ps with Ideal.absNorm P = m, ((Ideal.absNorm P : ℝ) ^ 2)⁻¹ =
      (#(Ps.filter fun P => Ideal.absNorm P = m) : ℝ) * ((m : ℝ) ^ 2)⁻¹ := by
    intro m _
    rw [Finset.sum_congr rfl (fun P hP => by rw [(Finset.mem_filter.mp hP).2]),
      Finset.sum_const, nsmul_eq_mul]
  rw [Finset.sum_congr rfl hfib]
  have ht2 : ∀ m ∈ t, 2 ≤ m := by
    intro m hm
    obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hm
    exact h2 P hP
  calc ∑ m ∈ t, (#(Ps.filter fun P => Ideal.absNorm P = m) : ℝ) * ((m : ℝ) ^ 2)⁻¹
      ≤ ∑ m ∈ t, (finrank ℚ K : ℝ) * ((m : ℝ) ^ 2)⁻¹ := by
        refine Finset.sum_le_sum fun m hm => ?_
        gcongr
        exact_mod_cast card_filter_absNorm_eq_le Ps hPs m (ht2 m hm)
    _ = (finrank ℚ K : ℝ) * ∑ m ∈ t, ((m : ℝ) ^ 2)⁻¹ := by rw [Finset.mul_sum]
    _ ≤ (finrank ℚ K : ℝ) * 1 := by
        gcongr
        obtain ⟨L, hL⟩ : ∃ L : ℕ, ∀ m ∈ t, m < L := ⟨t.sup id + 1, fun m hm =>
          Nat.lt_succ_of_le (Finset.le_sup (f := id) hm)⟩
        calc ∑ m ∈ t, ((m : ℝ) ^ 2)⁻¹ ≤ ∑ m ∈ Finset.Ioo 1 L, ((m : ℝ) ^ 2)⁻¹ := by
              refine Finset.sum_le_sum_of_subset_of_nonneg (fun m hm => ?_)
                (fun _ _ _ => by positivity)
              exact Finset.mem_Ioo.mpr ⟨by have := ht2 m hm; omega, hL m hm⟩
          _ ≤ 2 / ((1 : ℕ) + 1) := sum_Ioo_inv_sq_le 1 L
          _ = 1 := by norm_num
    _ = finrank ℚ K := mul_one _

private theorem geom_sum_le_exp {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) (V : ℕ) :
    ∑ k ∈ Finset.range V, x ^ k ≤ Real.exp (2 * x) := by
  have h1 : x < 1 := by linarith
  calc ∑ k ∈ Finset.range V, x ^ k = ∑ k ∈ Finset.Ico 0 V, x ^ k := by
        rw [Finset.range_eq_Ico]
    _ ≤ x ^ 0 / (1 - x) := geom_sum_Ico_le_of_lt_one hx0 h1
    _ ≤ Real.exp (2 * x) := by
        rw [pow_zero, div_le_iff₀ (by linarith)]
        have := Real.add_one_le_exp (2 * x)
        nlinarith

/- Euler-product bound. For every finite set `S` of nonzero ideals of the ring of integers
of `K`, `∑_{I ∈ S} N(I)⁻² ≤ e ^ (2 [K : ℚ])`. -/
private theorem sum_inv_sq_absNorm_le (S : Finset (Ideal (𝓞 K))) (hS : ∀ I ∈ S, I ≠ ⊥) :
    ∑ I ∈ S, ((Ideal.absNorm I : ℝ) ^ 2)⁻¹ ≤ Real.exp 2 ^ finrank ℚ K := by
  classical
  set Ps := S.biUnion fun I => (normalizedFactors I).toFinset with hPs_def
  have hPs : ∀ P ∈ Ps, P.IsPrime ∧ P ≠ ⊥ := by
    intro P hP
    obtain ⟨I, _, hPI⟩ := Finset.mem_biUnion.mp hP
    have hpr := prime_of_normalized_factor P (Multiset.mem_toFinset.mp hPI)
    exact ⟨Ideal.isPrime_of_prime hpr, hpr.ne_zero⟩
  have hsub : ∀ I ∈ S, (normalizedFactors I).toFinset ⊆ Ps := fun I hI =>
    Finset.subset_biUnion_of_mem (fun I => (normalizedFactors I).toFinset) hI
  set w : Ideal (𝓞 K) → ℝ := fun P => ((Ideal.absNorm P : ℝ) ^ 2)⁻¹ with hw_def
  have hw0 : ∀ P, 0 ≤ w P := fun P => by positivity
  have hw4 : ∀ P ∈ Ps, w P ≤ 1 / 2 := by
    intro P hP
    have h2 : (2 : ℝ) ≤ Ideal.absNorm P := by
      exact_mod_cast two_le_absNorm_of_isPrime (hPs P hP).1 (hPs P hP).2
    rw [hw_def]
    simp only
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    nlinarith
  set V := ∑ I ∈ S, Multiset.card (normalizedFactors I) with hV
  let c : Ideal (𝓞 K) → (Ps → ℕ) := fun I P => Multiset.count (P : Ideal (𝓞 K))
    (normalizedFactors I)
  have hc_inj : Set.InjOn c S := by
    intro I hI J hJ hIJ
    have hnf : normalizedFactors I = normalizedFactors J := by
      ext Q
      by_cases hQ : Q ∈ Ps
      · exact congrFun hIJ ⟨Q, hQ⟩
      · have hI' : Q ∉ normalizedFactors I := fun h =>
          hQ (hsub I hI (Multiset.mem_toFinset.mpr h))
        have hJ' : Q ∉ normalizedFactors J := fun h =>
          hQ (hsub J hJ (Multiset.mem_toFinset.mpr h))
        rw [Multiset.count_eq_zero.mpr hI', Multiset.count_eq_zero.mpr hJ']
    rw [← Ideal.prod_normalizedFactors_eq_self (hS I hI),
      ← Ideal.prod_normalizedFactors_eq_self (hS J hJ), hnf]
  have hc_mem : ∀ I ∈ S, c I ∈ Fintype.piFinset (fun _ : Ps => Finset.range (V + 1)) := by
    intro I hI
    refine Fintype.mem_piFinset.mpr fun P => Finset.mem_range.mpr (Nat.lt_succ_of_le ?_)
    exact (Multiset.count_le_card _ _).trans
      (Finset.single_le_sum (f := fun I => Multiset.card (normalizedFactors I))
        (fun _ _ => Nat.zero_le _) hI)
  have hc_w : ∀ I ∈ S, ((Ideal.absNorm I : ℝ) ^ 2)⁻¹ = ∏ P : Ps, w P ^ c I P := by
    intro I hI
    have hN : Ideal.absNorm I = ∏ P ∈ Ps, Ideal.absNorm P ^ Multiset.count P
        (normalizedFactors I) := by
      conv_lhs => rw [← Ideal.prod_normalizedFactors_eq_self (hS I hI)]
      rw [map_multiset_prod, Finset.prod_multiset_map_count]
      refine Finset.prod_subset (hsub I hI) fun P _ hP => ?_
      rw [Multiset.count_eq_zero.mpr (fun h => hP (Multiset.mem_toFinset.mpr h)), pow_zero]
    rw [hN, ← Finset.prod_coe_sort Ps]
    push_cast
    rw [← Finset.prod_pow, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun P _ => ?_
    simp only [hw_def, c]
    rw [inv_pow]
    congr 1
    exact pow_right_comm _ _ _
  calc ∑ I ∈ S, ((Ideal.absNorm I : ℝ) ^ 2)⁻¹ = ∑ I ∈ S, ∏ P : Ps, w P ^ c I P :=
        Finset.sum_congr rfl hc_w
    _ = ∑ f ∈ S.image c, ∏ P : Ps, w P ^ f P :=
        (Finset.sum_image (f := fun f => ∏ P : Ps, w P ^ f P) hc_inj).symm
    _ ≤ ∑ f ∈ Fintype.piFinset (fun _ : Ps => Finset.range (V + 1)), ∏ P : Ps, w P ^ f P := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ =>
          Finset.prod_nonneg fun P _ => pow_nonneg (hw0 P) _
        intro f hf
        obtain ⟨I, hI, rfl⟩ := Finset.mem_image.mp hf
        exact hc_mem I hI
    _ = ∏ P : Ps, ∑ k ∈ Finset.range (V + 1), w P ^ k :=
        (Finset.prod_univ_sum (fun _ : Ps => Finset.range (V + 1)) fun P k => w P ^ k).symm
    _ ≤ ∏ P : Ps, Real.exp (2 * w P) := by
        refine Finset.prod_le_prod₀ (fun P _ => Finset.sum_nonneg fun k _ => pow_nonneg (hw0 P) k)
          fun P _ => geom_sum_le_exp (hw0 P) (hw4 P P.2) (V + 1)
    _ = Real.exp (2 * ∑ P ∈ Ps, w P) := by
        rw [← Real.exp_sum, Finset.mul_sum, ← Finset.sum_coe_sort Ps]
    _ ≤ Real.exp (2 * finrank ℚ K) := by
        gcongr
        exact sum_inv_sq_absNorm_prime_le Ps hPs
    _ = Real.exp 2 ^ finrank ℚ K := by
        rw [← Real.exp_nat_mul]; ring_nf

/- Class-number bound from the Minkowski bound. The class number of a number field `K` of
degree `n` is at most `M_K ^ 2 * e ^ (2 n)`, where `M_K` is the Minkowski bound. -/
private theorem classNumber_le_minkowskiBound_sq :
    (classNumber K : ℝ) ≤ ((4 / Real.pi) ^ nrComplexPlaces K * ((finrank ℚ K).factorial /
      (finrank ℚ K : ℝ) ^ (finrank ℚ K) * Real.sqrt |(discr K : ℝ)|)) ^ 2 *
      Real.exp 2 ^ finrank ℚ K := by
  classical
  set M : ℝ := (4 / Real.pi) ^ nrComplexPlaces K * ((finrank ℚ K).factorial /
      (finrank ℚ K : ℝ) ^ (finrank ℚ K) * Real.sqrt |(discr K : ℝ)|) with hM
  have hex : ∀ C : ClassGroup (𝓞 K), ∃ I : (Ideal (𝓞 K))⁰, ClassGroup.mk0 I = C ∧
      (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ M := by
    intro C
    obtain ⟨I, hI, hIn⟩ := exists_ideal_in_class_of_norm_le C
    exact ⟨I, hI, by simpa [hM] using hIn⟩
  choose I hI hIn using hex
  set S := Finset.univ.image fun C : ClassGroup (𝓞 K) => (I C : Ideal (𝓞 K)) with hS
  have hinj : Function.Injective fun C : ClassGroup (𝓞 K) => (I C : Ideal (𝓞 K)) := by
    intro C D hCD
    have : I C = I D := Subtype.ext hCD
    rw [← hI C, ← hI D, this]
  have hcard : #S = classNumber K := by
    rw [hS, Finset.card_image_of_injective _ hinj, Finset.card_univ]
    rfl
  have hS0 : ∀ J ∈ S, J ≠ ⊥ := by
    intro J hJ
    obtain ⟨C, -, rfl⟩ := Finset.mem_image.mp hJ
    exact nonZeroDivisors.coe_ne_zero (I C)
  have hle : ∀ J ∈ S, (1 : ℝ) ≤ M ^ 2 * ((Ideal.absNorm J : ℝ) ^ 2)⁻¹ := by
    intro J hJ
    obtain ⟨C, -, rfl⟩ := Finset.mem_image.mp hJ
    have h1 : (1 : ℝ) ≤ Ideal.absNorm (I C : Ideal (𝓞 K)) := by
      have : Ideal.absNorm (I C : Ideal (𝓞 K)) ≠ 0 := fun h =>
        nonZeroDivisors.coe_ne_zero (I C) (Ideal.absNorm_eq_zero_iff.mp h)
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr this
    rw [← div_eq_mul_inv, one_le_div (by positivity)]
    exact pow_le_pow_left₀ (by linarith) (hIn C) 2
  calc (classNumber K : ℝ) = ∑ J ∈ S, (1 : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one, hcard]
    _ ≤ ∑ J ∈ S, M ^ 2 * ((Ideal.absNorm J : ℝ) ^ 2)⁻¹ := Finset.sum_le_sum hle
    _ = M ^ 2 * ∑ J ∈ S, ((Ideal.absNorm J : ℝ) ^ 2)⁻¹ := by rw [Finset.mul_sum]
    _ ≤ M ^ 2 * Real.exp 2 ^ finrank ℚ K := by
        gcongr
        exact sum_inv_sq_absNorm_le S hS0

end ClassNumberBound

/- Class number from a root-discriminant bound. If `|d_K| ≤ R ^ [K : ℚ]`, then
`h(K) ≤ (4 e² R / π) ^ [K : ℚ]`. -/
theorem classNumber_le_of_abs_discr_le {K : Type*} [Field K] [NumberField K] {R : ℝ}
    (hd : |(discr K : ℝ)| ≤ R ^ finrank ℚ K) :
    (classNumber K : ℝ) ≤ (4 * Real.exp 2 * R / Real.pi) ^ finrank ℚ K := by
  have h := classNumber_le_minkowskiBound_sq (K := K)
  set n := finrank ℚ K with hn
  have hpi : 1 ≤ 4 / Real.pi := by
    rw [le_div_iff₀ Real.pi_pos]
    linarith [Real.pi_le_four]
  have hr : 2 * NumberField.InfinitePlace.nrComplexPlaces K ≤ n := by
    have := NumberField.InfinitePlace.card_add_two_mul_card_eq_rank K
    omega
  have hn1 : 0 < n := Module.finrank_pos
  have hfact : ((n.factorial : ℝ) / (n : ℝ) ^ n) ≤ 1 := by
    rw [div_le_one (pow_pos (by exact_mod_cast hn1) n)]
    exact_mod_cast Nat.factorial_le_pow n
  have hfact0 : 0 ≤ ((n.factorial : ℝ) / (n : ℝ) ^ n) := by positivity
  refine h.trans ?_
  calc ((4 / Real.pi) ^ NumberField.InfinitePlace.nrComplexPlaces K * ((n.factorial : ℝ) /
        (n : ℝ) ^ n * Real.sqrt |(discr K : ℝ)|)) ^ 2 * Real.exp 2 ^ n
      ≤ ((4 / Real.pi) ^ n * (1 * R ^ n)) * Real.exp 2 ^ n := by
        gcongr
        rw [mul_pow, mul_pow, ← pow_mul, Real.sq_sqrt (abs_nonneg _)]
        have e1 : (4 / Real.pi) ^ (NumberField.InfinitePlace.nrComplexPlaces K * 2) ≤
            (4 / Real.pi) ^ n := pow_le_pow_right₀ hpi (by omega)
        have e2 : ((n.factorial : ℝ) / (n : ℝ) ^ n) ^ 2 ≤ 1 := pow_le_one₀ hfact0 hfact
        exact mul_le_mul e1 (mul_le_mul e2 hd (abs_nonneg _) zero_le_one) (by positivity)
          (by positivity)
    _ = (4 * Real.exp 2 * R / Real.pi) ^ n := by
        rw [one_mul, ← mul_pow, ← mul_pow]
        congr 1
        ring

/- CM fields of unbounded degree and bounded root discriminant (`|d_K| ≤ R ^ [K : ℚ]`) in which
every prime of a fixed finite set `T` splits completely, written as conjugate pairs of distinct
prime ideals, with `(4 e² R / π) ^ 2 < 2 ^ #T`. -/
def RdSplitCMFamily : Prop :=
  ∃ (T : Finset ℕ) (R : ℝ), (∀ q ∈ T, q.Prime) ∧ 0 < R ∧
    (4 * Real.exp 2 * R / Real.pi) ^ 2 < 2 ^ #T ∧
    ∀ N : ℕ, ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : IsCMField K) (m : ℕ),
      N ≤ finrank ℚ K ∧ 2 * m = finrank ℚ K ∧ |(discr K : ℝ)| ≤ R ^ finrank ℚ K ∧
      ∀ q ∈ T, ∃ P : Fin m → Ideal (𝓞 K), (∀ i, (P i).IsPrime) ∧ Function.Injective P ∧
        (∀ i j, P i ≠ conjIdeal (P j)) ∧
        ∏ i, P i * conjIdeal (P i) = Ideal.span {(q : 𝓞 K)}

theorem splitCMFamily_of_rdSplitCMFamily (h : RdSplitCMFamily) : SplitCMFamily := by
  obtain ⟨T, R, hTp, hR, hRT, hK⟩ := h
  refine ⟨T, 4 * Real.exp 2 * R / Real.pi, hTp, by positivity, hRT, fun N => ?_⟩
  obtain ⟨K, _, _, _, m, hN, hm, hd, hP⟩ := hK N
  exact ⟨K, inferInstance, inferInstance, inferInstance, m, hN, hm,
    classNumber_le_of_abs_discr_le hd, hP⟩

end UnitDistanceConstruction.Internal
