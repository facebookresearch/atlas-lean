/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib

/-!
# Systems of parameters in local rings of large depth

In a Noetherian local ring, if a finitely generated module `M` admits an `M`-regular sequence of
length `k` in the maximal ideal, then any `k` elements of the maximal ideal that cut `M` down to a
module supported at the closed point form an `M`-regular sequence.

## Main results

* `isRegular_of_isRegular_of_support`: a system of parameters of a module with a regular
  sequence of the same length is a regular sequence.
-/

@[expose] public section
open MvPolynomial RingTheory.Sequence IsLocalRing

attribute [local instance] MvPolynomial.gradedAlgebra

namespace MathlibExt.AlgebraicGeometry.Bezout

/-! ### Auxiliary lemmas -/

section Auxiliary

open Pointwise CategoryTheory Abelian

universe u v

/-- If `x` is a nonzerodivisor on `M` in the maximal ideal and `P` is an associated prime of `M`,
then some associated prime of `M / x M` contains both `P` and `x`. -/
private lemma exists_associatedPrime_quotSMulTop {R : Type*} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] {M : Type*} [AddCommGroup M] [Module R M] [Module.Finite R M]
    {x : R} (hx : IsSMulRegular M x) (hxm : x ∈ maximalIdeal R) {P : Ideal R}
    (hP : P ∈ associatedPrimes R M) :
    ∃ Q ∈ associatedPrimes R (QuotSMulTop x M), P ≤ Q ∧ x ∈ Q := by
  obtain ⟨hPp, m₀, hm₀⟩ := (isAssociatedPrime_iff (R := R)).mp hP
  set H : Submodule R M := Submodule.torsionBySet R M P
  have hm₀H : m₀ ∈ H := by
    rw [Submodule.mem_torsionBySet_iff]
    rintro ⟨a, ha⟩
    have : a ∈ (⊥ : Submodule R M).colon {m₀} := hm₀ ▸ ha
    simpa [Submodule.mem_colon_singleton] using this
  have hm₀ne : m₀ ≠ 0 := by
    rintro rfl
    apply hPp.ne_top
    rw [hm₀, Ideal.eq_top_iff_one, Submodule.mem_colon_singleton]
    simp
  have hH : ¬ H ≤ x • (⊤ : Submodule R M) := by
    intro hle
    have hle' : H ≤ Ideal.span {x} • H := by
      intro φ hφ
      obtain ⟨m, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp (hle hφ)
      have hm : m ∈ H := by
        rw [Submodule.mem_torsionBySet_iff] at hφ ⊢
        intro a
        apply isSMulRegular_iff_right_eq_zero_of_smul.mp hx
        rw [smul_comm]
        exact hφ a
      rw [Submodule.ideal_span_singleton_smul]
      exact Submodule.smul_mem_pointwise_smul m x H hm
    have hbot := Submodule.eq_bot_of_le_smul_of_le_jacobson (Ideal.span {x}) H
      (IsNoetherian.noetherian H) hle' (by
        rw [Ideal.span_le, Set.singleton_subset_iff, ringJacobson_eq_maximalIdeal]
        exact hxm)
    rw [hbot] at hm₀H
    exact hm₀ne ((Submodule.mem_bot R).mp hm₀H)
  obtain ⟨φ, hφH, hφ⟩ := Set.not_subset.mp hH
  have hne : (Submodule.Quotient.mk φ : QuotSMulTop x M) ≠ 0 := by
    rwa [ne_eq, Submodule.Quotient.mk_eq_zero]
  obtain ⟨Q, hQ, hle⟩ := exists_le_isAssociatedPrime_of_isNoetherianRing R _ hne
  refine ⟨Q, hQ, fun p hp => hle ?_, hle ?_⟩
  · rw [Submodule.mem_colon_singleton, Submodule.mem_bot, ← Submodule.Quotient.mk_smul,
      Submodule.Quotient.mk_eq_zero]
    rw [(Submodule.mem_torsionBySet_iff _ _).mp hφH ⟨p, hp⟩]
    exact zero_mem _
  · rw [Submodule.mem_colon_singleton, Submodule.mem_bot, ← Submodule.Quotient.mk_smul,
      Submodule.Quotient.mk_eq_zero]
    exact Submodule.smul_mem_pointwise_smul φ x ⊤ trivial

/-- The length of an `M`-regular sequence in the maximal ideal is at most the dimension of
`R / P` for every associated prime `P` of `M`. -/
private lemma length_le_coheight {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (rs : List R) : ∀ {M : Type*} [AddCommGroup M] [Module R M] [Module.Finite R M],
    IsRegular M rs → (∀ r ∈ rs, r ∈ maximalIdeal R) → ∀ (P : Ideal R)
    (hP : P ∈ associatedPrimes R M),
    (rs.length : ℕ∞) ≤ Order.coheight (⟨P, hP.isPrime⟩ : PrimeSpectrum R) := by
  induction rs with
  | nil => intros; simp
  | cons x rs ih =>
    intro M _ _ _ hreg hrm P hP
    rw [isRegular_cons_iff] at hreg
    obtain ⟨hx, hreg'⟩ := hreg
    have hxm : x ∈ maximalIdeal R := hrm x List.mem_cons_self
    obtain ⟨Q, hQ, hPQ, hxQ⟩ := exists_associatedPrime_quotSMulTop hx hxm hP
    have hxP : x ∉ P := by
      intro hxP
      obtain ⟨-, m₀, hm₀⟩ := (isAssociatedPrime_iff (R := R)).mp hP
      have h1 : x • m₀ = 0 := by
        have : x ∈ (⊥ : Submodule R M).colon {m₀} := hm₀ ▸ hxP
        simpa [Submodule.mem_colon_singleton] using this
      have h2 := isSMulRegular_iff_right_eq_zero_of_smul.mp hx m₀ h1
      apply hP.isPrime.ne_top
      rw [hm₀, h2, Ideal.eq_top_iff_one, Submodule.mem_colon_singleton]
      simp
    have hlt : (⟨P, hP.isPrime⟩ : PrimeSpectrum R) < ⟨Q, hQ.isPrime⟩ := by
      rw [← PrimeSpectrum.asIdeal_lt_asIdeal]
      exact lt_of_le_of_ne hPQ (by rintro rfl; exact hxP hxQ)
    have h1 := ih hreg' (fun r hr => hrm r (List.mem_cons_of_mem _ hr)) Q hQ
    have h2 := Order.coheight_add_one_le hlt
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    exact (add_le_add h1 (le_refl 1)).trans h2

/-- For a prime `P`, the coheight of `P` in the prime spectrum is the dimension of `R / P`. -/
private lemma coheight_eq_ringKrullDim_quotient {R : Type*} [CommRing R] (P : Ideal R)
    [hP : P.IsPrime] :
    (Order.coheight (⟨P, hP⟩ : PrimeSpectrum R) : WithBot ℕ∞) = ringKrullDim (R ⧸ P) := by
  have : PrimeSpectrum.zeroLocus (P : Set R) = Set.Ici ⟨P, hP⟩ := by
    ext q
    simp [PrimeSpectrum.mem_zeroLocus, ← PrimeSpectrum.asIdeal_le_asIdeal]
  rw [ringKrullDim_quotient, Order.coheight_eq_krullDim_Ici, this]

/-- If `P` is an associated prime of `M` containing `y`, and `M / (y, ys) M` is supported at the
closed point only, then the dimension of `R / P` is at most the length of `ys`. -/
private lemma coheight_le_length {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    {M : Type*} [AddCommGroup M] [Module R M] [Module.Finite R M] (y : R) (ys : List R)
    (hym : ∀ z ∈ ys, z ∈ maximalIdeal R)
    (hsupp : Module.support R (M ⧸ (Ideal.ofList (y :: ys)) • (⊤ : Submodule R M)) ⊆
      {closedPoint R})
    (P : Ideal R) (hP : P ∈ associatedPrimes R M) (hyP : y ∈ P) :
    Order.coheight (⟨P, hP.isPrime⟩ : PrimeSpectrum R) ≤ ys.length := by
  classical
  have := hP.isPrime
  let f := Ideal.Quotient.mk P
  have hf : Function.Surjective f := Ideal.Quotient.mk_surjective
  have : IsLocalRing (R ⧸ P) := IsLocalRing.of_surjective' f hf
  have hcomap : (maximalIdeal (R ⧸ P)).comap f = maximalIdeal R :=
    IsLocalRing.eq_maximalIdeal (Ideal.comap_isMaximal_of_surjective f hf)
  let s : Finset (R ⧸ P) := (ys.map f).toFinset
  have hmin : maximalIdeal (R ⧸ P) ∈ (Ideal.span (s : Set (R ⧸ P))).minimalPrimes := by
    refine ⟨⟨inferInstance, ?_⟩, fun q ⟨hq, hsq⟩ _ => ?_⟩
    · rw [Ideal.span_le]
      intro a ha
      simp only [s, List.coe_toFinset, List.mem_map, Set.mem_ofPred_eq] at ha
      obtain ⟨r, hr, rfl⟩ := ha
      have : r ∈ (maximalIdeal (R ⧸ P)).comap f := hcomap ▸ hym r hr
      exact this
    · have hmem : (⟨q.comap f, Ideal.comap_isPrime f q⟩ : PrimeSpectrum R) ∈
          Module.support R (M ⧸ (Ideal.ofList (y :: ys)) • (⊤ : Submodule R M)) := by
        rw [Module.support_quotient]
        refine ⟨?_, ?_⟩
        · rw [Module.mem_support_iff_of_finite]
          refine le_trans ?_ (show P ≤ q.comap f from ?_)
          · rw [← Submodule.annihilator_top]
            exact hP.annihilator_le
          · intro r hr
            change f r ∈ q
            rw [Ideal.Quotient.eq_zero_iff_mem.mpr hr]
            exact zero_mem _
        · rw [PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe, Ideal.ofList, Ideal.span_le]
          intro r hr
          rcases List.mem_cons.mp hr with rfl | hr
          · change f r ∈ q
            rw [Ideal.Quotient.eq_zero_iff_mem.mpr hyP]
            exact zero_mem _
          · exact hsq (Ideal.subset_span (by
              simp only [s, SetLike.mem_coe]
              exact List.mem_dedup.2 (List.mem_map_of_mem hr)))
      have hcl := hsupp hmem
      rw [Set.mem_singleton_iff, PrimeSpectrum.ext_iff] at hcl
      have hcl' : q.comap f = maximalIdeal R := hcl
      intro a ha
      obtain ⟨r, rfl⟩ := hf a
      have : r ∈ q.comap f := by
        rw [hcl', ← hcomap]
        exact ha
      exact this
  have h1 := Ideal.height_le_card_of_mem_minimalPrimes_span_finset hmin
  have h2 := List.toFinset_card_le (ys.map f)
  have h3 := IsLocalRing.maximalIdeal_height_eq_ringKrullDim (R := R ⧸ P)
  rw [← coheight_eq_ringKrullDim_quotient] at h3
  have h4 : Order.coheight (⟨P, hP.isPrime⟩ : PrimeSpectrum R) =
      (maximalIdeal (R ⧸ P)).height := by
    exact_mod_cast h3.symm
  rw [h4]
  calc _ ≤ (s.card : ℕ∞) := h1
    _ ≤ ys.length := by simpa using h2

/-- If `y` is a nonzerodivisor in the maximal ideal on a module `M` admitting a regular sequence
of length `n + 1` in the maximal ideal, then `M / y M` admits one of length `n`. -/
private lemma exists_isRegular_quotSMulTop {R : Type u} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] {M : Type u} [AddCommGroup M] [Module R M] [Module.Finite R M]
    {y : R} (hy : IsSMulRegular M y) (hym : y ∈ maximalIdeal R) (n : ℕ) (xs : List R)
    (hxs : IsRegular M xs) (hxm : ∀ x ∈ xs, x ∈ maximalIdeal R) (hlen : xs.length = n + 1) :
    ∃ zs : List R, zs.length = n ∧ (∀ z ∈ zs, z ∈ maximalIdeal R) ∧
      IsRegular (QuotSMulTop y M) zs := by
  have : Nontrivial M := hxs.nontrivial
  have : Nontrivial (QuotSMulTop y M) := nontrivial_quotSMulTop_of_mem_maximalIdeal M hym
  have hlt : ∀ (L : Type u) [AddCommGroup L] [Module R L] [Module.Finite R L] [Nontrivial L],
      maximalIdeal R • (⊤ : Submodule R L) < ⊤ := fun L _ _ _ _ =>
    (Submodule.top_ne_ideal_smul_of_le_jacobson_annihilator
      (IsLocalRing.maximalIdeal_le_jacobson _)).lt_top'
  have t1 := (ModuleCat.exists_isRegular_tfae (maximalIdeal R) (n + 1) (ModuleCat.of R M)
    (hlt M)).out 4 2
  have h1 := t1.mp ⟨xs, hlen, hxm, hxs⟩
  have t2 := (ModuleCat.exists_isRegular_tfae (maximalIdeal R) n
    (ModuleCat.of R (QuotSMulTop y M)) (hlt _)).out 2 4
  refine t2.mp ?_
  intro i hi
  have hS := IsSMulRegular.smulShortComplex_shortExact (M := ModuleCat.of R M) hy
  have zero2 : Limits.IsZero (AddCommGrpCat.of
      (Ext (ModuleCat.of R (Shrink.{u} (R ⧸ maximalIdeal R))) (ModuleCat.of R M) i)) :=
    AddCommGrpCat.isZero_of_iff_subsingleton.mpr (h1 i (by omega))
  have zero1 : Limits.IsZero (AddCommGrpCat.of
      (Ext (ModuleCat.of R (Shrink.{u} (R ⧸ maximalIdeal R))) (ModuleCat.of R M) (i + 1))) :=
    AddCommGrpCat.isZero_of_iff_subsingleton.mpr (h1 (i + 1) (by omega))
  exact AddCommGrpCat.subsingleton_of_isZero <| ShortComplex.Exact.isZero_of_both_zeros
    (Ext.covariant_sequence_exact₃' _ hS i (i + 1) rfl)
    (zero2.eq_zero_of_src _) (zero1.eq_zero_of_tgt _)

/-- The main statement when the module lives in the universe of the ring. -/
private theorem isRegular_aux {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (ys : List R) : ∀ {M : Type u} [AddCommGroup M] [Module R M] [Module.Finite R M]
    (xs : List R), IsRegular M xs → (∀ x ∈ xs, x ∈ maximalIdeal R) → ys.length = xs.length →
    (∀ y ∈ ys, y ∈ maximalIdeal R) →
    Module.support R (M ⧸ (Ideal.ofList ys) • (⊤ : Submodule R M)) ⊆ {closedPoint R} →
    IsRegular M ys := by
  induction ys with
  | nil =>
    intro M _ _ _ xs hxs _ _ _ _
    have := hxs.nontrivial
    exact IsRegular.nil R M
  | cons y ys ih =>
    intro M _ _ _ xs hxs hxm hlen hym hsupp
    have hym' : y ∈ maximalIdeal R := hym y List.mem_cons_self
    have hys : ∀ z ∈ ys, z ∈ maximalIdeal R := fun z hz => hym z (List.mem_cons_of_mem _ hz)
    have hy : IsSMulRegular M y := by
      rw [isSMulRegular_iff_right_eq_zero_of_smul]
      intro m hm
      by_contra hne
      obtain ⟨P, hP, hle⟩ := exists_le_isAssociatedPrime_of_isNoetherianRing R m hne
      have hyP : y ∈ P := hle (Submodule.mem_colon_singleton.mpr (by simpa using hm))
      have hA := length_le_coheight xs hxs hxm P hP
      have hB := coheight_le_length y ys hys hsupp P hP hyP
      have := hA.trans hB
      rw [← hlen, List.length_cons] at this
      norm_cast at this
      omega
    obtain ⟨zs, hzlen, hzm, hzs⟩ :=
      exists_isRegular_quotSMulTop hy hym' ys.length xs hxs hxm (by simp [← hlen])
    refine (isRegular_cons_iff M y ys).mpr ⟨hy, ih zs hzs hzm hzlen.symm hys ?_⟩
    rw [← (Submodule.quotOfListConsSMulTopEquivQuotSMulTopInner M y ys).support_eq]
    exact hsupp

/-- The main statement with the module in an arbitrary universe. -/
private theorem isRegular_general {R : Type u} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] {M : Type v} [AddCommGroup M] [Module R M] [Module.Finite R M]
    (xs ys : List R) (hxs : IsRegular M xs) (hxm : ∀ x ∈ xs, x ∈ maximalIdeal R)
    (hlen : ys.length = xs.length) (hym : ∀ y ∈ ys, y ∈ maximalIdeal R)
    (hsupp : Module.support R (M ⧸ (Ideal.ofList ys) • (⊤ : Submodule R M)) ⊆
      {closedPoint R}) :
    IsRegular M ys := by
  have : Small.{u} M := Module.Finite.small.{u} R M
  let e := Shrink.linearEquiv.{u} R M
  rw [← e.isRegular_congr xs] at hxs
  rw [← e.isRegular_congr ys]
  refine isRegular_aux ys xs hxs hxm hlen hym ?_
  rw [Module.support_quotient, e.support_eq]
  rwa [Module.support_quotient] at hsupp

end Auxiliary

/-- **Systems of parameters are regular in the presence of a regular sequence.** Let $R$ be a
Noetherian local ring with maximal ideal $\mathfrak m$ and $M$ a finitely generated $R$-module.
Suppose $x_1, \dots, x_k \in \mathfrak m$ is an $M$-regular sequence and
$y_1, \dots, y_k \in \mathfrak m$ are $k$ elements such that $M / (y_1, \dots, y_k) M$ is supported
only at the closed point. Then $y_1, \dots, y_k$ is an $M$-regular sequence. -/
theorem isRegular_of_isRegular_of_support {R : Type*} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] {M : Type*} [AddCommGroup M] [Module R M] [Module.Finite R M]
    (xs ys : List R) (hxs : IsRegular M xs) (hxm : ∀ x ∈ xs, x ∈ maximalIdeal R)
    (hlen : ys.length = xs.length) (hym : ∀ y ∈ ys, y ∈ maximalIdeal R)
    (hsupp : Module.support R (M ⧸ (Ideal.ofList ys) • (⊤ : Submodule R M)) ⊆ {closedPoint R}) :
    IsRegular M ys :=
  isRegular_general xs ys hxs hxm hlen hym hsupp

end MathlibExt.AlgebraicGeometry.Bezout
