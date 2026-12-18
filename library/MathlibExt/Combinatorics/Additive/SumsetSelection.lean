/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.FieldTheory.Finite.Basic

/-!
# Small selections preserving a finite-field sumset

Ellenberg's theorem on covering a sumset by two one-sided sumsets.
The proof is adapted from the corresponding formalization of Jordan S. Ellenberg's
*Sumsets as unions of sumsets of subsets* (arXiv:1612.01929v1, Theorem 1).
It uses interpolation and a three-block delta polynomial.
-/

open scoped BigOperators Pointwise

namespace Finset

noncomputable section

private abbrev lowDegreeMonomialCount (q n : ℕ) : ℕ :=
  (Finset.univ.filter fun a : Fin n → Fin q =>
    3 * (∑ i, (a i).val) ≤ (q - 1) * n).card

open Classical in
private abbrev LowMonomial (q n : ℕ) :=
  {a : Fin n → Fin q // 3 * (∑ i, (a i).val) ≤ (q - 1) * n}

open Classical in
private def monomialValue {K : Type*} [CommMonoid K] {q n : ℕ}
    (a : Fin n → Fin q) (x : Fin n → K) : K :=
  ∏ i, x i ^ (a i).val

open Classical in
private lemma card_lowMonomial (q n : ℕ) :
    Fintype.card (LowMonomial q n) = lowDegreeMonomialCount q n := by
  simp [LowMonomial, lowDegreeMonomialCount, Fintype.card_subtype]

open Classical in
private lemma spanning_subset {K α J : Type*} [Field K] [Finite α] [Fintype J]
    (S : Finset α) (v : α → J → K) :
    ∃ S₀ : Finset α, S₀ ⊆ S ∧ S₀.card ≤ Fintype.card J ∧
      ∀ s ∈ S, v s ∈ Submodule.span K (v '' (S₀ : Set α)) := by
  let := Fintype.ofFinite α
  have hempty : LinearIndepOn K v (∅ : Set α) := by
    simp [LinearIndepOn]
  obtain ⟨B, hBS, _, hspan, hlin⟩ :=
    exists_linearIndepOn_extension hempty (Set.empty_subset (S : Set α))
  refine ⟨B.toFinset, ?_, ?_, ?_⟩
  · simpa using hBS
  · have hcard := hlin.fintype_card_le_finrank
    simpa [Module.finrank_fintype_fun_eq_card] using hcard
  · intro s hs
    simpa using hspan (Set.mem_image_of_mem v hs)

open Classical in
private lemma interpolation_subset {K α J : Type*} [Field K] [Finite α] [Fintype J]
    (S : Finset α) (v : α → J → K) :
    ∃ S₀ : Finset α, S₀ ⊆ S ∧ S₀.card ≤ Fintype.card J ∧
      ∀ s ∈ S, ∃ c : α → K,
        ∀ j, v s j = ∑ a ∈ S₀, c a * v a j := by
  obtain ⟨S₀, hsub, hcard, hspan⟩ := spanning_subset S v
  refine ⟨S₀, hsub, hcard, ?_⟩
  intro s hs
  obtain ⟨c, hc⟩ :=
    (Submodule.mem_span_image_finset_iff_exists_fun' K (v := v)).mp (hspan s hs)
  refine ⟨c, fun j => ?_⟩
  simpa using (congrFun hc j).symm

open Classical in
private def difference {K α M : Type*} [Field K] [AddCommGroup M] [Module K M]
    (A : Finset α) (c : α → K) (s : α) : (α → M) →ₗ[K] M :=
  (LinearMap.proj s : (α → M) →ₗ[K] M) -
    ∑ a ∈ A, c a • (LinearMap.proj a : (α → M) →ₗ[K] M)

open Classical in
private lemma difference_apply {K α M : Type*} [Field K] [AddCommGroup M] [Module K M]
    (A : Finset α) (c : α → K) (s : α) (f : α → M) :
    difference A c s f = f s - ∑ a ∈ A, c a • f a := by
  simp [difference]

open Classical in
private lemma difference_factor {K α M : Type*} [Field K] [AddCommGroup M] [Module K M]
    (A : Finset α) (c g : α → K) (s : α) (w : M) :
    difference A c s (fun a => g a • w) =
      (g s - ∑ a ∈ A, c a * g a) • w := by
  simp [difference_apply, sub_smul, Finset.sum_smul, mul_smul]

open Classical in
private lemma difference_apply_pi {K α β M : Type*} [Field K] [AddCommGroup M] [Module K M]
    (A : Finset α) (c : α → K) (s : α) (f : α → β → M) (b : β) :
    difference A c s f b = difference A c s (fun a => f a b) := by
  simp [difference_apply, Finset.sum_apply]

open Classical in
private lemma difference_eq_of_zero {K α M : Type*} [Field K] [AddCommGroup M] [Module K M]
    (A : Finset α) (c : α → K) (s : α) (f : α → M)
    (h : ∀ a ∈ A, f a = 0) : difference A c s f = f s := by
  rw [difference_apply, Finset.sum_eq_zero]
  · exact sub_zero _
  · intro a ha
    simp [h a ha]

open Classical in
private abbrev Variables (n : ℕ) := Fin n ⊕ (Fin n ⊕ Fin n)

open Classical in
private def polynomialTensor {K : Type*} [Field K] {n : ℕ}
    (W : Finset (Fin n → K)) :
    MvPolynomial (Variables n) K →ₗ[K]
      ((Fin n → K) → (Fin n → K) → W → K) where
  toFun P s t u := MvPolynomial.eval (Sum.elim s (Sum.elim t u.val)) P
  map_add' P Q := by
    ext s t u
    simp
  map_smul' c P := by
    ext s t u
    simp

open Classical in
private lemma polynomialTensor_monomial {K : Type*} [Field K] {n : ℕ}
    (W : Finset (Fin n → K)) (e : Variables n →₀ ℕ) (k : K) :
    polynomialTensor W (MvPolynomial.monomial e k) =
      k • (fun s => (∏ i, s i ^ e (Sum.inl i)) •
        (fun t => (∏ i, t i ^ e (Sum.inr (Sum.inl i))) •
          (fun u : W => ∏ i, u.val i ^ e (Sum.inr (Sum.inr i))))) := by
  ext s t u
  simp [polynomialTensor, MvPolynomial.eval_monomial, Finsupp.prod_fintype,
    Fintype.prod_sum_type, smul_eq_mul]

open Classical in
private def lowSpace {K : Type*} [Field K] [Fintype K] {n : ℕ}
    (W : Finset (Fin n → K)) : Submodule K (W → K) :=
  Submodule.span K (Set.range fun a : LowMonomial (Fintype.card K) n =>
    fun u : W => monomialValue a.val u.val)

open Classical in
private lemma finrank_lowSpace {K : Type*} [Field K] [Fintype K] {n : ℕ}
    (W : Finset (Fin n → K)) :
    Module.finrank K (lowSpace W) ≤ lowDegreeMonomialCount (Fintype.card K) n := by
  exact (finrank_range_le_card (R := K)
    (fun a : LowMonomial (Fintype.card K) n =>
      fun u : W => monomialValue a.val u.val)).trans (card_lowMonomial _ _).le

open Classical in
private def doubleDifference {K α β γ : Type*} [Field K]
    (A : Finset α) (B : Finset β) (c : α → K) (d : β → K)
    (s : α) (t : β) : (α → β → γ → K) →ₗ[K] (γ → K) :=
  (difference B d t).comp (difference A c s)

open Classical in
private lemma doubleDifference_factor {K α β γ : Type*} [Field K]
    (A : Finset α) (B : Finset β) (c : α → K) (d : β → K)
    (s : α) (t : β) (f : α → K) (g : β → K) (h : γ → K) :
    doubleDifference A B c d s t (fun a => f a • (fun b => g b • h)) =
      ((f s - ∑ a ∈ A, c a * f a) * (g t - ∑ b ∈ B, d b * g b)) • h := by
  change difference B d t (difference A c s _) = _
  rw [difference_factor, map_smul, difference_factor, smul_smul]

open Classical in
private lemma doubleDifference_eq_of_zero {K α β γ : Type*} [Field K]
    (A : Finset α) (B : Finset β) (c : α → K) (d : β → K)
    (s : α) (t : β) (f : α → β → γ → K)
    (hA : ∀ a ∈ A, f a t = 0) (hB : ∀ b ∈ B, f s b = 0)
    (hAB : ∀ a ∈ A, ∀ b ∈ B, f a b = 0) :
    doubleDifference A B c d s t f = f s t := by
  change difference B d t (difference A c s f) = _
  rw [difference_eq_of_zero B d t]
  · rw [difference_apply_pi, difference_eq_of_zero A c s _ hA]
  · intro b hb
    rw [difference_apply_pi, difference_eq_of_zero A c s]
    · exact hB b hb
    · exact fun a ha => hAB a ha b hb

open Classical in
private lemma monomial_doubleDifference_mem {K : Type*} [Field K] [Fintype K] {n : ℕ}
    (A B W : Finset (Fin n → K)) (c d : (Fin n → K) → K)
    (s t : Fin n → K)
    (hc : ∀ a : LowMonomial (Fintype.card K) n,
      monomialValue a.val s = ∑ x ∈ A, c x * monomialValue a.val x)
    (hd : ∀ a : LowMonomial (Fintype.card K) n,
      monomialValue a.val t = ∑ x ∈ B, d x * monomialValue a.val x)
    (e : Variables n →₀ ℕ) (k : K)
    (he : ∀ j, e j < Fintype.card K)
    (hedeg : (∑ j, e j) ≤ (Fintype.card K - 1) * n) :
    doubleDifference A B c d s t (polynomialTensor W (MvPolynomial.monomial e k))
      ∈ lowSpace W := by
  let ex : Fin n → Fin (Fintype.card K) := fun i => ⟨e (.inl i), he _⟩
  let ey : Fin n → Fin (Fintype.card K) := fun i => ⟨e (.inr (.inl i)), he _⟩
  let ez : Fin n → Fin (Fintype.card K) := fun i => ⟨e (.inr (.inr i)), he _⟩
  rw [polynomialTensor_monomial, map_smul, doubleDifference_factor]
  change k • ((monomialValue ex s - ∑ a ∈ A, c a * monomialValue ex a) *
    (monomialValue ey t - ∑ b ∈ B, d b * monomialValue ey b)) •
      (fun u : W => monomialValue ez u.val) ∈ lowSpace W
  by_cases hx : 3 * (∑ i, (ex i).val) ≤ (Fintype.card K - 1) * n
  · rw [hc ⟨ex, hx⟩, sub_self, zero_mul, zero_smul, smul_zero]
    exact (lowSpace W).zero_mem
  by_cases hy : 3 * (∑ i, (ey i).val) ≤ (Fintype.card K - 1) * n
  · rw [hd ⟨ey, hy⟩, sub_self, mul_zero, zero_smul, smul_zero]
    exact (lowSpace W).zero_mem
  have hz : 3 * (∑ i, (ez i).val) ≤ (Fintype.card K - 1) * n := by
    simp only [Fintype.sum_sum_type] at hedeg
    dsimp [ex, ey, ez] at hx hy ⊢
    omega
  apply (lowSpace W).smul_mem
  apply (lowSpace W).smul_mem
  exact Submodule.subset_span ⟨⟨ez, hz⟩, rfl⟩

open Classical in
private lemma polynomial_doubleDifference_mem {K : Type*} [Field K] [Fintype K] {n : ℕ}
    (A B W : Finset (Fin n → K)) (c d : (Fin n → K) → K)
    (s t : Fin n → K)
    (hc : ∀ a : LowMonomial (Fintype.card K) n,
      monomialValue a.val s = ∑ x ∈ A, c x * monomialValue a.val x)
    (hd : ∀ a : LowMonomial (Fintype.card K) n,
      monomialValue a.val t = ∑ x ∈ B, d x * monomialValue a.val x)
    (P : MvPolynomial (Variables n) K)
    (hP : ∀ j, P.degreeOf j ≤ Fintype.card K - 1)
    (hdeg : P.totalDegree ≤ (Fintype.card K - 1) * n) :
    doubleDifference A B c d s t (polynomialTensor W P) ∈ lowSpace W := by
  rw [P.as_sum, map_sum, map_sum]
  apply (lowSpace W).sum_mem
  intro e he
  apply monomial_doubleDifference_mem A B W c d s t hc hd e (P.coeff e)
  · intro j
    have hj := (MvPolynomial.monomial_le_degreeOf j he).trans (hP j)
    have hq := Fintype.card_pos (α := K)
    omega
  · have hh := (MvPolynomial.le_totalDegree he).trans hdeg
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at hh
    exact hh

open Classical in
private def deltaPolynomial (K : Type*) [Field K] [Fintype K] (n : ℕ) :
    MvPolynomial (Variables n) K :=
  ∏ i : Fin n, (1 - (MvPolynomial.X (Sum.inl i) +
    MvPolynomial.X (Sum.inr (Sum.inl i)) -
      MvPolynomial.X (Sum.inr (Sum.inr i))) ^ (Fintype.card K - 1))

open Classical in
private lemma deltaPolynomial_totalDegree (K : Type*) [Field K] [Fintype K] (n : ℕ) :
    (deltaPolynomial K n).totalDegree ≤ (Fintype.card K - 1) * n := by
  unfold deltaPolynomial
  apply (MvPolynomial.totalDegree_finsetProd _ _).trans
  calc
    _ ≤ ∑ _i : Fin n, (Fintype.card K - 1) := by
      apply Finset.sum_le_sum
      intro i hi
      apply (MvPolynomial.totalDegree_sub _ _).trans
      apply max_le
      · simp
      · apply (MvPolynomial.totalDegree_pow _ _).trans
        suffices (MvPolynomial.X (Sum.inl i) +
          MvPolynomial.X (Sum.inr (Sum.inl i)) -
            MvPolynomial.X (Sum.inr (Sum.inr i)) :
              MvPolynomial (Variables n) K).totalDegree ≤ 1 by
          simpa using Nat.mul_le_mul_left (Fintype.card K - 1) this
        apply (MvPolynomial.totalDegree_sub _ _).trans
        apply max_le
        · exact (MvPolynomial.totalDegree_add _ _).trans (by simp)
        · simp
    _ = _ := by simp [mul_comm]

open Classical in
private lemma deltaPolynomial_degreeOf (K : Type*) [Field K] [Fintype K] (n : ℕ)
    (j : Variables n) :
    (deltaPolynomial K n).degreeOf j ≤ Fintype.card K - 1 := by
  let coord : Variables n → Fin n := Sum.elim id (Sum.elim id id)
  have hlinear (i : Fin n) :
      (MvPolynomial.X (Sum.inl i) + MvPolynomial.X (Sum.inr (Sum.inl i)) -
        MvPolynomial.X (Sum.inr (Sum.inr i)) : MvPolynomial (Variables n) K).degreeOf j
        ≤ if i = coord j then 1 else 0 := by
    apply (MvPolynomial.degreeOf_sub_le _ _ _).trans
    apply max_le
    · apply (MvPolynomial.degreeOf_add_le _ _ _).trans
      apply max_le
      all_goals
        rw [MvPolynomial.degreeOf_X]
        split_ifs with h h' h'
        · exact le_rfl
        · subst j
          exact (h' rfl).elim
        · exact Nat.zero_le _
        · exact le_rfl
    · rw [MvPolynomial.degreeOf_X]
      split_ifs with h h' h'
      · exact le_rfl
      · subst j
        exact (h' rfl).elim
      · exact Nat.zero_le _
      · exact le_rfl
  unfold deltaPolynomial
  apply (MvPolynomial.degreeOf_prod_le _ _ _).trans
  calc
    _ ≤ ∑ i : Fin n, (Fintype.card K - 1) * (if i = coord j then 1 else 0) := by
      apply Finset.sum_le_sum
      intro i hi
      apply (MvPolynomial.degreeOf_sub_le _ _ _).trans
      apply max_le
      · simp
      · exact (MvPolynomial.degreeOf_pow_le _ _ _).trans
          (Nat.mul_le_mul_left _ (hlinear i))
    _ = _ := by simp

open Classical in
private lemma deltaPolynomial_eval {K : Type*} [Field K] [Fintype K] {n : ℕ}
    (s t u : Fin n → K) :
    MvPolynomial.eval (Sum.elim s (Sum.elim t u)) (deltaPolynomial K n) =
      if s + t = u then 1 else 0 := by
  have hq : 0 < Fintype.card K - 1 := Nat.sub_pos_of_lt Fintype.one_lt_card
  simp only [deltaPolynomial, map_prod, map_sub, map_add, map_one, map_pow,
    MvPolynomial.eval_X, Sum.elim_inl, Sum.elim_inr]
  split_ifs with h
  · have he (i : Fin n) : s i + t i - u i = 0 := by
      have := congrFun h i
      exact sub_eq_zero.mpr this
    simp [he, zero_pow hq.ne']
  · obtain ⟨i, hi⟩ : ∃ i, s i + t i ≠ u i := by
      by_contra! hh
      exact h (funext hh)
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    rw [FiniteField.pow_card_sub_one_eq_one _ (sub_ne_zero.mpr hi), sub_self]

open Classical in
private lemma uncovered_card_le {K : Type*} [Field K] [Fintype K] {n : ℕ}
    [DecidableEq (Fin n → K)]
    (S T A B : Finset (Fin n → K)) (hB : B ⊆ T)
    (hAS : ∀ s ∈ S, ∃ c : (Fin n → K) → K,
      ∀ a : LowMonomial (Fintype.card K) n,
        monomialValue a.val s = ∑ x ∈ A, c x * monomialValue a.val x)
    (hBT : ∀ t ∈ T, ∃ d : (Fin n → K) → K,
      ∀ a : LowMonomial (Fintype.card K) n,
        monomialValue a.val t = ∑ x ∈ B, d x * monomialValue a.val x) :
    ((S + T) \ ((A + T) ∪ (S + B))).card ≤ lowDegreeMonomialCount (Fintype.card K) n := by
  let W := (S + T) \ ((A + T) ∪ (S + B))
  have hzero (s t : Fin n → K) (h : s + t ∈ (A + T) ∪ (S + B)) :
      polynomialTensor W (deltaPolynomial K n) s t = 0 := by
    funext u
    change MvPolynomial.eval (Sum.elim s (Sum.elim t u.val)) (deltaPolynomial K n) = 0
    rw [deltaPolynomial_eval, ite_eq_right]
    intro heq
    have hu := (Finset.mem_sdiff.mp u.property).2
    exact hu (heq ▸ h)
  have hsingle (u : W) : (Pi.single u (1 : K) : W → K) ∈ lowSpace W := by
    obtain ⟨s, hs, t, ht, hst⟩ := Finset.mem_add.mp (Finset.mem_sdiff.mp u.property).1
    obtain ⟨c, hc⟩ := hAS s hs
    obtain ⟨d, hd⟩ := hBT t ht
    have hm := polynomial_doubleDifference_mem A B W c d s t hc hd
      (deltaPolynomial K n) (deltaPolynomial_degreeOf K n) (deltaPolynomial_totalDegree K n)
    rw [doubleDifference_eq_of_zero] at hm
    · convert hm using 1
      ext v
      change (Pi.single u (1 : K) : W → K) v =
        MvPolynomial.eval (Sum.elim s (Sum.elim t v.val)) (deltaPolynomial K n)
      rw [deltaPolynomial_eval, hst, Pi.single_apply]
      simp only [Subtype.val_inj, eq_comm]
    · intro a ha
      exact hzero a t (Finset.mem_union_left _ (Finset.add_mem_add ha ht))
    · intro b hb
      exact hzero s b (Finset.mem_union_right _ (Finset.add_mem_add hs hb))
    · intro a ha b hb
      exact hzero a b (Finset.mem_union_left _ (Finset.add_mem_add ha (hB hb)))
  have htop : lowSpace W = ⊤ := by
    apply top_unique
    intro f hf
    rw [← Finset.univ_sum_single f]
    apply (lowSpace W).sum_mem
    intro u hu
    have hm := (lowSpace W).smul_mem (f u) (hsingle u)
    convert hm using 1
    ext v
    by_cases hv : v = u
    · subst v
      simp
    · simp [Pi.single_eq_of_ne hv]
  have hr := finrank_lowSpace W
  rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at hr
  exact hr

open Classical in
private lemma cover_remaining {G : Type*} [Add G] [DecidableEq G]
    (S T A B : Finset G) (hA : A ⊆ S) (hB : B ⊆ T) :
    ∃ S' T' : Finset G, S' ⊆ S ∧ T' ⊆ T ∧
      S'.card + T'.card ≤ A.card + B.card + ((S + T) \ ((A + T) ∪ (S + B))).card ∧
      (S' + T) ∪ (S + T') = S + T := by
  let W := (S + T) \ ((A + T) ∪ (S + B))
  have hrep (u : W) : ∃ s ∈ S, ∃ t ∈ T, s + t = u.val :=
    Finset.mem_add.mp (Finset.mem_sdiff.mp u.property).1
  choose f hf g hg hfg using hrep
  let C : Finset G := Finset.univ.image f
  have hC : C ⊆ S := by
    intro x hx
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
    exact hf u
  refine ⟨A ∪ C, B, Finset.union_subset hA hC, hB, ?_, ?_⟩
  · have hc : C.card ≤ W.card := by
      exact Finset.card_image_le.trans (by simp)
    have hac := Finset.card_union_le A C
    change (A ∪ C).card + B.card ≤ A.card + B.card + W.card
    omega
  · apply Finset.Subset.antisymm
    · apply Finset.union_subset
      · exact Finset.add_subset_add (Finset.union_subset hA hC) (Finset.Subset.refl T)
      · exact Finset.add_subset_add (Finset.Subset.refl S) hB
    · intro u hu
      by_cases h : u ∈ (A + T) ∪ (S + B)
      · rcases Finset.mem_union.mp h with h | h
        · exact Finset.mem_union_left _
            (Finset.add_subset_add Finset.subset_union_left (Finset.Subset.refl T) h)
        · exact Finset.mem_union_right _ h
      · let w : W := ⟨u, Finset.mem_sdiff.mpr ⟨hu, h⟩⟩
        apply Finset.mem_union_left
        change w.val ∈ A ∪ C + T
        rw [← hfg w]
        apply Finset.add_mem_add
        · apply Finset.mem_union_right
          exact Finset.mem_image.mpr ⟨w, Finset.mem_univ _, rfl⟩
        · exact hg w

/-- For two finite subsets of `Kⁿ` over a finite field, one can select a subset of each so that the
union of the two one-sided sumsets is the original sumset. The total number selected is at most
three times the number of monomials with exponents below `Nat.card K` and total degree at most
`(Nat.card K - 1) * n / 3` (rounded down). -/
public theorem exists_small_sumset_cover (K : Type*) [Field K] [Finite K] (n : ℕ)
    [DecidableEq (Fin n → K)] (S T : Finset (Fin n → K)) :
    ∃ S' T' : Finset (Fin n → K), S' ⊆ S ∧ T' ⊆ T ∧
      S'.card + T'.card ≤ 3 * (Finset.univ.filter fun a : Fin n → Fin (Nat.card K) =>
        3 * (∑ i, (a i).val) ≤ (Nat.card K - 1) * n).card ∧
      (S' + T) ∪ (S + T') = S + T := by
  classical
  let := Fintype.ofFinite K
  rw [Nat.card_eq_fintype_card]
  change ∃ S' T' : Finset (Fin n → K), S' ⊆ S ∧ T' ⊆ T ∧
    S'.card + T'.card ≤ 3 * lowDegreeMonomialCount (Fintype.card K) n ∧
    (S' + T) ∪ (S + T') = S + T
  obtain ⟨A, hA, hAc, hAS⟩ := interpolation_subset (K := K) S
    (fun s (a : LowMonomial (Fintype.card K) n) =>
      monomialValue a.val s)
  obtain ⟨B, hB, hBc, hBT⟩ := interpolation_subset (K := K) T
    (fun t (a : LowMonomial (Fintype.card K) n) =>
      monomialValue a.val t)
  rw [card_lowMonomial] at hAc hBc
  have hW := uncovered_card_le S T A B hB hAS hBT
  obtain ⟨S', T', hS', hT', hc, heq⟩ := cover_remaining S T A B hA hB
  refine ⟨S', T', hS', hT', ?_, heq⟩
  omega

end

end Finset
