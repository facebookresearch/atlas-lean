/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.EraseLead
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Terms in squares of rational polynomials

Statement credit: T. F. Bloom, Erdős Problems, Problem #485, https://www.erdosproblems.com/485;
UnsolvedMath record UM-30006895 (`EP-485`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.
The original statement notes a comparison with `ErdosProblems/485.lean` in formal-conjectures;
no code from there is used. The historical quantitative bounds in the statement's source note
are not used or proved here.

We give a qualitative proof. There are two steps. A gap between exponents of the square
allows a high-order approximation to its square root. Applying Euler derivatives to this
approximation yields a polynomial square root of the low part and a sparse multiple of
the original polynomial. To remove the multiplier, we first separate the multiple into
short blocks and show that each is divisible by the multiplier. The gap argument can
then be used again on a shorter multiplier, without making any assertion about the
sparsity of quotients of arbitrary sparse polynomials.
-/

open Polynomial Finset

namespace MathlibExt.NumberTheory.SquareOfSparsePolynomialErdosProblem485Wanted

noncomputable section

private lemma terms_sum {ι : Type} {s : Finset ι} {f : ι → ℚ[X]} {n : ℕ}
    (h : ∀ i ∈ s, #(f i).support ≤ n) : #(∑ i ∈ s, f i).support ≤ #s * n := by
  apply le_trans (b := #(s.biUnion fun i ↦ (f i).support))
  · apply card_le_card
    intro j hj
    rw [mem_support_iff, finsetSum_coeff] at hj
    obtain ⟨i, hi, hij⟩ := exists_ne_zero_of_sum_ne_zero hj
    exact mem_biUnion.mpr ⟨i, hi, mem_support_iff.mpr hij⟩
  · exact card_biUnion_le.trans (sum_le_card_nsmul _ _ n h)

private lemma terms_sub (P Q : ℚ[X]) : #(P - Q).support ≤ #P.support + #Q.support := by
  refine le_trans (card_le_card ?_) (card_union_le P.support Q.support)
  intro i hi
  rw [mem_support_iff, coeff_sub] at hi
  rw [mem_union, mem_support_iff, mem_support_iff]
  by_contra! h
  simp [h] at hi

private lemma terms_pow {P : ℚ[X]} {n : ℕ} (h : #P.support ≤ n) (k : ℕ) :
    #(P ^ k).support ≤ n ^ k := by
  induction k with
  | zero => simpa using card_supp_le_succ_natDegree (1 : ℚ[X])
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact card_support_mul_le.trans (Nat.mul_le_mul ih h)

-- If a short polynomial agrees with a sparse one to sufficiently high order, it is sparse.
private lemma terms_of_approx {P Q : ℚ[X]} {N : ℕ} (hd : P.natDegree < N)
    (h : X ^ N ∣ P - Q) : #P.support ≤ #Q.support := by
  apply card_le_card
  intro i hi
  rw [mem_support_iff] at hi ⊢
  have e := X_pow_dvd_iff.mp h i ((le_natDegree_of_ne_zero hi).trans_lt hd)
  rwa [← sub_eq_zero.mp ((coeff_sub P Q i).symm.trans e)]

/-! ## Removing a common divisor block by block -/

-- In each selected part of the square, the diagonal term is the only product involving
-- no earlier block. Reduce modulo one irreducible factor at a time.
private lemma dvd_blocks {s : Finset ℕ} (p : ℕ → ℕ × ℕ → Prop) [∀ i, DecidablePred (p i)]
    (diag : ∀ i ∈ s, p i (i, i))
    (early : ∀ i ∈ s, ∀ x ∈ s ×ˢ s, p i x → x ≠ (i, i) → x.1 < i ∨ x.2 < i)
    {B : ℚ[X]} (hb : B ≠ 0) (f : ℕ → ℚ[X])
    (h : ∀ i ∈ s, B ^ 2 ∣ ∑ x ∈ (s ×ˢ s).filter (p i), f x.1 * f x.2) :
    ∀ i ∈ s, B ∣ f i := by
  classical
  induction B using WfDvdMonoid.induction_on_irreducible generalizing f with
  | zero => exact (hb rfl).elim
  | unit u hu => exact fun _ _ ↦ hu.dvd
  | mul a b ha hb' ih =>
    have hd : ∀ i ∈ s, b ∣ f i := by
      intro i
      induction i using Nat.strong_induction_on with
      | ind i hi =>
        intro his
        have ht := dvd_trans (dvd_mul_right b a) ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans
          (h i his))
        rw [← add_sum_erase _ _ (mem_filter.mpr ⟨mem_product.mpr ⟨his, his⟩, diag i his⟩)] at ht
        have he : b ∣ ∑ x ∈ ((s ×ˢ s).filter (p i)).erase (i, i), f x.1 * f x.2 := by
          apply Finset.dvd_sum
          intro x hx
          obtain ⟨hne, hx⟩ := mem_erase.mp hx
          obtain ⟨hs, hp⟩ := mem_filter.mp hx
          rcases early i his x hs hp hne with hl | hr
          · exact dvd_mul_of_dvd_left (hi _ hl (mem_product.mp hs).1) _
          · exact dvd_mul_of_dvd_right (hi _ hr (mem_product.mp hs).2) _
        exact (hb'.prime.dvd_or_dvd ((dvd_add_left he).mp ht)).elim id id
    choose g hg using show ∀ i, ∃ z, i ∈ s → f i = b * z from fun i ↦ by
      by_cases hi : i ∈ s
      · obtain ⟨z, hz⟩ := hd i hi
        exact ⟨z, fun _ ↦ hz⟩
      · exact ⟨0, fun h' ↦ (hi h').elim⟩
    have ha' : ∀ i ∈ s, a ^ 2 ∣ ∑ x ∈ (s ×ˢ s).filter (p i), g x.1 * g x.2 := by
      intro i hi
      apply (mul_dvd_mul_iff_left (pow_ne_zero 2 hb'.ne_zero)).mp
      rw [← mul_pow, Finset.mul_sum]
      convert h i hi using 1
      apply sum_congr rfl
      intro x hx
      obtain ⟨hx₁, hx₂⟩ := mem_product.mp (mem_filter.mp hx).1
      rw [hg _ hx₁, hg _ hx₂]
      ring
    intro i hi
    rw [hg _ hi]
    exact mul_dvd_mul dvd_rfl (ih ha g ha' i hi)

-- Find a scale at which every one of finitely many distances is small or very large.
private lemma scale (s : Finset ℕ) (d : ℕ) :
    ∃ r, d ≤ r ∧ r ≤ 10 ^ #s * d ∧ ∀ n ∈ s, n ≤ r ∨ 10 * r < n := by
  induction s using Finset.strongInductionOn generalizing d
  rename_i s ih
  by_cases h : ∀ n ∈ s, n ≤ d ∨ 10 * d < n
  · exact ⟨d, le_rfl, Nat.le_mul_of_pos_left d (Nat.pow_pos (by decide)), h⟩
  push Not at h
  obtain ⟨n, hn, -, hn'⟩ := h
  obtain ⟨r, hr, hr', hgap⟩ := ih _ (erase_ssubset hn) (10 * d)
  refine ⟨r, by omega, hr'.trans ?_, fun m hm ↦ ?_⟩
  · rw [← Nat.mul_assoc, ← pow_succ, card_erase_add_one hn]
  · by_cases he : m = n
    · exact Or.inl (by omega)
    exact hgap m (mem_erase.mpr ⟨he, hm⟩)

-- The representative of a cluster is its smallest exponent.
private lemma cluster (U : ℚ[X]) (r : ℕ)
    (gap : ∀ i ∈ U.support, ∀ j ∈ U.support, i - j ≤ r ∨ 10 * r < i - j) :
    ∃ (s : Finset ℕ) (f : ℕ → ℚ[X]), s ⊆ U.support ∧ U = ∑ i ∈ s, f i ∧
      (∀ i ∈ s, ∀ j ∈ s, i < j → i + 10 * r < j) ∧
      (∀ i ∈ s, (f i).support ⊆ U.support ∧ ∀ j ∈ (f i).support, i ≤ j ∧ j ≤ i + r) := by
  let rep (j : ℕ) := (insert j (U.support.filter fun i ↦ j ≤ i + r)).min' (by simp)
  have bounds (j : ℕ) (hj : j ∈ U.support) : rep j ∈ U.support ∧ rep j ≤ j ∧ j ≤ rep j + r := by
    have hi : rep j ∈ insert j (U.support.filter fun i ↦ j ≤ i + r) := min'_mem _ _
    have hl : rep j ≤ j := min'_le _ _ (mem_insert_self ..)
    rw [mem_insert, mem_filter] at hi
    rcases hi with he | he
    · exact ⟨he.symm ▸ hj, hl, by omega⟩
    exact ⟨he.1, hl, he.2⟩
  let s := U.support.image rep
  have sub : s ⊆ U.support := image_subset_iff.mpr fun j hj ↦ (bounds j hj).1
  refine ⟨s, fun i ↦ ∑ j ∈ U.support with rep j = i, C (U.coeff j) * X ^ j, sub, ?_, ?_, ?_⟩
  · rw [sum_fiberwise_of_maps_to (fun j hj ↦ mem_image_of_mem rep hj)]
    exact U.as_sum_support_C_mul_X_pow
  · intro i hi j hj hij
    have hi' := sub hi
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hj
    have := (bounds x hx).2
    have hsep := gap (rep x) (bounds x hx).1 i hi'
    rcases gap x hx i hi' with hl | hl
    · have : rep x ≤ i := min'_le _ _ (mem_insert_of_mem (mem_filter.mpr ⟨hi', by omega⟩))
      omega
    omega
  · intro i _
    have mem (j : ℕ) (hj : j ∈ (∑ x ∈ U.support with rep x = i, C (U.coeff x) * X ^ x).support) :
        j ∈ U.support ∧ rep j = i := by
      rw [mem_support_iff, finsetSum_coeff] at hj
      obtain ⟨x, hx, h⟩ := exists_ne_zero_of_sum_ne_zero hj
      have : j = x := mem_support_C_mul_X_pow (mem_support_iff.mpr h)
      exact this.symm ▸ mem_filter.mp hx
    exact ⟨fun j hj ↦ (mem j hj).1, fun j hj ↦ (mem j hj).2 ▸ (bounds j (mem j hj).1).2⟩

private lemma mul_window {F G : ℚ[X]} {a b r : ℕ}
    (hf : ∀ j ∈ F.support, a ≤ j ∧ j ≤ a + r) (hg : ∀ j ∈ G.support, b ≤ j ∧ j ≤ b + r)
    (n : ℕ) (hn : (F * G).coeff n ≠ 0) : a + b ≤ n ∧ n ≤ a + b + 2 * r := by
  rw [coeff_mul] at hn
  obtain ⟨⟨i, j⟩, hij, h⟩ := exists_ne_zero_of_sum_ne_zero hn
  have hi := hf i (mem_support_iff.mpr (left_ne_zero_of_mul h))
  have hj := hg j (mem_support_iff.mpr (right_ne_zero_of_mul h))
  have : i + j = n := mem_antidiagonal.mp hij
  omega

-- Taking a prefix of the square need not cut any of the summands on either side.
private lemma prefix_coeff {ι : Type} (s : Finset ι) (f : ι → ℚ[X]) (e : ι → ℕ)
    {t r : ℕ} (gap : ∀ i ∈ s, e i - t ≤ r ∨ 10 * r < e i - t)
    (loc : ∀ i ∈ s, ∀ n, (f i).coeff n ≠ 0 → e i ≤ n ∧ n ≤ e i + 2 * r) (n : ℕ) :
    (∑ i ∈ s with e i ≤ t + r, f i).coeff n =
      if n ≤ t + 3 * r then (∑ i ∈ s, f i).coeff n else 0 := by
  rw [finsetSum_coeff, sum_filter, finsetSum_coeff]
  split
  · apply sum_congr rfl
    intro i hi
    split
    · rfl
    · by_contra hn
      have := loc i hi n (Ne.symm hn)
      have := gap i hi
      omega
  · apply sum_eq_zero
    intro i hi
    split
    · by_contra hn
      have := loc i hi n hn
      omega
    · rfl

private def spanBound (u q : ℕ) := 10 ^ ((u + u * u + q) * (u + u * u + q))

-- Localize P using the sparse multiple U = P B and the sparse square Q. The polynomial B
-- has a nonzero constant term, so dividing a block by B does not shift its bottom exponent.
private lemma short_blocks {P B U Q : ℚ[X]} {u q : ℕ} (hb : ¬ X ∣ B)
    (hu : U = P * B) (hq : Q = P ^ 2) (hU : #U.support ≤ u) (hQ : #Q.support ≤ q) :
    ∃ (s : Finset ℕ) (g : ℕ → ℚ[X]), #s ≤ u ∧ P = ∑ i ∈ s, g i ∧
      ∀ i ∈ s, X ^ i ∣ g i ∧ (g i).natDegree ≤ i + spanBound u q * B.natDegree ∧
        #((g i) * B).support ≤ u := by
  let sums := (U.support ×ˢ U.support).image fun x ↦ x.1 + x.2
  let E := U.support ∪ sums ∪ Q.support
  let D := (E ×ˢ E).image fun x ↦ x.1 - x.2
  have hE : #E ≤ u + u * u + q := by
    have hs : #sums ≤ u * u := card_image_le.trans (by
      rw [card_product]; exact Nat.mul_le_mul hU hU)
    exact (card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans
      (Nat.add_le_add hU hs)) hQ)
  obtain ⟨r, hr, hr', hgap⟩ := scale D B.natDegree
  have hrb : r ≤ spanBound u q * B.natDegree := by
    refine hr'.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) ?_))
    exact card_image_le.trans (by rw [card_product]; exact Nat.mul_le_mul hE hE)
  have gap (i) (hi : i ∈ E) (j) (hj : j ∈ E) := hgap (i - j)
    (mem_image.mpr ⟨(i, j), mem_product.mpr ⟨hi, hj⟩, rfl⟩)
  have inc : U.support ⊆ E := fun _ h ↦ mem_union_left _ (mem_union_left _ h)
  obtain ⟨s, f, hs, hf, hsep, hloc⟩ := cluster U r (fun i hi j hj ↦ gap i (inc hi) j (inc hj))
  have pair (x : ℕ × ℕ) (hx : x ∈ s ×ˢ s) : x.1 + x.2 ∈ E := mem_union_left _
    (mem_union_right _ (mem_image.mpr ⟨x, mem_product.mpr
      ⟨hs (mem_product.mp hx).1, hs (mem_product.mp hx).2⟩, rfl⟩))
  have hB : B ≠ 0 := fun h ↦ hb (h.symm ▸ dvd_zero _)
  have hd : ∀ i ∈ s, B ∣ f i := by
    apply dvd_blocks (s := s) (fun i x ↦ x.1 + x.2 ≤ i + i + r) (by intros; omega) _ hB f
    · intro i hi
      have ht := pair (i, i) (mem_product.mpr ⟨hi, hi⟩)
      refine ⟨∑ j ∈ Q.support with j ≤ i + i + r, C (Q.coeff j) * X ^ j, ?_⟩
      rw [mul_comm (B ^ 2), Finset.sum_mul]
      ext n
      rw [prefix_coeff (s ×ˢ s) (fun x ↦ f x.1 * f x.2) (fun x ↦ x.1 + x.2)
        (fun x hx ↦ gap _ (pair x hx) _ ht) (fun x hx ↦ mul_window
          (hloc _ (mem_product.mp hx).1).2 (hloc _ (mem_product.mp hx).2).2) n,
        prefix_coeff Q.support (fun j ↦ C (Q.coeff j) * X ^ j * B ^ 2) (fun j ↦ j)
          (fun j hj ↦ gap j (mem_union_right _ hj) _ ht) (fun j _ m hn ↦ by
            rw [mul_right_comm, coeff_mul_X_pow'] at hn
            split at hn
            · have h := (le_natDegree_of_ne_zero hn).trans (natDegree_C_mul_le _ _)
              rw [natDegree_pow] at h
              omega
            exact (hn rfl).elim) n]
      rw [sum_product, ← Finset.sum_mul, ← Q.as_sum_support_C_mul_X_pow]
      simp only [← Finset.mul_sum, ← Finset.sum_mul, ← hf, hu, hq, ← sq, mul_pow]
    · rintro i hi ⟨j, k⟩ hx h hne
      obtain ⟨hj, hk⟩ := mem_product.mp hx
      have hne' : ¬(j = i ∧ k = i) := fun he ↦ hne (Prod.ext he.1 he.2)
      change j + k ≤ i + i + r at h
      have := hsep i hi j hj
      have := hsep i hi k hk
      change j < i ∨ k < i
      omega
  choose g hg using show ∀ i, ∃ z, i ∈ s → f i = z * B from fun i ↦ by
    by_cases hi : i ∈ s
    · obtain ⟨z, hz⟩ := hd i hi
      exact ⟨z, fun _ ↦ hz.trans (mul_comm ..)⟩
    · exact ⟨0, fun h ↦ (hi h).elim⟩
  refine ⟨s, g, (card_le_card hs).trans hU, ?_, ?_⟩
  · apply mul_right_cancel₀ hB
    rw [← hu, hf, Finset.sum_mul]
    exact sum_congr rfl hg
  intro i hi
  obtain ⟨hsub, hloc'⟩ := hloc i hi
  have hl : X ^ i ∣ f i := X_pow_dvd_iff.mpr fun n hn ↦ by
    by_contra he
    exact hn.not_ge (hloc' _ (mem_support_iff.mpr he)).1
  have hh : (f i).natDegree ≤ i + r := natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ by
    by_contra he
    exact hn.not_ge (hloc' _ (mem_support_iff.mpr he)).2
  rw [hg _ hi] at hl hh hsub
  refine ⟨prime_X.pow_dvd_of_dvd_mul_right i hb hl, ?_, (card_le_card hsub).trans hU⟩
  by_cases h : g i = 0
  · simp [h]
  rw [natDegree_mul h hB] at hh
  omega

/-! ## Reduction of the multiplier -/

-- Starting at the top, drop one term whenever the next gap is too small. The scale
-- factor c grows in a prescribed way at most n times. This also works when the desired
-- gap ratio depends on c, which will be important for the differential argument.
private lemma gap_bound (n : ℕ) (w : ℕ → ℕ) (c : ℕ) :
    ∃ C, ∀ A : ℚ[X], #A.support ≤ n → 0 < A.natDegree →
      ∃ (b L : ℕ) (R : ℚ[X]), b ≤ C ∧ 0 < L ∧ L ≤ A.natDegree ∧
        c * A.natDegree ≤ b * L ∧ w b * R.natDegree < L ∧ X ^ L ∣ A - R ∧
          #R.support < #A.support := by
  induction n generalizing c with
  | zero =>
    refine ⟨0, fun A h hd ↦ ?_⟩
    rw [card_support_eq_zero.mp (Nat.eq_zero_of_le_zero h)] at hd
    simp at hd
  | succ n ih =>
    obtain ⟨C, hC⟩ := ih (c * w c)
    refine ⟨max c C, fun A h hd ↦ ?_⟩
    have ha : A ≠ 0 := by rintro rfl; simp at hd
    have hc := card_support_eraseLead_add_one ha
    have hx : X ^ A.natDegree ∣ A - A.eraseLead := by
      have e := A.eraseLead_add_C_mul_X_pow
      rw [sub_eq_iff_eq_add'.mpr e.symm]
      exact dvd_mul_left _ _
    by_cases hg : w c * A.eraseLead.natDegree < A.natDegree
    · exact ⟨c, A.natDegree, A.eraseLead, le_max_left .., hd, le_rfl, le_rfl, hg, hx, by omega⟩
    have he : 0 < A.eraseLead.natDegree := by
      by_contra! he
      rw [Nat.eq_zero_of_le_zero he, mul_zero] at hg
      omega
    obtain ⟨b, L, R, hb, hl, hl', hb', hw, hx', hr⟩ := hC A.eraseLead (by omega) he
    have hlA := hl'.trans (A.eraseLead_natDegree_le.trans (Nat.sub_le ..))
    refine ⟨b, L, R, hb.trans (le_max_right ..), hl, hlA, ?_, hw, ?_, by omega⟩
    · rw [Nat.mul_assoc] at hb'
      exact (Nat.mul_le_mul_left c (le_of_not_gt hg)).trans hb'
    · simpa only [sub_add_sub_cancel] using dvd_add ((pow_dvd_pow X hlA).trans hx) hx'

private lemma low_unit {A R : ℚ[X]} {L : ℕ} (ha : ¬ X ∣ A) (hl : 0 < L)
    (hx : X ^ L ∣ A - R) : ¬ X ∣ R := by
  intro h
  exact ha ((dvd_sub_left h).mp ((dvd_pow_self X hl.ne').trans hx))

-- Truncate the geometric expansion for R / A, clearing denominators. The term bound
-- depends only on the number of terms of A and the number of steps.
private lemma geometric {A R : ℚ[X]} {L m : ℕ} (hx : X ^ L ∣ A - R)
    (ha : #A.support ≤ m) (hr : #R.support ≤ m) (N : ℕ) :
    ∃ S : ℚ[X], #S.support ≤ N * (m + m + 1) ^ N ∧ X ^ (N * L) ∣ R ^ N - A * S := by
  let H := R - A
  refine ⟨∑ i ∈ range N, R ^ i * H ^ (N - 1 - i), ?_, ?_⟩
  · apply le_trans (terms_sum (n := (m + m + 1) ^ N) ?_) (by rw [card_range])
    intro i hi
    have hH : #H.support ≤ m + m + 1 := (terms_sub R A).trans (by omega)
    refine card_support_mul_le.trans ((Nat.mul_le_mul
      (terms_pow (hr.trans (show m ≤ m + m + 1 by omega)) i) (terms_pow hH _)).trans ?_)
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by omega) (by have := mem_range.mp hi; omega)
  · have e := geom_sum₂_mul R H N
    have h : R - H = A := sub_sub_cancel ..
    rw [h, mul_comm _ A] at e
    rw [e, sub_sub_cancel, mul_comm N, pow_mul]
    exact pow_dvd_pow_of_dvd (by simpa [H] using dvd_neg.mpr hx) _

-- On a short block the omitted terms lie above the degree of the product, so that
-- replacing A by R and raising the exponent still gives a sparse multiple.
private lemma reduce_block {F A R S : ℚ[X]} {k i N L u v : ℕ} (hi : X ^ i ∣ F)
    (hd : F.natDegree + N * k * R.natDegree < i + N * L)
    (hx : X ^ (N * L) ∣ R ^ N - A * S) (hf : #(F * A ^ k).support ≤ u)
    (hs : #S.support ≤ v) : #(F * R ^ (N * k)).support ≤ u * v ^ k := by
  apply le_trans (b := #((F * A ^ k) * S ^ k).support) _
    (card_support_mul_le.trans (Nat.mul_le_mul hf (terms_pow hs k)))
  apply terms_of_approx (N := i + N * L)
  · apply natDegree_mul_le.trans_lt
    rwa [natDegree_pow]
  · rw [pow_mul, mul_assoc, ← mul_pow, ← mul_sub, pow_add]
    exact mul_dvd_mul hi (hx.trans (sub_dvd_pow_sub_pow _ _ _))

private lemma remove_multiplier (m u q k : ℕ) :
    ∃ K, ∀ P A : ℚ[X], ¬ X ∣ A → #A.support ≤ m → #(P * A ^ k).support ≤ u →
      #(P ^ 2).support ≤ q → #P.support ≤ K := by
  induction m generalizing u k with
  | zero =>
    refine ⟨0, fun P A ha h ↦ ?_⟩
    exact (ha ((card_support_eq_zero.mp (Nat.eq_zero_of_le_zero h)).symm ▸ dvd_zero _)).elim
  | succ m ih =>
    obtain ⟨C, hC⟩ := gap_bound (m + 1) (fun _ ↦ 2 * k) 1
    let N := 2 * (spanBound u q * k * C) + 1
    let v := N * (m + 1 + (m + 1) + 1) ^ N
    obtain ⟨K, hK⟩ := ih (u * (u * v ^ k)) (N * k)
    refine ⟨max u K, fun P A ha h hu hq ↦ ?_⟩
    by_cases hd : A.natDegree = 0
    · have e := eq_C_of_natDegree_eq_zero hd
      have hne := mt X_dvd_iff.mpr ha
      rw [e, ← map_pow] at hu
      refine le_trans (card_le_card ?_) (hu.trans (le_max_left ..))
      intro j hj
      rw [mem_support_iff, coeff_mul_C]
      exact mul_ne_zero (mem_support_iff.mp hj) (pow_ne_zero _ hne)
    obtain ⟨b, L, R, hb, hl, -, hb', hw, hx, hr⟩ := hC A h (Nat.pos_of_ne_zero hd)
    obtain ⟨S, hs, hS⟩ := geometric hx h (hr.le.trans h) N
    refine le_trans (hK P R (low_unit ha hl hx) (by omega) ?_ hq) (le_max_right ..)
    have hb0 : ¬ X ∣ A ^ k := fun he ↦ ha (prime_X.dvd_of_dvd_pow he)
    obtain ⟨s, g, hcard, hg, hloc⟩ := short_blocks (P := P) hb0 rfl rfl hu hq
    rw [hg, Finset.sum_mul]
    refine le_trans (terms_sum (n := u * v ^ k) ?_) (Nat.mul_le_mul_right _ hcard)
    intro i hi
    obtain ⟨hi', hd', hgi⟩ := hloc i hi
    apply reduce_block hi' _ hS hgi hs
    rw [one_mul] at hb'
    rw [natDegree_pow] at hd'
    have h₁ := Nat.mul_le_mul_left (spanBound u q * k) (hb'.trans (Nat.mul_le_mul_right L hb))
    have h₂ := Nat.mul_lt_mul_of_pos_left hw (show 0 < N by unfold N; omega)
    rw [Nat.mul_assoc] at h₁
    have h₃ : 2 * (spanBound u q * (k * A.natDegree)) < N * L := by
      unfold N
      rw [add_mul, one_mul, Nat.mul_assoc 2, Nat.mul_assoc (spanBound u q * k)]
      omega
    rw [show N * (2 * k * R.natDegree) = 2 * (N * k * R.natDegree) by ring] at h₂
    omega

/-! ## Euler elimination -/

-- The Euler operator preserves precision at zero and does not increase degree.
private def E (P : ℚ[X]) := X * derivative P

private lemma coeff_E (P : ℚ[X]) (j : ℕ) : (E P).coeff j = j * P.coeff j := by
  cases j with
  | zero => simp [E]
  | succ j => rw [E, coeff_X_mul, coeff_derivative, Nat.cast_succ, mul_comm]

private lemma degree_E (P : ℚ[X]) : (E P).natDegree ≤ P.natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  rw [coeff_E, coeff_eq_zero_of_natDegree_lt hn, mul_zero]

private lemma dvd_E {P : ℚ[X]} {N : ℕ} (h : X ^ N ∣ P) : X ^ N ∣ E P := by
  apply X_pow_dvd_iff.mpr
  intro j hj
  rw [coeff_E, X_pow_dvd_iff.mp h _ hj, mul_zero]

private lemma euler_relation {W R : ℚ[X]} {N a : ℕ} (hw : ¬ X ∣ W)
    (h : X ^ N ∣ W ^ 2 - R ^ a) : X ^ N ∣ 2 * R * E W - (a : ℚ[X]) * E R * W := by
  apply prime_X.pow_dvd_of_dvd_mul_left N hw
  have e : W * (2 * R * E W - (a : ℚ[X]) * E R * W) =
      R * E (W ^ 2 - R ^ a) - (a : ℚ[X]) * E R * (W ^ 2 - R ^ a) := by
    unfold E
    rw [map_sub, derivative_pow, derivative_pow, C_eq_natCast, C_eq_natCast]
    cases a with
    | zero => simp; ring
    | succ a => simp only [Nat.add_sub_cancel, Nat.cast_ofNat, pow_succ]; ring
  rw [e]
  exact dvd_sub (dvd_mul_of_dvd_right (dvd_E h) _) (dvd_mul_of_dvd_right h _)

private def kill (m : ℕ) (T : ℚ[X]) := 2 * (E T - m * T)

private lemma coeff_kill (m : ℕ) (T : ℚ[X]) (i : ℕ) :
    (kill m T).coeff i = 2 * ((i : ℚ) - m) * T.coeff i := by
  unfold kill
  rw [two_mul, coeff_add, coeff_sub, coeff_E, coeff_natCast_mul]
  ring

private lemma kill_lt {m : ℕ} {T : ℚ[X]} (hm : m ∈ T.support) :
    #(kill m T).support < #T.support := by
  apply lt_of_le_of_lt _ (card_lt_card (erase_ssubset hm))
  apply card_le_card
  intro j hj
  rw [mem_support_iff, coeff_kill] at hj
  refine mem_erase.mpr ⟨?_, mem_support_iff.mpr (right_ne_zero_of_mul hj)⟩
  rintro rfl
  simp at hj

private lemma euler_step {W R T F : ℚ[X]} {N a : ℕ} (hw : ¬ X ∣ W)
    (h : X ^ N ∣ W ^ 2 - R ^ a) (hf : X ^ N ∣ F - W * T) (m : ℕ) :
    ∃ G : ℚ[X], G.natDegree ≤ F.natDegree + R.natDegree ∧
      X ^ N ∣ G - W * R * kill m T := by
  refine ⟨R * kill m F - (a : ℚ[X]) * E R * F, ?_, ?_⟩
  · have hk : (kill m F).natDegree ≤ F.natDegree := by
      unfold kill
      refine natDegree_mul_le.trans ?_
      rw [natDegree_ofNat, zero_add]
      refine (natDegree_sub_le ..).trans (max_le (degree_E F) (natDegree_mul_le.trans ?_))
      rw [natDegree_natCast, zero_add]
    refine (natDegree_sub_le ..).trans (max_le (natDegree_mul_le.trans ?_)
      (natDegree_mul_le.trans ?_))
    · rw [add_comm]; exact Nat.add_le_add_right hk _
    · have hd := natDegree_mul_le (p := (a : ℚ[X])) (q := E R)
      rw [natDegree_natCast, zero_add] at hd
      have := degree_E R
      omega
  · have he : R * kill m F - (a : ℚ[X]) * E R * F - W * R * kill m T =
        R * kill m (F - W * T) - (a : ℚ[X]) * E R * (F - W * T) +
          (2 * R * E W - (a : ℚ[X]) * E R * W) * T := by
      unfold kill E
      rw [map_sub, derivative_mul]
      ring
    rw [he]
    have hk : X ^ N ∣ kill m (F - W * T) :=
      dvd_mul_of_dvd_right (dvd_sub (dvd_E hf) (dvd_mul_of_dvd_right hf _)) _
    exact dvd_add (dvd_sub (dvd_mul_of_dvd_right hk _) (dvd_mul_of_dvd_right hf _))
      (dvd_mul_of_dvd_left (euler_relation hw h) _)

private lemma square_of_single {W R T F : ℚ[X]} {N k m : ℕ} (hf : F ≠ 0)
    (hw : X ^ N ∣ W ^ 2 - R ^ (2 * k + 1)) (ha : X ^ N ∣ F - W * T)
    (hm : m ≤ F.natDegree) (ht : X ^ N ∣ kill m T)
    (hd : 2 * F.natDegree + (2 * k + 1) * R.natDegree < N) :
    ∃ A : ℚ[X], R = A ^ 2 := by
  let M := C (T.coeff m) * X ^ m
  have hx : X ^ N ∣ T - M := by
    apply X_pow_dvd_iff.mpr
    intro j hj
    rw [coeff_sub, show M = _ from rfl, coeff_C_mul_X_pow]
    split
    · next he => rw [he, sub_self]
    · next he =>
      have h := X_pow_dvd_iff.mp ht j hj
      rw [coeff_kill] at h
      have hjm : (j : ℚ) - m ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast he)
      rw [sub_zero]
      exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero (by decide) hjm)
  have he : X ^ N ∣ F - W * M := by
    simpa only [mul_sub, sub_add_sub_cancel] using dvd_add ha (dvd_mul_of_dvd_right hx W)
  have hh := dvd_add (he.trans (sub_dvd_pow_sub_pow _ _ 2)) (dvd_mul_of_dvd_left hw (M ^ 2))
  rw [mul_pow, sub_mul, sub_add_sub_cancel] at hh
  have eq : F ^ 2 = R ^ (2 * k + 1) * M ^ 2 := by
    apply sub_eq_zero.mp
    apply eq_zero_of_dvd_of_natDegree_lt hh
    rw [natDegree_X_pow]
    refine (natDegree_sub_le ..).trans_lt (max_lt ?_ (natDegree_mul_le.trans_lt ?_))
    · rw [natDegree_pow]; omega
    · have hM : M.natDegree ≤ m := (natDegree_C_mul_le _ _).trans_eq (natDegree_X_pow ..)
      rw [natDegree_pow, natDegree_pow]; omega
  have eq' : F ^ 2 = (R ^ k * M) ^ 2 * R := by
    rw [eq, pow_succ, Nat.mul_comm 2 k, pow_mul]; ring
  have hn : R ^ k * M ≠ 0 := by
    intro e
    rw [e, zero_pow (by decide : 2 ≠ 0), zero_mul] at eq'
    exact pow_ne_zero 2 hf eq'
  have hdvd : (R ^ k * M) ^ 2 ∣ F ^ 2 := ⟨R, eq'⟩
  obtain ⟨A, hA⟩ := (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp hdvd
  rw [hA, mul_pow] at eq'
  exact ⟨A, (mul_left_cancel₀ (pow_ne_zero 2 hn) eq').symm⟩

-- If F agrees with W times a sparse T, and W² agrees with an odd power of R, kill one
-- term of T at a time. At each step F grows by at most deg R. When the next F vanishes,
-- the preceding relation is a monomial times a square root, and its square is exact.
private lemma square_low {W R T F : ℚ[X]} {N k : ℕ} (hr : ¬ X ∣ R) (hw : ¬ X ∣ W)
    (hf : F ≠ 0) (hs : X ^ N ∣ W ^ 2 - R ^ (2 * k + 1)) (ha : X ^ N ∣ F - W * T)
    (hd : 2 * F.natDegree + (4 * #T.support + (2 * k + 1)) * R.natDegree < N) :
    ∃ A : ℚ[X], R = A ^ 2 := by
  have hx := X_pow_dvd_iff.mp ha F.natDegree (by omega)
  rw [coeff_sub] at hx
  have hne := mem_support_iff.mp (natDegree_mem_support_of_ne_zero hf)
  rw [sub_eq_zero.mp hx, coeff_mul] at hne
  obtain ⟨⟨i, m⟩, him, h⟩ := exists_ne_zero_of_sum_ne_zero hne
  have hm : m ∈ T.support := mem_support_iff.mpr (right_ne_zero_of_mul h)
  have hmi : i + m = F.natDegree := mem_antidiagonal.mp him
  obtain ⟨G, hG, hG'⟩ := euler_step hw hs ha m
  have hw' : ¬ X ∣ W * R := fun he ↦ (prime_X.dvd_or_dvd he).elim hw hr
  have hlt := kill_lt hm
  by_cases hg : G = 0
  · rw [hg, zero_sub, dvd_neg] at hG'
    apply square_of_single hf hs ha (show m ≤ F.natDegree by omega)
      (prime_X.pow_dvd_of_dvd_mul_left N hw' hG')
    rw [add_mul] at hd
    omega
  · have hs' : X ^ N ∣ (W * R) ^ 2 - R ^ (2 * (k + 1) + 1) := by
      rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 2 by omega, pow_add, mul_pow, ← sub_mul]
      exact dvd_mul_of_dvd_left hs _
    apply square_low hr hw' hg hs' hG'
    have hh := Nat.mul_le_mul_right R.natDegree (show 4 * #(kill m T).support +
      (2 * (k + 1) + 1) + 2 ≤ 4 * #T.support + (2 * k + 1) by omega)
    rw [add_mul] at hh
    omega
termination_by #T.support

/-! ## Producing a sparse multiple -/

-- Polynomial Newton iteration for an inverse square root, with powers of R clearing
-- denominators. Each iteration doubles the precision and triples the odd exponent.
private lemma newton (m n : ℕ) : ∃ k v : ℕ, ∀ (Q R : ℚ[X]) (L : ℕ),
    #Q.support ≤ m → #R.support ≤ m → X ^ L ∣ Q - R →
      ∃ S : ℚ[X], #S.support ≤ v ∧ X ^ (2 ^ n * L) ∣ Q * S ^ 2 - R ^ (2 * k + 1) := by
  induction n with
  | zero =>
    refine ⟨0, 1, fun Q R L _ _ h ↦ ⟨1, ?_, ?_⟩⟩
    · simpa using card_supp_le_succ_natDegree (1 : ℚ[X])
    · simpa using h
  | succ n ih =>
    obtain ⟨k, v, h⟩ := ih
    refine ⟨3 * k + 1, v * (m ^ (2 * k + 1) + m * v ^ 2), fun Q R L hq hr hx ↦ ?_⟩
    obtain ⟨S, hv, hs⟩ := h Q R L hq hr hx
    let c := C (1 / 2 : ℚ)
    let A := R ^ (2 * k + 1)
    refine ⟨c * S * (3 * A - Q * S ^ 2), ?_, ?_⟩
    · have hc : #c.support ≤ 1 := (card_supp_le_succ_natDegree c).trans (by simp [c])
      have ht : #(3 * A).support ≤ m ^ (2 * k + 1) := by
        have h3 : #(3 : ℚ[X]).support ≤ 1 :=
          (card_supp_le_succ_natDegree _).trans (by rw [natDegree_ofNat])
        simpa only [one_mul] using card_support_mul_le.trans
          (Nat.mul_le_mul h3 (terms_pow hr (2 * k + 1)))
      apply card_support_mul_le.trans
      refine Nat.mul_le_mul (card_support_mul_le.trans ?_) ((terms_sub ..).trans ?_)
      · simpa only [one_mul] using Nat.mul_le_mul hc hv
      exact Nat.add_le_add ht (card_support_mul_le.trans (Nat.mul_le_mul hq (terms_pow hv 2)))
    · have hc : 4 * c ^ 2 = 1 := by
        rw [show (4 : ℚ[X]) = C 4 from (map_ofNat C 4).symm, ← map_pow, ← map_mul,
          show (4 : ℚ) * (1 / 2) ^ 2 = 1 by norm_num, map_one]
      have he : Q * (c * S * (3 * A - Q * S ^ 2)) ^ 2 - A ^ 3 =
          (Q * S ^ 2 - A) ^ 2 * (c ^ 2 * (Q * S ^ 2 - 4 * A)) := by
        linear_combination A ^ 3 * hc
      rw [show 2 * (3 * k + 1) + 1 = (2 * k + 1) * 3 by omega, pow_mul R, he,
        pow_succ 2 n, Nat.mul_right_comm (2 ^ n), pow_mul X]
      exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hs 2) _

private lemma terms_of_square_approx {P T : ℚ[X]} {N : ℕ} (hp : ¬ X ∣ P)
    (hd : P.natDegree < N) (h : X ^ N ∣ T ^ 2 - P ^ 2) : #P.support ≤ #T.support := by
  rw [sq_sub_sq] at h
  by_cases he : X ∣ T + P
  · have hn : ¬ X ∣ T - P := by
      intro hx
      have hh := dvd_sub he hx
      rw [show T + P - (T - P) = 2 * P by ring] at hh
      apply hp
      apply (prime_X.dvd_or_dvd hh).resolve_left
      rw [X_dvd_iff, ← C_ofNat, coeff_C_zero]
      decide
    have hx := prime_X.pow_dvd_of_dvd_mul_right N hn h
    rw [add_comm, ← sub_neg_eq_add] at hx
    simpa only [support_neg] using terms_of_approx hd hx
  · exact terms_of_approx hd ((dvd_sub_comm).mp (prime_X.pow_dvd_of_dvd_mul_left N he h))

-- An approximation accurate past the Euler elimination cost forces R to be a square.
-- Once R = A², the same approximation bounds the number of terms of P A^(2k+1).
private lemma sparse_multiple {P R S : ℚ[X]} {N k u : ℕ} (hp : ¬ X ∣ P) (hr : ¬ X ∣ R)
    (hs : X ^ N ∣ P ^ 2 * S ^ 2 - R ^ (2 * k + 1)) (hu : #(P ^ 2 * S).support ≤ u)
    (hd : 2 * P.natDegree + (4 * u + 3 * (2 * k + 1)) * R.natDegree < N) :
    ∃ A : ℚ[X], R = A ^ 2 ∧ #(P * A ^ (2 * k + 1)).support ≤ u := by
  have hR : R ≠ 0 := fun he ↦ hr (he.symm ▸ dvd_zero _)
  have hP : P ≠ 0 := fun he ↦ hp (he.symm ▸ dvd_zero _)
  have hW : ¬ X ∣ P * S := by
    intro h
    have he := (dvd_pow_self X (show N ≠ 0 by omega)).trans hs
    rw [← mul_pow] at he
    exact hr (prime_X.dvd_of_dvd_pow ((dvd_sub_right (h.trans (dvd_pow_self _
      (by decide : 2 ≠ 0)))).mp he))
  have hF : X ^ N ∣ P * R ^ (2 * k + 1) - P * S * (P ^ 2 * S) := by
    rw [show P * S * (P ^ 2 * S) = P * (P ^ 2 * S ^ 2) by ring, ← mul_sub]
    exact dvd_mul_of_dvd_right (dvd_sub_comm.mp hs) _
  have hdeg : 2 * (P * R ^ (2 * k + 1)).natDegree +
      (4 * #(P ^ 2 * S).support + (2 * k + 1)) * R.natDegree < N := by
    rw [natDegree_mul hP (pow_ne_zero _ hR), natDegree_pow]
    have hu' := Nat.mul_le_mul_right R.natDegree (Nat.mul_le_mul_left 4 hu)
    rw [add_mul, Nat.mul_assoc 3] at hd
    rw [add_mul (4 * _)]
    omega
  obtain ⟨A, hA⟩ := square_low hr hW (mul_ne_zero hP (pow_ne_zero _ hR))
    (by rw [mul_pow]; exact hs) hF hdeg
  refine ⟨A, hA, (terms_of_square_approx (N := N) (prime_X.not_dvd_mul hp ?_) ?_ ?_).trans hu⟩
  · intro ha
    exact hr (hA.symm ▸ (prime_X.dvd_of_dvd_pow ha).trans (dvd_pow_self _ (by decide : 2 ≠ 0)))
  · apply natDegree_mul_le.trans_lt
    rw [natDegree_pow]
    have hl : A.natDegree ≤ R.natDegree := by rw [hA, natDegree_pow]; omega
    have := Nat.mul_le_mul_left (2 * k + 1) hl
    rw [add_mul, Nat.mul_assoc 3] at hd
    omega
  · rw [mul_pow, mul_pow, ← pow_mul A, Nat.mul_comm (2 * k + 1), pow_mul A, ← hA]
    convert dvd_mul_of_dvd_right hs (P ^ 2) using 1
    ring

private lemma bound_normalized (m : ℕ) :
    ∃ K, ∀ P : ℚ[X], ¬ X ∣ P → #(P ^ 2).support ≤ m → #P.support ≤ K := by
  induction m with
  | zero =>
    refine ⟨0, fun P hp h ↦ ?_⟩
    have he := card_support_eq_zero.mp (Nat.eq_zero_of_le_zero h)
    exact (hp (prime_X.dvd_of_dvd_pow (he.symm ▸ dvd_zero _ : X ∣ P ^ 2))).elim
  | succ m ih =>
    obtain ⟨M, hm⟩ := ih
    choose k v hn using fun b ↦ newton (m + 1) (b + 1)
    let u := fun b ↦ (m + 1) * v b
    let cost := fun b ↦ 4 * u b + 3 * (2 * k b + 1)
    obtain ⟨C, hC⟩ := gap_bound (m + 1) cost 1
    choose K hK using fun b ↦ remove_multiplier M (u b) (m + 1) (2 * k b + 1)
    refine ⟨max 1 ((range (C + 1)).sup K), fun P hp h ↦ ?_⟩
    by_cases hd : (P ^ 2).natDegree = 0
    · rw [natDegree_pow] at hd
      exact (card_supp_le_succ_natDegree P).trans (by omega)
    obtain ⟨b, L, R, hb, hl, -, hb', hw, hx, hr⟩ := hC (P ^ 2) h (Nat.pos_of_ne_zero hd)
    obtain ⟨S, hv, hs⟩ := hn b _ _ L h (hr.le.trans h) hx
    have hR := low_unit (fun he ↦ hp (prime_X.dvd_of_dvd_pow he)) hl hx
    have hdeg : 2 * P.natDegree + cost b * R.natDegree < 2 ^ (b + 1) * L := by
      rw [one_mul, natDegree_pow] at hb'
      have hpow := Nat.mul_le_mul_right L (Nat.lt_two_pow_self (n := b + 1)).le
      rw [add_mul, one_mul] at hpow
      omega
    obtain ⟨A, hA, hu⟩ := sparse_multiple hp hR hs
      (card_support_mul_le.trans (Nat.mul_le_mul h hv)) hdeg
    rw [hA] at hr hR
    have ha : ¬ X ∣ A := fun he ↦ hR (he.trans (dvd_pow_self _ (by decide : 2 ≠ 0)))
    have hk := hK b P A ha (hm A ha (by omega)) hu h
    exact hk.trans ((le_sup (f := K) (mem_range.mpr (Nat.lt_succ_of_le hb))).trans
      (le_max_right ..))

private lemma terms_shift (P : ℚ[X]) (i : ℕ) : #(X ^ i * P).support = #P.support := by
  apply le_antisymm
  · exact card_support_mul_le.trans (by rw [support_X_pow, card_singleton, one_mul])
  · apply card_le_card_of_injOn (fun j ↦ j + i)
    · intro j hj
      exact mem_support_iff.mpr (by rw [coeff_X_pow_mul]; exact mem_support_iff.mp hj)
    · exact fun _ _ _ _ he ↦ Nat.add_right_cancel he

end

@[expose] public section

/-- Erdős Problem 485: `f(k) → ∞`, where `f(k)` is the least number of nonzero terms of `P ^ 2`
over `P ∈ ℚ[x]` with exactly `k` nonzero terms. Unfolded: for every `M` there is `K` such that the
square of every rational polynomial with at least `K` nonzero terms has at least `M` nonzero
terms. -/
def squareTermCountTendsToInfinity : Prop :=
  ∀ M : ℕ, ∃ K : ℕ, ∀ P : Polynomial ℚ, K ≤ P.support.card → M ≤ (P ^ 2).support.card

/--
Resolved true: Schinzel proved `f(k) > log log k / log 2` (for coefficients in any field of
characteristic `0` or large characteristic); Schinzel and Zannier improved this to `f(k) ≫ log k`.
Source: T. F. Bloom, Erdős Problems, Problem #485, https://www.erdosproblems.com/485 (status
PROVED); resolution: A. Schinzel, On the number of terms of a power of a polynomial, Acta Arith.
(1987), 55-70, erdosproblems.com/485: Schinzel proved f(k) > log log k / log 2; Schinzel and Zannier
improved this to f(k) ≫ log k, https://www.erdosproblems.com/485.
-/
public theorem squareTermCountTendsToInfinity_holds : squareTermCountTendsToInfinity := by
  intro M
  obtain ⟨K, hK⟩ := bound_normalized M
  refine ⟨K + 1, fun P hp ↦ ?_⟩
  have hn : P ≠ 0 := by rintro rfl; simp at hp
  let i := P.natTrailingDegree
  have hd : X ^ i ∣ P := X_pow_dvd_iff.mpr fun _ h ↦ coeff_eq_zero_of_lt_natTrailingDegree h
  obtain ⟨A, hA⟩ := hd
  have ha : ¬ X ∣ A := by
    have he : P.coeff (0 + i) ≠ 0 := by
      rw [zero_add]
      exact mem_support_iff.mp (natTrailingDegree_mem_support_of_ne_zero hn)
    rw [hA, coeff_X_pow_mul] at he
    exact mt X_dvd_iff.mp he
  rw [hA, terms_shift] at hp
  rw [hA, mul_pow, ← pow_mul, terms_shift]
  by_contra! h
  exact (Nat.not_succ_le_self K) (hp.trans (hK A ha h.le))

end

end MathlibExt.NumberTheory.SquareOfSparsePolynomialErdosProblem485Wanted
