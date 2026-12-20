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
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Terms in squares of rational polynomials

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

end

end MathlibExt.NumberTheory.SquareOfSparsePolynomialErdosProblem485Wanted
