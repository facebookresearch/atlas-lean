/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.PolynomialGrowthWordProblemKourovka5Problem68.GramScales
import MathlibExt.GroupTheory.PolynomialGrowthWordProblemKourovka5Problem68.InteriorEstimate

/-!
# Finite dimension of the space of normalized Lipschitz harmonic functions
-/

noncomputable section

namespace MathlibExt.GroupTheory.PolynomialGrowth

variable {G : Type} [Group G] {m k : ℕ} (P : Group.Generators G (Fin m))

private theorem bessel {r R : ℕ} (hr : r ≤ R) {v : Fin k → harmonic P}
    (hv : Orthonormal ℝ (restrict P (4 * R) ∘ v)) {x : G} (hx : x ∈ ball P R) :
    ∑ i, (∑ y ∈ ball P r, (v i).val (x * y)) ^ 2 ≤ ((ball P r).card : ℝ) := by
  classical
  let A := (ball P r).image (x * ·)
  have hA : A ⊆ ball P (4 * R) := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
    simp only [mem_ball] at hx hy ⊢
    have := P.wordLength_mul_le x y
    omega
  let a (z : G) : ℝ := if z ∈ A then 1 else 0
  let b : EuclideanSpace ℝ (ball P (4 * R)) := WithLp.toLp 2 fun z => a z.val
  have ha (f : G → ℝ) : (∑ z ∈ ball P (4 * R), a z * f z) = ∑ y ∈ ball P r, f (x * y) := by
    simp only [a, ite_mul, one_mul, zero_mul, Finset.sum_ite_mem, Finset.inter_eq_right.mpr hA]
    exact Finset.sum_image (Equiv.mulLeft x).injective.injOn
  have hb : ‖b‖ ^ 2 = ((ball P r).card : ℝ) := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs]
    change (∑ z : ball P (4 * R), a z.val ^ 2) = _
    rw [Finset.sum_coe_sort _ (fun z => a z ^ 2)]
    simpa [a, ite_pow, Finset.sum_ite_mem, Finset.inter_eq_right.mpr hA, A,
      Finset.card_image_of_injective _ (Equiv.mulLeft x).injective] using ha (fun _ => 1)
  have hb' (i : Fin k) : inner ℝ (restrict P (4 * R) (v i)) b =
      ∑ y ∈ ball P r, (v i).val (x * y) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, Pi.star_apply, star_trivial]
    exact (Finset.sum_coe_sort _ (fun z => a z * (v i).val z)).trans (ha _)
  have := hv.sum_inner_products_le (s := Finset.univ) b
  simpa only [Function.comp_apply, hb', Real.norm_eq_abs, sq_abs, hb] using this

private lemma sum_estimate {α : Type} (s : Finset α) (f : α → ℝ) (a : ℝ) :
    (s.card : ℝ) * (s.card * a ^ 2) ≤
      2 * (∑ i ∈ s, f i) ^ 2 + 2 * s.card * ∑ i ∈ s, (f i - a) ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) (fun i => f i - a)
  simp only [one_mul, one_pow, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] at h
  nlinarith [sq_nonneg (2 * (∑ i ∈ s, f i) - s.card * a)]

private theorem total_mass {r R : ℕ} (hr : r ≤ R) {v : Fin k → harmonic P}
    (hv : Orthonormal ℝ (restrict P (4 * R) ∘ v)) :
    (R : ℝ) ^ 2 * (ball P r).card * (∑ i, mass P R (v i)) ≤
      2 * (R : ℝ) ^ 2 * (ball P R).card +
        2 * k * (r : ℝ) ^ 2 * (ball P r).card * (ball P 1).card := by
  let t : ℝ := (ball P r).card
  have ht : 0 < t := Nat.cast_pos.mpr (ball_pos P r)
  let b (i : Fin k) (x : G) := (∑ y ∈ ball P r, (v i).val (x * y)) ^ 2
  let e (i : Fin k) (x y : G) := ((v i).val (x * y) - (v i).val x) ^ 2
  have hi (i : Fin k) : (R : ℝ) ^ 2 * (t * (t * mass P R (v i))) ≤
      2 * (R : ℝ) ^ 2 * (∑ x ∈ ball P R, b i x) +
        2 * t * (t * ((r : ℝ) ^ 2 * (ball P 1).card)) := by
    have he : (R : ℝ) ^ 2 * (∑ x ∈ ball P R, ∑ y ∈ ball P r, e i x y) ≤
        t * ((r : ℝ) ^ 2 * (ball P 1).card) := by
      rw [Finset.sum_comm, Finset.mul_sum]
      have hm : mass P (4 * R) (v i) = 1 := by
        rw [← restrict_sq, show ‖restrict P (4 * R) (v i)‖ = 1 from hv.1 i, one_pow]
      simpa only [t, nsmul_eq_mul] using (ball P r).sum_le_card_nsmul
        (fun y => (R : ℝ) ^ 2 * ∑ x ∈ ball P R, e i x y) ((r : ℝ) ^ 2 * (ball P 1).card)
        (fun y hy => by simpa only [hm, mul_one] using translation_bound P (v i) hr hy)
    have h := Finset.sum_le_sum (s := ball P R) (fun x _ =>
      sum_estimate (ball P r) (fun y => (v i).val (x * y)) ((v i).val x))
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum] at h
    change t * (t * mass P R (v i)) ≤ 2 * (∑ x ∈ ball P R, b i x) +
      2 * t * ∑ x ∈ ball P R, ∑ y ∈ ball P r, e i x y at h
    linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg (R : ℝ)),
      mul_le_mul_of_nonneg_left he ht.le]
  have hb : (∑ i, ∑ x ∈ ball P R, b i x) ≤ (ball P R).card * t := by
    rw [Finset.sum_comm]
    simpa only [nsmul_eq_mul] using (ball P R).sum_le_card_nsmul (fun x => ∑ i, b i x) t
      (fun x hx => bessel P hr hv hx)
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hi i)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  apply le_of_mul_le_mul_left _ ht
  change t * ((R : ℝ) ^ 2 * t * _ ) ≤ t * (_ + 2 * k * (r : ℝ) ^ 2 * t * (ball P 1).card)
  linarith only [h, mul_le_mul_of_nonneg_left hb (sq_nonneg (R : ℝ))]

private theorem dimension_bound (hp : P.HasPolynomialGrowth) :
    ∃ N : ℕ, ∀ {k : ℕ} (u : Fin k → harmonic P), LinearIndependent ℝ u → k ≤ N := by
  obtain ⟨_, C, d, hg⟩ := hp
  let A : ℕ := 4 ^ (2 * d + 3)
  let m₁ := (ball P 1).card
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (4 * A * m₁) (by decide : 1 < (4 : ℕ))
  let L := n + 1
  have hL : 0 < L := Nat.succ_pos _
  have hs : 4 * (A : ℝ) * m₁ ≤ ((4 : ℝ) ^ L) ^ 2 := by
    have : 4 * A * m₁ ≤ (4 ^ L) ^ 2 := by
      rw [← pow_mul]
      exact hn.le.trans (Nat.pow_le_pow_right (by decide) (by omega))
    exact_mod_cast this
  refine ⟨4 * A * A ^ L, fun {k} u hu => ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact Nat.zero_le _
  obtain ⟨r, hr, hv⟩ := good_scale P hg hk hu hL
  let R := 4 ^ L * r
  obtain ⟨hb, v, hv, hlow⟩ := hv
  have hbr : (0 : ℝ) < (ball P r).card := Nat.cast_pos.mpr (ball_pos P r)
  have hr' : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hrR : r ≤ R := Nat.le_mul_of_pos_left _ (by positivity)
  have htot := total_mass P hrR hv
  have hb' : ((ball P R).card : ℝ) ≤ (A : ℝ) ^ L * (ball P r).card := by
    rw [card_ball, card_ball]
    exact_mod_cast hb
  have hlow' : (k : ℝ) ≤ A * (∑ i, mass P R (v i)) := by
    simpa only [A, Nat.cast_pow, Nat.cast_ofNat] using hlow
  have hA : (0 : ℝ) ≤ A := Nat.cast_nonneg _
  have hR : (R : ℝ) ^ 2 = ((4 : ℝ) ^ L) ^ 2 * (r : ℝ) ^ 2 := by
    simp [R, mul_pow]
  rw [hR] at htot
  have h : (k : ℝ) ≤ 4 * A * (A : ℝ) ^ L := by
    apply le_of_mul_le_mul_left _ (show 0 < ((4 : ℝ) ^ L) ^ 2 * (r : ℝ) ^ 2 *
      (ball P r).card from by positivity)
    unfold m₁ at hs
    linarith only [mul_le_mul_of_nonneg_left htot hA,
      mul_le_mul_of_nonneg_left hlow' (show 0 ≤ ((4 : ℝ) ^ L) ^ 2 * (r : ℝ) ^ 2 *
        (ball P r).card from by positivity),
      mul_le_mul_of_nonneg_left hs (show 0 ≤ (k : ℝ) * (r : ℝ) ^ 2 *
        (ball P r).card from by positivity),
      mul_le_mul_of_nonneg_left hb' (show 0 ≤ (A : ℝ) * ((4 : ℝ) ^ L) ^ 2 *
        (r : ℝ) ^ 2 from by positivity)]
  exact_mod_cast h

/-- Normalized Lipschitz harmonic functions on a group of polynomial growth form a
finite-dimensional real vector space. -/
public theorem harmonic_finite (hp : P.HasPolynomialGrowth) : FiniteDimensional ℝ (harmonic P) := by
  obtain ⟨N, hN⟩ := dimension_bound P hp
  let ι := Module.Basis.ofVectorSpaceIndex ℝ (harmonic P)
  let b := Module.Basis.ofVectorSpace ℝ (harmonic P)
  rcases finite_or_infinite ι with hf | hi
  · exact Module.Finite.of_basis b
  let e : Fin (N + 1) → ι := Infinite.natEmbedding ι ∘ Fin.val
  have he : Function.Injective e := (Infinite.natEmbedding ι).injective.comp Fin.val_injective
  exact (Nat.not_succ_le_self N (hN _ (b.linearIndependent.comp e he))).elim

end MathlibExt.GroupTheory.PolynomialGrowth
