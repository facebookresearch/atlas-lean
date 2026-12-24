/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Rank
import MathlibExt.LinearAlgebra.Matrix.RankAddGeneral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The Hermitian nullspace criterion for complex phase retrieval

Lifting a signal to its rank-one outer product turns the intensity measurements into linear
measurements on Hermitian matrices. A collision gives a difference of two outer products of
rank at most two. In the other direction, a low-rank matrix in the kernel has at most two
nonzero spectral terms. Opposite signs yield a collision directly; for equal signs,
nonnegativity forces the intensities of each term to vanish separately.
-/

@[expose] public section

open Finset
open scoped ComplexOrder ComplexConjugate

namespace Matrix
namespace PhaseRetrieval

variable {n : ℕ}

private abbrev V (n : ℕ) := Fin n → ℂ
private abbrev M (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
private def outer (x : V n) : M n := vecMulVec x (star x)
private def measure (f : V n) (H : M n) := star f ⬝ᵥ (H *ᵥ f)

private lemma measure_outer (f x : V n) : measure f (outer x) = ((‖star f ⬝ᵥ x‖ ^ 2 : ℝ) : ℂ) := by
  unfold measure outer
  rw [vecMulVec_mulVec, dotProduct_smul]
  change (star f ⬝ᵥ x) * (star x ⬝ᵥ f) = _
  rw [mul_comm, star_dotProduct x f, Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
    Complex.sq_norm]

private lemma outer_scale (c : ℂ) (x : V n) : outer (c • x) = (‖c‖ ^ 2 : ℝ) • outer x := by
  ext i j
  change (c * x i) * star (c * x j) = _
  simp only [star_mul, Matrix.smul_apply, outer, vecMulVec_apply, Pi.star_apply, Complex.real_smul,
    Complex.sq_norm, Complex.normSq_eq_conj_mul_self, Complex.star_def]
  ring

private lemma outer_eq_iff (x y : V n) : outer x = outer y ↔ ∃ c : ℂ, ‖c‖ = 1 ∧ y = c • x := by
  constructor
  · intro h
    have hnorm (i : Fin n) : ‖x i‖ = ‖y i‖ := by
      have e := congrArg (fun A : M n ↦ ‖A i i‖) h
      simp [outer, vecMulVec_apply] at e
      nlinarith [norm_nonneg (x i), norm_nonneg (y i)]
    by_cases hy : y = 0
    · have hx : x = 0 := by ext i; apply norm_eq_zero.mp; rw [hnorm, hy]; simp
      exact ⟨1, by simp, by simp [hx, hy]⟩
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hy
    change y j ≠ 0 at hj
    refine ⟨star (x j) / star (y j), by simp [hnorm, hj], ?_⟩
    funext i
    have e := congrFun (congrFun h i) j
    change x i * star (x j) = y i * star (y j) at e
    change y i = star (x j) / star (y j) * x i
    field_simp [hj]; linear_combination -e
  · rintro ⟨c, hc, rfl⟩; rw [outer_scale, hc]; simp

private lemma two_terms (H : M n) (hH : H.IsHermitian) (hr : H.rank ≤ 2) :
    ∃ a b : ℝ, ∃ x y : V n, H = a • outer x + b • outer y := by
  classical
  let e := hH.eigenvalues
  let U : M n := hH.eigenvectorUnitary.val
  let v (i : Fin n) := U.col i
  let s := univ.filter fun i ↦ e i ≠ 0
  have hcard : s.card ≤ 2 := by
    simpa only [hH.rank_eq_card_non_zero_eigs, Fintype.card_subtype, s, e] using hr
  have hex : H = ∑ i ∈ s, e i • outer (v i) := by
    have hspec := hH.spectral_theorem
    change H = U * diagonal (fun i ↦ ((e i : ℝ) : ℂ)) * Uᴴ at hspec
    rw [hspec]; ext i j; rw [Matrix.mul_apply]
    simp only [mul_diagonal, conjTranspose_apply, Matrix.sum_apply, Matrix.smul_apply, outer,
      vecMulVec_apply, Pi.star_apply, v, Matrix.col_apply, Complex.real_smul]
    rw [Finset.sum_filter]; apply sum_congr rfl; intro k _
    by_cases h : e k = 0 <;> simp [h]; ring
  have hcases : s.card = 0 ∨ s.card = 1 ∨ s.card = 2 := by omega
  rcases hcases with h | h | h
  · refine ⟨0, 0, 0, 0, ?_⟩; simpa [card_eq_zero.mp h] using hex
  · obtain ⟨i, hi⟩ := card_eq_one.mp h
    refine ⟨e i, 0, v i, 0, ?_⟩; simpa [hi] using hex
  · obtain ⟨i, j, hij, he⟩ := card_eq_two.mp h
    refine ⟨e i, e j, v i, v j, ?_⟩; simpa [he, hij] using hex

private lemma absorb (a : ℝ) (x : V n) :
    ∃ u : V n, a • outer x = outer u ∨ a • outer x = -outer u := by
  refine ⟨((Real.sqrt |a| : ℝ) : ℂ) • x, ?_⟩
  rw [outer_scale]
  simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (abs_nonneg _)]
  rcases le_total 0 a with ha | ha
  · exact Or.inl (by rw [abs_of_nonneg ha])
  · exact Or.inr (by rw [abs_of_nonpos ha, neg_smul, neg_neg])

private lemma measure_add (f : V n) (S T : M n) :
    measure f (S + T) = measure f S + measure f T := by
  simp [measure, add_mulVec, dotProduct_add]

private lemma measure_neg (f : V n) (S : M n) : measure f (-S) = -measure f S := by
  simp [measure, neg_mulVec, dotProduct_neg]

private lemma outer_zero : outer (0 : V n) = 0 := by simp [outer]

private lemma hermitian_outer (x : V n) : (outer x).IsHermitian := by
  ext i j; simp [outer, conjTranspose_apply, vecMulVec_apply, mul_comm]

end PhaseRetrieval

open PhaseRetrieval in
/-- **Hermitian kernel criterion for complex phase retrieval.**
Let $\phi_1,\ldots,\phi_m\in\mathbb C^n$. The intensity map $x\mapsto(|\phi_i^*x|^2)_i$ is injective
up to a common phase if and only if the only Hermitian matrix $H$ of rank at most two satisfying
$\phi_i^*H\phi_i=0$ for every measurement vector is zero. Signals are not normalized; the phase
is a scalar of absolute value one. No spanning or genericity assumption is made on the family.

Source: A. S. Bandeira, J. Cahill, D. G. Mixon and A. A. Nelson, *Saving phase: Injectivity
and stability for phase retrieval*, Applied and Computational Harmonic Analysis 37 (2014),
106–125 (https://doi.org/10.1016/j.acha.2013.10.002), read in arXiv:1302.4618v3, Lemma 9,
pp. 6–7 (https://arxiv.org/pdf/1302.4618v3#page=6). They also point to a similar result of
T. Heinosaari, L. Mazzarella and M. M. Wolf [24]; that work was not read. -/
theorem phase_retrieval_iff_rank_two_kernel {n m : ℕ} (φ : Fin m → Fin n → ℂ) :
    (∀ x y : Fin n → ℂ, (∀ i, ‖star (φ i) ⬝ᵥ x‖ ^ 2 = ‖star (φ i) ⬝ᵥ y‖ ^ 2) →
      ∃ c : ℂ, ‖c‖ = 1 ∧ y = c • x) ↔
      ∀ H : Matrix (Fin n) (Fin n) ℂ, H.IsHermitian → H.rank ≤ 2 →
        (∀ i, star (φ i) ⬝ᵥ (H *ᵥ φ i) = 0) → H = 0 := by
  constructor
  · intro hinj H hH hr hm
    change ∀ i, measure (φ i) H = 0 at hm
    have equal (x y : V n) (h : ∀ i, measure (φ i) (outer x) = measure (φ i) (outer y)) :
        outer x = outer y := by
      apply (outer_eq_iff ..).mpr; apply hinj; intro i
      exact Complex.ofReal_injective (by simpa only [measure_outer] using h i)
    have same (x y : V n) (h : ∀ i, measure (φ i) (outer x) + measure (φ i) (outer y) = 0) :
        outer x + outer y = 0 := by
      have hz (i) := congrArg Complex.re (h i)
      simp only [measure_outer, Complex.add_re, Complex.ofReal_re, Complex.zero_re] at hz
      have vanish (u : V n) (hu : ∀ i, ‖star (φ i) ⬝ᵥ u‖ ^ 2 = 0) : outer u = 0 := by
        rw [← outer_zero]; apply equal; intro i; simp [measure_outer, hu]
      rw [vanish x (fun i ↦ by nlinarith [hz i, sq_nonneg ‖star (φ i) ⬝ᵥ y‖]),
        vanish y (fun i ↦ by nlinarith [hz i, sq_nonneg ‖star (φ i) ⬝ᵥ x‖]), add_zero]
    obtain ⟨a, b, x, y, he⟩ := two_terms H hH hr
    obtain ⟨u, hu | hu⟩ := absorb a x <;> obtain ⟨v, hv | hv⟩ := absorb b y <;>
      rw [he, hu, hv] at hm ⊢
    · exact same u v (by simpa only [measure_add] using hm)
    · have huv := equal u v (fun i ↦ by
        have h := hm i; rw [measure_add, measure_neg] at h
        exact eq_of_sub_eq_zero (by simpa only [sub_eq_add_neg] using h))
      rw [huv, add_neg_cancel]
    · have huv := equal v u (fun i ↦ by
        have h := hm i; rw [measure_add, measure_neg, add_comm] at h
        exact eq_of_sub_eq_zero (by simpa only [sub_eq_add_neg] using h))
      rw [huv, neg_add_cancel]
    · rw [← neg_add_rev, add_comm]; simp only [neg_eq_zero]; apply same
      intro i; have h := hm i
      rw [measure_add, measure_neg, measure_neg, ← neg_add_rev, add_comm, neg_eq_zero] at h
      exact h
  · intro hker x y hm
    apply (outer_eq_iff ..).mp; apply sub_eq_zero.mp
    apply hker _ ((hermitian_outer x).sub (hermitian_outer y))
    · apply (rank_sub_le ..).trans
      have h₁ := rank_vecMulVec_le x (star x)
      have h₂ := rank_vecMulVec_le y (star y)
      dsimp only [outer]; omega
    · intro i
      change measure (φ i) (outer x - outer y) = 0
      rw [sub_eq_add_neg, measure_add, measure_neg, measure_outer, measure_outer, hm i,
        add_neg_cancel]

end Matrix
