/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.CStarAlgebra.Matrix
import MathlibExt.Analysis.FunctionalAnalysis.SchurTest

/-!
# Finite maximal averages on the integers

The estimate for one selected radius per row follows by a bootstrap. The Gram matrix of
an averaging matrix is dominated by the sum of an averaging matrix at twice the radii
and its transpose, up to a constant. This improves any bound above a fixed threshold,
starting from the cardinality of the window. The same argument for a smaller row mass
then gives a gain in the operator norm.
-/

@[expose] public section

namespace MathlibExt.Analysis.DiscreteQuadratic

noncomputable section

open Finset Matrix
open scoped Matrix.Norms.L2Operator

/-- The counting-measure ℓ² norm on a finite window. -/
def windowNorm (S : Finset ℤ) (f : ℤ → ℂ) : ℝ := Real.sqrt (∑ x ∈ S, ‖f x‖ ^ 2)

/-- The window norm is the Euclidean norm of the restriction, by `EuclideanSpace.norm_sq_eq`. -/
lemma windowNorm_eq (X : Finset ℤ) (f : ℤ → ℂ) :
    windowNorm X f = ‖(WithLp.toLp 2 (fun x : X => f x) : EuclideanSpace ℂ X)‖ := by
  unfold windowNorm
  rw [← sum_coe_sort X (fun x => ‖f x‖ ^ 2)]
  exact (congrArg Real.sqrt (EuclideanSpace.norm_sq_eq
    (WithLp.toLp 2 (fun x : X => f x) : EuclideanSpace ℂ X))).symm.trans
      (Real.sqrt_sq (norm_nonneg _))

/-- Enlarging the input window past the support leaves the norm unchanged. -/
lemma windowNorm_support (Y : Finset ℤ) (f : ℤ →₀ ℂ) (h : f.support ⊆ Y) :
    windowNorm Y f = windowNorm f.support f := by
  unfold windowNorm
  apply congrArg Real.sqrt
  exact (sum_subset h fun z _ hz => by rw [Finsupp.notMem_support_iff.mp hz]; simp).symm

/-- For finite integer windows `X` and `Y`, `Matrix.l2_opNorm_mulVec` bounds the ℓ² norm
on `X` of the matrix product over `Y` by the restricted operator norm times the input norm
on `Y`. -/
lemma windowNorm_mul (X Y : Finset ℤ) (A : ℤ → ℤ → ℂ) (f : ℤ → ℂ) :
    windowNorm X (fun x => ∑ y ∈ Y, A x y * f y) ≤
      ‖(Matrix.of fun (x : X) (y : Y) => A x y)‖ * windowNorm Y f := by
  let K := Matrix.of fun (x : X) (y : Y) => A x y
  rw [windowNorm_eq, windowNorm_eq]
  have h (x : X) : ∑ y ∈ Y, A x y * f y = (K *ᵥ fun y : Y => f y) x :=
    (sum_coe_sort Y (fun y => A x y * f y)).symm
  simp_rw [h]
  exact K.l2_opNorm_mulVec (WithLp.toLp 2 fun y : Y => f y)

section Matrix

variable {ι κ 𝕜 : Type*} [RCLike 𝕜] [Fintype ι] [Fintype κ] [DecidableEq κ]

private lemma norm_mono (A : Matrix ι κ 𝕜) (B : Matrix ι κ ℝ)
    (h : ∀ i j, ‖A i j‖ ≤ B i j) : ‖A‖ ≤ ‖B‖ := by
  rw [l2_opNorm_def A]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
  let y : EuclideanSpace ℝ κ := WithLp.toLp 2 (fun j => ‖x j‖)
  have he : ‖y‖ = ‖x‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.norm_sq_eq]
  rw [← he]
  refine le_trans ?_ (B.l2_opNorm_mulVec y)
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq]
  refine sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  change ‖∑ j, A i j * x j‖ ≤ ∑ j, B i j * ‖x j‖
  exact norm_sum_le_of_le _ fun j _ => by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (h i j) (norm_nonneg _)

variable [DecidableEq ι]

/-- For a finite real or complex matrix `A`, let `R` assign a natural radius to each row.
If a nonnegative real matrix `B` dominates `|(A Aᴴ)ᵢⱼ|` whenever `R j ≤ R i`, then
`‖A‖² ≤ 2 ‖B‖` in the ℓ² operator norm. -/
lemma norm_sq_of_gram (A : Matrix ι κ 𝕜) (B : Matrix ι ι ℝ) (R : ι → ℕ)
    (hB : ∀ i j, 0 ≤ B i j)
    (h : ∀ i j, R j ≤ R i → ‖(A * Aᴴ) i j‖ ≤ B i j) : ‖A‖ ^ 2 ≤ 2 * ‖B‖ := by
  have he := l2_opNorm_conjTranspose_mul_self Aᴴ
  rw [conjTranspose_conjTranspose, l2_opNorm_conjTranspose, ← sq] at he
  rw [← he, two_mul]
  refine (norm_mono _ (B + Bᴴ) ?_).trans ((norm_add_le _ _).trans ?_)
  · intro i j
    rw [Matrix.add_apply, conjTranspose_apply, star_trivial]
    rcases le_total (R j) (R i) with hr | hr
    · exact (h i j hr).trans (le_add_of_nonneg_right (hB j i))
    · have hsym : ‖(A * Aᴴ) i j‖ = ‖(A * Aᴴ) j i‖ := by
        have ha : (A * Aᴴ)ᴴ = A * Aᴴ := by simp
        calc
          _ = ‖(A * Aᴴ)ᴴ j i‖ := by rw [conjTranspose_apply, norm_star]
          _ = _ := by rw [ha]
      rw [hsym]
      exact (h j i hr).trans (le_add_of_nonneg_left (hB i j))
  · rw [l2_opNorm_conjTranspose]

end Matrix

/-- A centered average restricted to a finite set of input and output indices. Its
normalization is by the radius plus one, not the number of points. -/
def average (X Y : Finset ℤ) (R : ℤ → ℕ) : Matrix X Y ℝ :=
  Matrix.of fun x y => if ((x : ℤ) - y).natAbs ≤ R x then 1 / (R x + 1 : ℝ) else 0

/-- Every entry of the centered average is nonnegative. -/
lemma average_nonneg (X Y : Finset ℤ) (R : ℤ → ℕ) (x : X) (y : Y) :
    0 ≤ average X Y R x y := by
  rw [average, of_apply]
  split <;> positivity

/-- The absolute row mass of a centered average is at most two. -/
lemma average_row (X Y : Finset ℤ) (R : ℤ → ℕ) (x : X) :
    ∑ y, |average X Y R x y| ≤ 2 := by
  let S := Y.filter fun y => ((x : ℤ) - y).natAbs ≤ R x
  have hc : S.card ≤ 2 * R x + 1 := by
    have h : S ⊆ Icc ((x : ℤ) - R x) ((x : ℤ) + R x) := by
      intro y hy
      have := (mem_filter.mp hy).2
      rw [mem_Icc]
      omega
    have := card_le_card h
    rw [Int.card_Icc] at this
    omega
  simp_rw [abs_of_nonneg (average_nonneg X Y R x _)]
  unfold average
  simp only [of_apply]
  rw [sum_coe_sort Y (fun y => if ((x : ℤ) - y).natAbs ≤ R x then 1 / (R x + 1 : ℝ) else 0),
    ← sum_filter, sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one, div_le_iff₀ (by positivity)]
  change (S.card : ℝ) ≤ _
  linarith [show (S.card : ℝ) ≤ 2 * (R x : ℝ) + 1 by exact_mod_cast hc]

private lemma gram_average (X Y : Finset ℤ) (R : ℤ → ℕ) (K : Matrix X Y ℝ)
    {c γ : ℝ} (hc : 0 ≤ c) (hg : 0 ≤ γ) (hr : ∀ x, ∑ z, |K x z| ≤ γ)
    (hk : ∀ x y, |K x y| ≤ c * average X Y R x y) :
    ‖K‖ ^ 2 ≤ 4 * c * γ * ‖average X X (fun x => 2 * R x)‖ := by
  let B := average X X (fun x => 2 * R x)
  refine (norm_sq_of_gram K ((2 * c * γ) • B) (fun x => R x) ?_ ?_).trans ?_
  · intro i j
    rw [Matrix.smul_apply, smul_eq_mul]
    exact mul_nonneg (by positivity) (average_nonneg _ _ _ _ _)
  · intro x y hxy
    rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
    have hnn : 0 ≤ B x y := average_nonneg _ _ _ _ _
    calc
      _ ≤ ∑ z, 2 * c * B x y * |K y z| := by
        apply norm_sum_le_of_le
        intro z _
        rw [conjTranspose_apply, star_trivial, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        by_cases hy : ((y : ℤ) - z).natAbs ≤ R y
        · apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
          refine (hk x z).trans ?_
          by_cases hx : ((x : ℤ) - z).natAbs ≤ R x
          · have hd : ((x : ℤ) - y).natAbs ≤ 2 * R x := by omega
            simp only [B, average, of_apply, ite_eq_left hx, ite_eq_left hd]
            push_cast
            field_simp
            linarith
          · rw [average, of_apply, ite_eq_right hx, mul_zero]
            positivity
        · have hz := hk y z
          rw [average, of_apply, ite_eq_right hy, mul_zero] at hz
          rw [le_antisymm hz (abs_nonneg _), mul_zero, mul_zero]
      _ ≤ 2 * c * B x y * γ := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (hr y) (by positivity)
      _ = _ := by ring
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ 2 * c * γ)]
    exact le_of_eq (by unfold B; ring)

private lemma average_uniform (X : Finset ℤ) : ∀ R, ‖average X X R‖ ≤ 10 := by
  let P (n : ℕ) := ∀ R, ‖average X X R‖ ≤ 10 + (n : ℝ)
  have htop : P X.card := by
    intro R
    have hp (x y : X) : ‖average X X R x y‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_of_nonneg (average_nonneg _ _ _ _ _), average, of_apply]
      split
      · rw [div_le_iff₀ (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) (R x)]
      · norm_num
    have ht (f : X → ℝ) (h : ∀ y, f y ≤ 1) : ∑ y, f y ≤ X.card := by
      simpa using sum_le_card_nsmul univ f 1 (fun y _ => h y)
    have h := MathlibExt.Analysis.FunctionalAnalysis.SchurTest.norm_matrix_l2_le
      (average X X R) (Nat.cast_nonneg X.card) (Nat.cast_nonneg X.card)
      (fun x => ht _ (hp x)) (fun y => ht _ (fun x => hp x y))
    rw [Real.sqrt_mul_self (by positivity)] at h
    linarith
  have hstep (k : ℕ) (hk : P (k + 1)) : P k := by
    intro R
    have h := gram_average X X R (average X X R) (by norm_num : (0 : ℝ) ≤ 1)
      (by norm_num : (0 : ℝ) ≤ 2) (average_row X X R) (fun x y => by
        rw [abs_of_nonneg (average_nonneg _ _ _ _ _), one_mul])
    have h' := hk (fun x => 2 * R x)
    push_cast at h'
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have hz := Nat.decreasingInduction' (motive := P) (fun k _ _ => hstep k)
    (Nat.zero_le X.card) htop
  simpa [P] using hz

/-- For `c, γ ≥ 0`, a real matrix on finite integer windows with absolute row sums at most
`γ` and entries bounded in absolute value by `c` times the centered averages has squared
ℓ² operator norm at most `40 c γ`. -/
lemma small_mass (X Y : Finset ℤ) (R : ℤ → ℕ) (K : Matrix X Y ℝ)
    {c γ : ℝ} (hc : 0 ≤ c) (hg : 0 ≤ γ) (hr : ∀ x, ∑ z, |K x z| ≤ γ)
    (hk : ∀ x y, |K x y| ≤ c * average X Y R x y) : ‖K‖ ^ 2 ≤ 40 * c * γ := by
  refine (gram_average X Y R K hc hg hr hk).trans ?_
  refine (mul_le_mul_of_nonneg_left (average_uniform X _) (by positivity)).trans ?_
  exact le_of_eq (by ring)

/-- For `c ≥ 0`, a complex matrix on finite integer windows bounded in modulus by `c`
times the centered averages has ℓ² operator norm at most `10c`. -/
lemma norm_le_average (X Y : Finset ℤ) (R : ℤ → ℕ) (A : Matrix X Y ℂ)
    {c : ℝ} (hc : 0 ≤ c) (h : ∀ x y, ‖A x y‖ ≤ c * average X Y R x y) : ‖A‖ ≤ 10 * c := by
  have hs := small_mass X Y R (average X Y R) (by norm_num : (0 : ℝ) ≤ 1)
    (by norm_num : (0 : ℝ) ≤ 2) (average_row X Y R)
    (fun x y => by rw [abs_of_nonneg (average_nonneg _ _ _ _ _), one_mul])
  have ht : ‖average X Y R‖ ≤ 10 := by nlinarith
  refine (norm_mono A (c • average X Y R) h).trans ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc, mul_comm 10]
  exact mul_le_mul_of_nonneg_left ht hc

/-- For `c, γ ≥ 0`, a complex matrix on finite integer windows with absolute row sums at
most `γ` and entries bounded in modulus by `c` times the centered averages has squared ℓ²
operator norm at most `40 c γ`, by `small_mass` applied to its absolute kernel. -/
lemma small_mass_complex (X Y : Finset ℤ) (R : ℤ → ℕ) (A : Matrix X Y ℂ)
    {c γ : ℝ} (hc : 0 ≤ c) (hg : 0 ≤ γ) (hr : ∀ x, ∑ z, ‖A x z‖ ≤ γ)
    (hk : ∀ x y, ‖A x y‖ ≤ c * average X Y R x y) : ‖A‖ ^ 2 ≤ 40 * c * γ := by
  let B : Matrix X Y ℝ := Matrix.of fun x y => ‖A x y‖
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_mono A B (fun _ _ => le_rfl)) 2).trans ?_
  apply small_mass X Y R B hc hg
  · simpa only [B, Matrix.of_apply, abs_norm] using hr
  · simpa only [B, Matrix.of_apply, abs_norm] using hk

/-- The triangle inequality `norm_sub_le` for a difference restricted to one window. -/
lemma windowNorm_sub (X : Finset ℤ) (f g : ℤ → ℂ) :
    windowNorm X (fun x => f x - g x) ≤ windowNorm X f + windowNorm X g := by
  simp only [windowNorm_eq]
  exact norm_sub_le (WithLp.toLp 2 (fun i : X => f i) : EuclideanSpace ℂ X)
    (WithLp.toLp 2 (fun i : X => g i))

/-- The triangle inequality `norm_add_le` for a sum restricted to one window. -/
lemma windowNorm_add (X : Finset ℤ) (f g : ℤ → ℂ) :
    windowNorm X (fun x => f x + g x) ≤ windowNorm X f + windowNorm X g := by
  simp only [windowNorm_eq]
  exact norm_add_le (WithLp.toLp 2 (fun i : X => f i) : EuclideanSpace ℂ X)
    (WithLp.toLp 2 (fun i : X => g i))

/-- Changing the function outside a finite window preserves its norm there. -/
lemma windowNorm_congr (X : Finset ℤ) {f g : ℤ → ℂ} (h : ∀ x ∈ X, f x = g x) :
    windowNorm X f = windowNorm X g := by
  unfold windowNorm
  exact congrArg Real.sqrt (sum_congr rfl fun x hx => by rw [h x hx])

/-- The finite triangle inequality `norm_sum_le` on the Euclidean space in `windowNorm_eq`. -/
lemma windowNorm_sum {ι : Type*} (X : Finset ℤ) (I : Finset ι) (f : ι → ℤ → ℂ) :
    windowNorm X (fun x => ∑ i ∈ I, f i x) ≤ ∑ i ∈ I, windowNorm X (f i) := by
  simp only [windowNorm_eq]
  refine le_trans (le_of_eq (congrArg norm ?_)) (norm_sum_le I
    (fun i => (WithLp.toLp 2 fun x : X => f i x : EuclideanSpace ℂ X)))
  ext x; simp

end

end MathlibExt.Analysis.DiscreteQuadratic
