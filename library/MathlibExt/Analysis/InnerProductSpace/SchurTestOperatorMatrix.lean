/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.Normed.Order.Lattice
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Normed.Group.InfiniteSum

/-!
# The Schur test for ℤ-indexed operator matrices

Let `A p q : E q → E p` be bounded operators between Hilbert spaces indexed by `ℤ`, with row sums
`∑_q ‖A p q‖ ≤ r` and column sums `∑_p ‖A p q‖ ≤ c`. Then for square-summable `x`,
`∑_p ‖∑_q A p q (x q)‖² ≤ r c ∑_q ‖x q‖²`.

## Main declarations

* `tsum_norm_tsum_apply_sq_le_of_schur_test`
-/

@[expose] public section

open scoped BigOperators

private theorem schur_test_aux
    {𝕜 : Type*} [RCLike 𝕜]
    (E : ℤ → Type*)
    [∀ i, NormedAddCommGroup (E i)]
    [∀ i, InnerProductSpace 𝕜 (E i)]
    (A : ∀ i j, E j →L[𝕜] E i)
    (x : ∀ j, E j)
    (y : ∀ i, E i)
    (r c : ℝ)
    (hr : ∀ i, Summable (fun j => ‖A i j‖))
    (hrb : ∀ i, ∑' j, ‖A i j‖ ≤ r)
    (hc : ∀ j, Summable (fun i => ‖A i j‖))
    (hcb : ∀ j, ∑' i, ‖A i j‖ ≤ c)
    (hx : Summable (fun j => ‖x j‖ ^ 2))
    (hAx : ∀ i, HasSum (fun j => A i j (x j)) (y i))
    (hr0 : 0 ≤ r) :
    Summable (fun i => ‖y i‖ ^ 2) ∧
      ∑' i, ‖y i‖ ^ 2 ≤ r * c * ∑' j, ‖x j‖ ^ 2 := by
  have hrow0 (i : ℤ) :
      ‖y i‖ ^ 2 ≤ r * ∑' j, ‖A i j‖ * ‖x j‖ ^ 2 := by
    have hfinite (s : Finset ℤ) :
        ‖∑ j ∈ s, A i j (x j)‖ ^ 2 ≤
          r * ∑ j ∈ s, ‖A i j‖ * ‖x j‖ ^ 2 := by
      have hnorm : ‖∑ j ∈ s, A i j (x j)‖ ≤
          ∑ j ∈ s, Real.sqrt ‖A i j‖ * (Real.sqrt ‖A i j‖ * ‖x j‖) := by
        calc
          ‖∑ j ∈ s, A i j (x j)‖ ≤ ∑ j ∈ s, ‖A i j (x j)‖ := norm_sum_le _ _
          _ ≤ ∑ j ∈ s, Real.sqrt ‖A i j‖ *
              (Real.sqrt ‖A i j‖ * ‖x j‖) := by
            apply Finset.sum_le_sum
            intro j _
            calc
              ‖A i j (x j)‖ ≤ ‖A i j‖ * ‖x j‖ := (A i j).le_opNorm (x j)
              _ = Real.sqrt ‖A i j‖ * (Real.sqrt ‖A i j‖ * ‖x j‖) := by
                rw [← mul_assoc, Real.mul_self_sqrt (norm_nonneg _)]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq s
        (fun j => Real.sqrt ‖A i j‖)
        (fun j => Real.sqrt ‖A i j‖ * ‖x j‖)
      calc
        ‖∑ j ∈ s, A i j (x j)‖ ^ 2
            ≤ (∑ j ∈ s, Real.sqrt ‖A i j‖ *
                (Real.sqrt ‖A i j‖ * ‖x j‖)) ^ 2 :=
              (sq_le_sq₀ (norm_nonneg _)
                (Finset.sum_nonneg fun j _ => mul_nonneg (Real.sqrt_nonneg _)
                  (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)))).mpr hnorm
        _ ≤ (∑ j ∈ s, (Real.sqrt ‖A i j‖) ^ 2) *
            ∑ j ∈ s, (Real.sqrt ‖A i j‖ * ‖x j‖) ^ 2 := hcs
        _ = (∑ j ∈ s, ‖A i j‖) * ∑ j ∈ s, ‖A i j‖ * ‖x j‖ ^ 2 := by
          congr 1 <;> apply Finset.sum_congr rfl <;> intro j _
          · exact Real.sq_sqrt (norm_nonneg _)
          · rw [mul_pow, Real.sq_sqrt (norm_nonneg _)]
        _ ≤ r * ∑ j ∈ s, ‖A i j‖ * ‖x j‖ ^ 2 := by
          apply mul_le_mul_of_nonneg_right
          · exact (hr i).sum_le_tsum s (fun _ _ => norm_nonneg _) |>.trans (hrb i)
          · exact Finset.sum_nonneg fun j _ => mul_nonneg (norm_nonneg _) (sq_nonneg _)
    have hweighted : Summable (fun j => ‖A i j‖ * ‖x j‖ ^ 2) := by
      refine summable_of_sum_le (c := r * ∑' j, ‖x j‖ ^ 2)
        (fun j => mul_nonneg (norm_nonneg _) (sq_nonneg _)) ?_
      intro s
      have hri : ∀ j, ‖A i j‖ ≤ r := by
        intro j
        have hsingle := (hr i).sum_le_tsum {j} (by simp)
        simpa using hsingle.trans (hrb i)
      calc
        ∑ j ∈ s, ‖A i j‖ * ‖x j‖ ^ 2 ≤ ∑ j ∈ s, r * ‖x j‖ ^ 2 := by
          exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hri j) (sq_nonneg _)
        _ ≤ r * ∑' j, ‖x j‖ ^ 2 := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (hx.sum_le_tsum s (fun _ _ => sq_nonneg _)) hr0
    refine le_of_tendsto_of_tendsto' ((hAx i).norm.pow 2)
      ((hweighted.hasSum.mul_left r)) ?_
    · intro s
      simpa only [← Finset.mul_sum] using hfinite s
  have hdouble : Summable (fun p : ℤ × ℤ => ‖A p.1 p.2‖ * ‖x p.2‖ ^ 2) := by
    refine summable_of_sum_le (c := c * ∑' j, ‖x j‖ ^ 2)
      (fun p => mul_nonneg (norm_nonneg _) (sq_nonneg _)) ?_
    intro s
    calc
      ∑ p ∈ s, ‖A p.1 p.2‖ * ‖x p.2‖ ^ 2
          ≤ ∑ p ∈ (s.image Prod.fst ×ˢ s.image Prod.snd),
              ‖A p.1 p.2‖ * ‖x p.2‖ ^ 2 := by
            apply Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_product
            intro p _ _
            positivity
      _ = ∑ j ∈ s.image Prod.snd, (∑ i ∈ s.image Prod.fst, ‖A i j‖) * ‖x j‖ ^ 2 := by
            rw [Finset.sum_product_right]
            apply Finset.sum_congr rfl
            intro j _
            rw [Finset.sum_mul]
      _ ≤ ∑ j ∈ s.image Prod.snd, c * ‖x j‖ ^ 2 := by
            apply Finset.sum_le_sum
            intro j _
            apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
            exact (hc j).sum_le_tsum _ (fun _ _ => norm_nonneg _) |>.trans (hcb j)
      _ ≤ c * ∑' j, ‖x j‖ ^ 2 := by
            rw [← Finset.mul_sum]
            apply mul_le_mul_of_nonneg_left
            · exact hx.sum_le_tsum _ (fun _ _ => sq_nonneg _)
            · have hsingle := (hc 0).sum_le_tsum {0} (by simp)
              have hac : ‖A 0 0‖ ≤ c := by simpa using hsingle.trans (hcb 0)
              exact (norm_nonneg (A 0 0)).trans hac
  have hinner : Summable (fun i => ∑' j, ‖A i j‖ * ‖x j‖ ^ 2) := hdouble.prod
  have hinner_sum : (∑' i, ∑' j, ‖A i j‖ * ‖x j‖ ^ 2) ≤
      c * ∑' j, ‖x j‖ ^ 2 := by
    rw [← hdouble.tsum_prod]
    calc
      ∑' p : ℤ × ℤ, ‖A p.1 p.2‖ * ‖x p.2‖ ^ 2 =
          ∑' p : ℤ × ℤ, ‖A p.2 p.1‖ * ‖x p.1‖ ^ 2 := by
        exact ((Equiv.prodComm ℤ ℤ).tsum_eq
          (fun p => ‖A p.1 p.2‖ * ‖x p.2‖ ^ 2)).symm
      _ = ∑' j, ∑' i, ‖A i j‖ * ‖x j‖ ^ 2 := hdouble.prod_symm.tsum_prod
      _ ≤ c * ∑' j, ‖x j‖ ^ 2 := by
        rw [← tsum_mul_left]
        apply Summable.tsum_le_tsum
        · intro j
          rw [tsum_mul_right]
          exact mul_le_mul_of_nonneg_right (hcb j) (sq_nonneg _)
        · exact hdouble.prod_symm.prod
        · exact hx.mul_left c
  have hy : Summable (fun i => ‖y i‖ ^ 2) := by
    refine Summable.of_nonneg_of_le (fun i => sq_nonneg _) (fun i => hrow0 i) ?_
    exact hinner.mul_left r
  refine ⟨hy, ?_⟩
  calc
    ∑' i, ‖y i‖ ^ 2 ≤ ∑' i, r * ∑' j, ‖A i j‖ * ‖x j‖ ^ 2 :=
      Summable.tsum_le_tsum hrow0 hy (hinner.mul_left r)
    _ = r * ∑' i, ∑' j, ‖A i j‖ * ‖x j‖ ^ 2 := tsum_mul_left
    _ ≤ r * (c * ∑' j, ‖x j‖ ^ 2) := mul_le_mul_of_nonneg_left hinner_sum hr0
    _ = r * c * ∑' j, ‖x j‖ ^ 2 := by ring

/-- Schur test: with the row and column norm series summable, row sums of `‖A p q‖` at most `r`
and column sums at most `c`,
`∑' p, ‖∑' q, A p q (x q)‖² ≤ r * c * ∑' q, ‖x q‖²` for square-summable `x`. -/
theorem tsum_norm_tsum_apply_sq_le_of_schur_test
    {𝕜 : Type*} [RCLike 𝕜]
    (E : ℤ → Type*)
    [∀ p, NormedAddCommGroup (E p)]
    [∀ p, InnerProductSpace 𝕜 (E p)]
    [∀ p, CompleteSpace (E p)]
    (A : ∀ p q, E q →L[𝕜] E p)
    (x : ∀ p, E p)
    (r c : ℝ)
    (hrowSummable : ∀ p, Summable (fun q : ℤ => ‖A p q‖))
    (hcolSummable : ∀ q, Summable (fun p : ℤ => ‖A p q‖))
    (hr : ∀ p, ∑' q : ℤ, ‖A p q‖ ≤ r)
    (hc : ∀ q, ∑' p : ℤ, ‖A p q‖ ≤ c)
    (hx : Summable (fun q : ℤ => ‖x q‖ ^ 2)) :
    ∑' p : ℤ, ‖∑' q : ℤ, A p q (x q)‖ ^ 2 ≤
      r * c * ∑' q : ℤ, ‖x q‖ ^ 2 := by
  have hr0 : 0 ≤ r := by
    have hsingle := (hrowSummable 0).sum_le_tsum {0} (by simp)
    have hentry : ‖A 0 0‖ ≤ r := by simpa using hsingle.trans (hr 0)
    exact (norm_nonneg (A 0 0)).trans hentry
  exact (schur_test_aux E A x (fun p => ∑' q, A p q (x q)) r c hrowSummable hr
    hcolSummable hc hx (fun p => Summable.hasSum (Summable.of_norm_bounded
      ((hrowSummable p).mul_right (Real.sqrt (∑' q, ‖x q‖ ^ 2)))
      (fun q => (A p q).le_opNorm (x q) |>.trans
        (mul_le_mul_of_nonneg_left (by
          apply (Real.le_sqrt (norm_nonneg _) (tsum_nonneg fun q => sq_nonneg _)).2
          simpa using hx.sum_le_tsum {q} (by simp)) (norm_nonneg _))))) hr0).2
