/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Omics.CellTypeMixture
public import CSLibExt.MachineLearning.Regression.LeastSquares
import CSLibExt.MachineLearning.Regression.NonnegativeLeastSquares
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# Group-mode expression purification

With the fraction matrix fixed, a nonnegative least squares fit exists for all genes at once.
If a nonnegative expression matrix reproduces the data exactly, the fits are precisely the
nonnegative exact solutions.
-/

namespace Domains.Biology.Omics.CellTypeMixture

open Matrix Cslib.MachineLearning.LeastSquares

variable {n c k : ℕ}

/-- Group-mode purification of nonnegative bulk expression `M` for `n` genes and `k` samples
with known nonnegative fractions `F` summing to one in each sample. The fractions may be measured
or estimated. Each gene has one nonnegative row of `c` expression levels in `H`, shared across
samples. Independently for each gene `i`, this row minimizes the sum over samples `j` of
`(M i j - ∑ t, h t * F t j)²` over nonnegative rows `h`. The target equation `H * F = M` has
`k` equations per gene in `c` unknowns. It is overdetermined exactly when `c < k`. Neither
consistency nor uniqueness is required. In particular the marker count condition `c < n` from
`IsFractionalAbundance` is not a restriction on the genes fitted here.

Source: [A. M. Newman et al., *Determining cell type abundance and expression from bulk tissues
with digital cytometry* (Methods, Equation (2))][newman2019digital] (not read; unverified). -/
@[expose] public def IsGroupModeFit (M : Matrix (Fin n) (Fin k) ℝ)
    (F : Matrix (Fin c) (Fin k) ℝ) (H : Matrix (Fin n) (Fin c) ℝ) : Prop :=
  (∀ i j, 0 ≤ M i j) ∧ (∀ t j, 0 ≤ F t j) ∧ (∀ j, ∑ t, F t j = 1) ∧
    ∀ i, 0 ≤ H i ∧ IsMinOn (rss Fᵀ (M i)) (Set.Ici 0) (H i)

variable {M : Matrix (Fin n) (Fin k) ℝ} {F : Matrix (Fin c) (Fin k) ℝ}
  {B H : Matrix (Fin n) (Fin c) ℝ}

/-- For nonnegative bulk expression and nonnegative fractions summing to one per sample,
there is a group-mode fit, with no rank condition on the fraction matrix. -/
public theorem exists_groupModeFit (hM : ∀ i j, 0 ≤ M i j) (hF : ∀ t j, 0 ≤ F t j)
    (hsum : ∀ j, ∑ t, F t j = 1) : ∃ H, IsGroupModeFit M F H := by
  choose h hh using fun i => exists_nnls Fᵀ (M i)
  exact ⟨Matrix.of h, hM, hF, hsum, hh⟩

/-- Suppose the bulk expression and fractions are nonnegative, the fractions sum to one per
sample and some nonnegative profile matrix `B` reproduces the bulk data. Then `H` is a group-mode
fit exactly when it is nonnegative and reproduces the same data with the same fractions. -/
public theorem isGroupModeFit_iff_of_exact (hM : ∀ i j, 0 ≤ M i j) (hF : ∀ t j, 0 ≤ F t j)
    (hsum : ∀ j, ∑ t, F t j = 1) (hB : ∀ i t, 0 ≤ B i t) (he : B * F = M) :
    IsGroupModeFit M F H ↔ (∀ i t, 0 ≤ H i t) ∧ H * F = M := by
  have nonneg (i : Fin n) (h : Fin c → ℝ) : 0 ≤ rss Fᵀ (M i) h := by
    rw [rss_eq_sum]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have zero (i : Fin n) (A : Matrix (Fin n) (Fin c) ℝ) :
      rss Fᵀ (M i) (A i) = 0 ↔ (A * F) i = M i := by
    rw [rss, dotProduct_self_eq_zero, sub_eq_zero, mulVec_transpose, mul_apply_eq_vecMul, eq_comm]
  constructor
  · rintro ⟨-, -, -, h⟩
    refine ⟨fun i => (h i).1, Matrix.ext fun i j => ?_⟩
    have hle : rss Fᵀ (M i) (H i) ≤ rss Fᵀ (M i) (B i) := (h i).2 (hB i)
    rw [(zero i B).2 (by rw [he])] at hle
    exact congrFun ((zero i H).1 (hle.antisymm (nonneg i _))) j
  · rintro ⟨hH, hmul⟩
    refine ⟨hM, hF, hsum, fun i => ⟨hH i, fun h _ => ?_⟩⟩
    exact ((zero i H).2 (by rw [hmul])).le.trans (nonneg i h)

/-- In the exact linear mixture model with normalized fractions, the original signature matrix
is a group-mode fit to the bulk profiles on the marker genes. -/
public theorem IsFractionalAbundance.isGroupModeFit (h : IsFractionalAbundance B M F)
    (hsum : ∀ j, ∑ t, F t j = 1) : IsGroupModeFit M F B := by
  obtain ⟨hB, hM, -, hcol, hF⟩ := h
  have he : B * F = M := Matrix.ext fun i j => congrFun (hcol j) i
  exact (isGroupModeFit_iff_of_exact hM hF hsum hB he).2 ⟨hB, he⟩

end Domains.Biology.Omics.CellTypeMixture
