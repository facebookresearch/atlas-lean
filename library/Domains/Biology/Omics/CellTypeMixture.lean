/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Order.Interval.Set.Defs

/-!
# Linear mixture model for cell type fractions

A bulk expression profile is modelled as a nonnegative mixture of cell type profiles. For `n`
marker genes, `c` cell types and `k` bulk samples, a nonnegative `n × c` signature matrix `B`
holds one expression profile per cell type, a nonnegative `n × k` matrix `M'` holds the bulk
profiles, and a fractional abundance matrix `F` of size `c × k` is nonnegative and solves
`B *ᵥ F.col j = M'.col j` for every sample `j`, with the system overdetermined, `c < n`. When the
column of a sample sums to one, it is a vector of cell type proportions, and the bulk profile of
that sample is the mixture of the signature profiles with these proportions as weights.

## Main definitions and results

* `IsFractionalAbundance`: `F` is a fractional abundance matrix for the signature matrix `B` and
  the bulk profiles `M'` in the linear mixture model.
* `IsFractionalAbundance.mem_Icc_and_col_eq_sum`: the entries of a column of a fractional
  abundance matrix that sums to one lie in `[0, 1]`, and the bulk profile of its sample is the
  mixture of the signature profiles with that column as weights.

## References

* A. M. Newman, C. B. Steen, C. L. Liu et al., "Determining cell type abundance and expression from
  bulk tissues with digital cytometry", *Nature Biotechnology* 37 (2019), 773–782, Methods,
  "Overview of CIBERSORTx analytical framework", Equation (1).
  https://doi.org/10.1038/s41587-019-0114-2
-/

namespace Domains.Biology.Omics.CellTypeMixture

open Matrix

variable {n c k : ℕ}

/-- **Linear mixture model for cell type fractions** (Newman et al. 2019, Methods, "Overview of
CIBERSORTx analytical framework", Equation (1)). Let `n` marker genes, `c` cell types and `k` bulk
samples be given. Let `B` be an `n × c` signature matrix with nonnegative entries, whose column
`B.col t` is the expression profile of cell type `t` over the `n` marker genes, and let `M'` be an
`n × k` matrix with nonnegative entries holding the bulk profiles of the same `n` genes, all in
non-log linear space. The fractional abundance matrix `F`, of size `c × k`, is required to satisfy

`B *ᵥ F.col j = M'.col j` for every sample `j`, and `0 ≤ F t j` for all `t` and `j`,

with the system overdetermined, `c < n`. `IsFractionalAbundance B M' F` states these requirements
together with the nonnegativity of the entries of `B` and `M'`. Under the additional normalization
`∑ t, F t j = 1`, the column `F.col j` is read as the vector of cell type proportions of sample `j`
with respect to the cell types represented in `B`
(`IsFractionalAbundance.mem_Icc_and_col_eq_sum`). In practice the equations hold only
approximately, and `F.col j` is chosen to minimize a loss, for example by ν-support vector
regression, which fits a sparse robust linear model and is tolerant to noise, to cell types absent
from `B`, and to collinearity among the columns of `B`. -/
@[expose] public def IsFractionalAbundance (B : Matrix (Fin n) (Fin c) ℝ)
    (M' : Matrix (Fin n) (Fin k) ℝ) (F : Matrix (Fin c) (Fin k) ℝ) : Prop :=
  (∀ i t, 0 ≤ B i t) ∧ (∀ i j, 0 ≤ M' i j) ∧ c < n ∧ (∀ j, B *ᵥ F.col j = M'.col j) ∧
    ∀ t j, 0 ≤ F t j

/-- **Cell type proportions in the linear mixture model** (Newman et al. 2019, Methods, "Overview
of CIBERSORTx analytical framework", Equation (1)). Let `F` be a fractional abundance matrix for
a nonnegative `n × c` signature matrix `B` and nonnegative `n × k` bulk profiles `M'`
(`IsFractionalAbundance`). If the column of sample `j` satisfies the normalization
`∑ t, F t j = 1`, then it is a vector of cell type proportions with respect to the cell types
represented in `B`: its entries are nonnegative, sum to one and so lie in `[0, 1]`, and the bulk
profile of sample `j` is the mixture `M'.col j = ∑ t, F t j • B.col t` of the signature profiles
with these proportions as weights. -/
public theorem IsFractionalAbundance.mem_Icc_and_col_eq_sum
    {B : Matrix (Fin n) (Fin c) ℝ} {M' : Matrix (Fin n) (Fin k) ℝ} {F : Matrix (Fin c) (Fin k) ℝ}
    (hF : IsFractionalAbundance B M' F) {j : Fin k} (hj : ∑ t, F t j = 1) :
    (∀ t, F t j ∈ Set.Icc 0 1) ∧ M'.col j = ∑ t, F t j • B.col t := by
  obtain ⟨-, -, -, hcol, hnonneg⟩ := hF
  refine ⟨fun t ↦ ⟨hnonneg t j, hj ▸ Finset.single_le_sum (fun s _ ↦ hnonneg s j)
    (Finset.mem_univ t)⟩, ?_⟩
  rw [← hcol j]
  ext i
  simp [mulVec, dotProduct, Finset.sum_apply, mul_comm]

end Domains.Biology.Omics.CellTypeMixture
