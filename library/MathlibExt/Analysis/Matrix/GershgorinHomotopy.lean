/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Matrix.BlockGershgorin
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Matrix.Gershgorin

/-!
# Gerschgorin discs along the diagonal homotopy

The scalar row discs are the block Gershgorin regions for one-dimensional blocks.
The line from the diagonal part of a matrix to the matrix itself scales the radii
and keeps the centers fixed.
-/

public section

namespace Matrix

open Finset Metric

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The closed Gerschgorin disc of row $i$ of a finite square complex matrix $A$ has
center $a_{ii}$ and radius $\sum_{j\ne i}|a_{ij}|$. A row with no nonzero off-diagonal
entries gives the singleton $\{a_{ii}\}$.

Source: [Y. Saad, *Numerical Methods for Large Eigenvalue Problems* (revised edition,
§3.4, Theorem 3.11)][saad2011numerical] (not read; unverified). -/
@[expose] noncomputable def gershgorinDisc (A : Matrix ι ι ℂ) (i : ι) : Set ℂ :=
  closedBall (A i i) (∑ j ∈ univ.erase i, ‖A i j‖)

open scoped Matrix.Norms.L2Operator in
/-- For a finite square complex matrix indexed by $\iota$, replace each index $i$ by the
pair of $i$ and the unique element of a singleton. The block Gershgorin region of each
resulting one-dimensional block row equals the original closed row disc. -/
theorem blockGershgorinRegion_unit_eq_gershgorinDisc (A : Matrix ι ι ℂ) (i : ι) :
    (A.submatrix (Sigma.fst (β := fun _ : ι => Unit)) Sigma.fst).blockGershgorinRegion i =
      A.gershgorinDisc i := by
  let π := Sigma.fst (β := fun _ : ι => Unit)
  let B := A.submatrix π π
  have blk (j : ι) :
      B.submatrix (Sigma.mk i) (Sigma.mk j) = A i j • (1 : Matrix Unit Unit ℂ) := by
    ext x y
    simp [B, π, Subsingleton.elim x y]
  have one : ‖(1 : Matrix Unit Unit ℂ)‖ = 1 := by
    rw [← diagonal_one, l2_opNorm_diagonal]
    simp
  change B.blockGershgorinRegion i = _
  ext z
  simp only [blockGershgorinRegion, Set.mem_ofPred_eq, blk, norm_smul, one, mul_one,
    gershgorinDisc, mem_closedBall_iff_norm]
  have spec : spectrum ℂ (A i i • (1 : Matrix Unit Unit ℂ)) = {A i i} := by
    rw [← Algebra.algebraMap_eq_smul_one, spectrum.scalar_eq]
  rw [spec, Set.mem_singleton_iff, ← sub_smul]
  by_cases h : z = A i i
  · simp only [h, true_or, true_iff, sub_self, norm_zero]
    exact sum_nonneg fun j _ => norm_nonneg (A i j)
  have hn := sub_ne_zero.mpr h
  have inv : ((z - A i i) • (1 : Matrix Unit Unit ℂ))⁻¹ = (z - A i i)⁻¹ • 1 := by
    apply Matrix.inv_eq_right_inv
    simp [smul_smul, hn]
  rw [or_iff_right h, inv, norm_smul, one, mul_one, norm_inv,
    le_inv_mul_iff₀ (norm_pos_iff.mpr hn), mul_one]

/-- **Gerschgorin discs along the diagonal homotopy.** Let $A$ be a square complex matrix
with a finite nonempty index set. At each $t\in[0,1]$, the line from the diagonal part
of $A$ to $A$ keeps the diagonal entries and multiplies the other entries by $t$.
Each closed row disc keeps its center and has radius $t$ times its original radius,
so it lies in the original disc. Every eigenvalue at time $t$ belongs to the union
of the original discs.

For every partition of the indices into two nonempty groups, if the two unions of
original discs are disjoint, some $\eta>0$ bounds $|u-v|$ from below for all $u$
in the first union and $v$ in the second. The nonempty index type records the positive
matrix size. With no indices the row, eigenvalue and partition claims would be vacuous.

Source: [Sources for the Gerschgorin disc count](README.md#sources-for-the-gerschgorin-disc-count)
(not read; unverified). -/
theorem gershgorinDiscs_lineMap_diagonal [_hι : Nonempty ι] (A : Matrix ι ι ℂ) :
    (∀ t ∈ Set.Icc (0 : ℝ) 1,
      let B := AffineMap.lineMap (diagonal A.diag) A t
      (∀ i, B i i = A i i ∧ (∀ j, j ≠ i → B i j = (t : ℂ) * A i j) ∧
        (∑ j ∈ univ.erase i, ‖B i j‖) = t * ∑ j ∈ univ.erase i, ‖A i j‖ ∧
        B.gershgorinDisc i ⊆ A.gershgorinDisc i) ∧
      ∀ z, Module.End.HasEigenvalue B.toLin' z → z ∈ ⋃ i, A.gershgorinDisc i) ∧
    ∀ I : Set ι, I.Nonempty → Iᶜ.Nonempty →
      let U := ⋃ i ∈ I, A.gershgorinDisc i
      let V := ⋃ j ∈ Iᶜ, A.gershgorinDisc j
      Disjoint U V → ∃ η : ℝ, 0 < η ∧ ∀ u ∈ U, ∀ v ∈ V, η ≤ ‖u - v‖ := by
  have nonneg (i : ι) : 0 ≤ ∑ j ∈ univ.erase i, ‖A i j‖ :=
    sum_nonneg fun _ _ => norm_nonneg _
  constructor
  · intro t ht B
    have diag (i) : B i i = A i i := by
      simp [B, AffineMap.lineMap_apply_module']
    have off (i j) (h : j ≠ i) : B i j = (t : ℂ) * A i j := by
      simp [B, AffineMap.lineMap_apply_module', h.symm, Complex.real_smul]
    have radius (i) : (∑ j ∈ univ.erase i, ‖B i j‖) = t * ∑ j ∈ univ.erase i, ‖A i j‖ := by
      rw [Finset.mul_sum]
      refine sum_congr rfl fun j hj => ?_
      rw [off i j (ne_of_mem_erase hj), norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg ht.1]
    have sub (i) : B.gershgorinDisc i ⊆ A.gershgorinDisc i := by
      unfold gershgorinDisc
      rw [diag, radius]
      exact closedBall_subset_closedBall (mul_le_of_le_one_left (nonneg i) ht.2)
    refine ⟨fun i => ⟨diag i, off i, radius i, sub i⟩, ?_⟩
    intro z hz
    obtain ⟨i, hi⟩ := eigenvalue_mem_ball hz
    exact Set.mem_iUnion.mpr ⟨i, sub i hi⟩
  · intro I hI hJ U V disjoint
    have compact (S : Set ι) : IsCompact (⋃ i ∈ S, A.gershgorinDisc i) :=
      S.toFinite.isCompact_biUnion fun _ _ => isCompact_closedBall _ _
    have nonempty (S : Set ι) (h : S.Nonempty) : (⋃ i ∈ S, A.gershgorinDisc i).Nonempty := by
      obtain ⟨i, hi⟩ := h
      exact ⟨A i i, Set.mem_iUnion₂.mpr ⟨i, hi, mem_closedBall_self (nonneg i)⟩⟩
    obtain ⟨⟨u, v⟩, huv, hmin⟩ := ((compact I).prod (compact Iᶜ)).exists_isMinOn
      ((nonempty I hI).prod (nonempty Iᶜ hJ))
      (f := fun p : ℂ × ℂ => ‖p.1 - p.2‖) (continuous_fst.sub continuous_snd).norm.continuousOn
    have ne : u ≠ v := fun e => Set.disjoint_left.mp disjoint huv.1 (e.symm ▸ huv.2)
    exact ⟨‖u - v‖, norm_pos_iff.mpr (sub_ne_zero.mpr ne), fun a ha b hb =>
      hmin (show (a, b) ∈ U ×ˢ V from ⟨ha, hb⟩)⟩

end Matrix
