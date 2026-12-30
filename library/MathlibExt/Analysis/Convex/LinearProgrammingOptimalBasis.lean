/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Convex.LinearProgrammingBasic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Order.Filter.Extr
import MathlibExt.Analysis.Convex.VertexImprovement
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# Optimal and degenerate bases of a standard-form linear program

Consider the program of maximizing $c^\top x$ subject to $Ax = b$ and $x \ge 0$, for a real
$m \times n$ matrix $A$, $b \in \mathbb R^m$ and $c \in \mathbb R^n$. A basis is an injective map
$B$ from the positions $0, \dots, m - 1$ to the columns of $A$ whose square submatrix $A_B$, with
column $r$ equal to column $B(r)$ of $A$, is invertible; its basic solution $x^B$ has the entry
$(A_B^{-1} b)_r$ in column $B(r)$ for every position $r$ and $0$ in the other columns. This module
proves two results about bases.

- When $A$ has rank $m$, every basic point of $\{x : Ax = b\}$, a point $x$ such that the only
  vector $d$ with $Ad = 0$ that vanishes wherever $x$ vanishes is $d = 0$, is the basic solution of
  some basis; hence, when the program is feasible and its objective is bounded above on the
  feasible set, some basis with $A_B^{-1} b \ge 0$ has an optimal basic solution.
- Two bases with different sets of columns and the same basic solution force a zero entry of
  $A_B^{-1} b$; conversely, a zero entry at a position $i$ together with a column $j$ outside $B$
  that is not in the span of the other columns of $B$ gives a basis with the same basic solution,
  $B$ with $B(i)$ replaced by $j$.

A basis whose reduced costs are all nonpositive stays optimal as long as its basic solution stays
nonnegative, because the reduced costs do not depend on $b$: this is the optimality criterion of the
simplex method, proved elsewhere in the library.

## References

* [J. D. Brunner and N. Chia, *Minimizing the number of optimizations for efficient community
  dynamic flux balance analysis*][brunner2020minimizing] (not read; unverified).
-/

public section

namespace MathlibExt.Analysis.Convex.LPSimplex

open Matrix

variable {m n : ℕ}

/-- $A$ applied to the extension of $g$ by zero off the image of $B$ is $A_B$ applied to $g$. -/
private theorem mulVec_extend (A : Matrix (Fin m) (Fin n) ℝ) (B : Fin m ↪ Fin n)
    (g : Fin m → ℝ) : A *ᵥ Function.extend B g 0 = A.submatrix id B *ᵥ g := by
  funext row
  simp only [mulVec, dotProduct, submatrix_apply, id]
  refine (Fintype.sum_of_injective B B.injective _ _ (fun k hk ↦ ?_) fun r ↦ ?_).symm
  · rw [Function.extend_apply' _ _ _ (by simpa using hk), Pi.zero_apply, mul_zero]
  · rw [B.injective.extend_apply]

/-- A vector vanishing off the image of $B$ is the extension by zero of its values on $B$. -/
private theorem extend_comp_of_vanish {B : Fin m ↪ Fin n} {x : Fin n → ℝ}
    (hx : ∀ k, (¬∃ r, B r = k) → x k = 0) : Function.extend B (fun r ↦ x (B r)) 0 = x := by
  funext k
  rw [Function.extend_def]
  split_ifs with hk
  · exact congrArg x (Classical.choose_spec hk)
  · exact (hx k hk).symm

/-- **Basic points are basic solutions.** Let $A$ be a real $m \times n$ matrix of rank $m$ and
$b \in \mathbb R^m$, and let $x \in \mathbb R^n$ satisfy $Ax = b$ and be a basic point: the only
vector $d$ with $Ad = 0$ that vanishes wherever $x$ vanishes is $d = 0$. Then there is a basis, an
injective map $B$ from the positions $0, \dots, m - 1$ to the columns of $A$ whose square
submatrix $A_B$, with column $r$ equal to column $B(r)$ of $A$, is invertible, such that $x$ is
its basic solution: $x_{B(r)} = (A_B^{-1} b)_r$ for every position $r$ and $x_k = 0$ for every
column $k$ outside the image of $B$.

Source: Derived here from the repository page
[Re-using an optimal basis in community dynamic FBA](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/systems-biology/metabolic-networks/basis-tracking-dynamic-flux-balance-analysis/re-using-an-optimal-basis-in-community-dynamic-fba.md),
which credits [J. D. Brunner and N. Chia, *Minimizing the number of optimizations for efficient
community dynamic flux balance analysis* (Methods (Equations (10)–(19), Definition 1, Lemma 1,
Example 1, Algorithm 1))][brunner2020minimizing] (not read; unverified). -/
theorem exists_basis_eq_extend_of_isBasicPt (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (hrank : A.rank = m) {x : Fin n → ℝ} (hx : A *ᵥ x = b)
    (hbasic : LPBasic.IsBasicPt (Matrix.mulVecLin A) x) :
    ∃ B : Fin m ↪ Fin n, IsUnit (A.submatrix id B).det ∧
      x = Function.extend B ((A.submatrix id B)⁻¹ *ᵥ b) 0 := by
  classical
  let S : Set (Fin n) := {k | x k ≠ 0}
  have hS : LinearIndepOn ℝ A.col S := by
    rw [LinearIndepOn, Fintype.linearIndependent_iff]
    intro g hg i
    let d : Fin n → ℝ := fun k ↦ if h : k ∈ S then g ⟨k, h⟩ else 0
    have hd : Matrix.mulVecLin A d = 0 := by
      funext row
      have hrow := congrFun hg row
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hrow
      rw [Matrix.mulVecLin_apply, Pi.zero_apply, ← hrow]
      simp only [mulVec, dotProduct]
      refine (Fintype.sum_of_injective (Subtype.val : S → Fin n) Subtype.val_injective _ _
        (fun k hk ↦ ?_) fun j ↦ ?_).symm
      · have hkS : k ∉ S := fun h ↦ hk ⟨⟨k, h⟩, rfl⟩
        simp [d, hkS]
      · simp [d, j.2, Matrix.col, mul_comm]
    have hd0 := hbasic d hd fun k hk ↦ by
      have hkS : k ∉ S := fun h ↦ h hk
      simp [d, hkS]
    simpa [d, i.2] using congrFun hd0 i
  obtain ⟨T, -, hST, hspan, hT⟩ := exists_linearIndepOn_extension hS (Set.subset_univ S)
  have htop : Submodule.span ℝ (Set.range A.col) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by
      rw [← Matrix.rank_eq_finrank_span_cols, hrank, Module.finrank_fin_fun])
  have hspanT : Submodule.span ℝ (A.col '' T) = ⊤ := by
    rw [eq_top_iff, ← htop]
    exact Submodule.span_le.2 (by simpa [Set.image_univ] using hspan)
  have hcard : Fintype.card T = m := by
    have h := linearIndependent_iff_card_eq_finrank_span.1 hT
    rw [h, ← Set.image_eq_range, Set.finrank, hspanT, finrank_top, Module.finrank_fin_fun]
  let e : Fin m ≃ T := (Fintype.equivFinOfCardEq hcard).symm
  let B : Fin m ↪ Fin n := ⟨fun r ↦ (e r : Fin n), fun r s h ↦ e.injective (Subtype.ext h)⟩
  have hBunit : IsUnit (A.submatrix id B).det := by
    have hcol : (A.submatrix id B).col = (fun i : T ↦ A.col i) ∘ e := by
      funext r row
      rfl
    rw [← Matrix.isUnit_iff_isUnit_det, ← linearIndependent_col_iff_isUnit, hcol]
    exact hT.comp e e.injective
  have hsupp : ∀ k, (¬∃ r, B r = k) → x k = 0 := by
    intro k hk
    by_contra hxk
    exact hk ⟨e.symm ⟨k, hST hxk⟩, congrArg Subtype.val (e.apply_symm_apply _)⟩
  have hext := extend_comp_of_vanish hsupp
  have hg : A.submatrix id B *ᵥ (fun r ↦ x (B r)) = b := by
    rw [← mulVec_extend, hext, hx]
  refine ⟨B, hBunit, ?_⟩
  rw [← hg, mulVec_mulVec, nonsing_inv_mul _ hBunit, one_mulVec, hext]

/-- **An optimal feasible basis.** Let $A$ be a real $m \times n$ matrix of rank $m$,
$b \in \mathbb R^m$ and $c \in \mathbb R^n$, and let $P = \{x \in \mathbb R^n : Ax = b,\ x \ge 0\}$
be the feasible set of the program of maximizing $c^\top x$ over $P$, with componentwise
inequalities. If $P$ is nonempty and $c^\top x$ is bounded above on $P$, then there is a basis $B$,
an injective map from the positions $0, \dots, m - 1$ to the columns of $A$ whose square
submatrix $A_B$, with column $r$ equal to column $B(r)$ of $A$, is invertible, such that
$A_B^{-1} b \ge 0$ and the basic solution $x^B$, with $x^B_{B(r)} = (A_B^{-1} b)_r$ for every
position $r$ and $x^B_k = 0$ for every column $k$ outside the image of $B$, maximizes $c^\top x$
over $P$. The page's constraint matrix ends with an identity block, so it has rank $m$.

Source: as stated on the repository page
[Re-using an optimal basis in community dynamic FBA](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/systems-biology/metabolic-networks/basis-tracking-dynamic-flux-balance-analysis/re-using-an-optimal-basis-in-community-dynamic-fba.md),
which credits [J. D. Brunner and N. Chia, *Minimizing the number of optimizations for efficient
community dynamic flux balance analysis* (Methods (Equations (10)–(19), Definition 1, Lemma 1,
Example 1, Algorithm 1))][brunner2020minimizing] (not read; unverified). -/
theorem exists_feasible_basis_isMaxOn (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (c : Fin n → ℝ) (hrank : A.rank = m) (hfeas : ∃ x, A *ᵥ x = b ∧ 0 ≤ x)
    (hbdd : BddAbove ((fun x ↦ c ⬝ᵥ x) '' {x | A *ᵥ x = b ∧ 0 ≤ x})) :
    ∃ B : Fin m ↪ Fin n, IsUnit (A.submatrix id B).det ∧ 0 ≤ (A.submatrix id B)⁻¹ *ᵥ b ∧
      IsMaxOn (fun x ↦ c ⬝ᵥ x) {x | A *ᵥ x = b ∧ 0 ≤ x}
        (Function.extend B ((A.submatrix id B)⁻¹ *ᵥ b) 0) := by
  classical
  let L := Matrix.mulVecLin A
  let φ : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun x ↦ c ⬝ᵥ x
      map_add' := dotProduct_add c
      map_smul' := fun t x ↦ dotProduct_smul t c x }
  have hset : {x : Fin n → ℝ | 0 ≤ x ∧ L x = b} = {x | A *ᵥ x = b ∧ 0 ≤ x} := by
    ext x
    exact and_comm
  have hbdd' : BddAbove (φ '' {y | 0 ≤ y ∧ L y = b}) := by
    rw [hset]
    exact hbdd
  have hdom (x : Fin n → ℝ) (hx : A *ᵥ x = b) (hx0 : 0 ≤ x) :
      ∃ y, 0 ≤ y ∧ L y = b ∧ LPBasic.IsBasicPt L y ∧ c ⬝ᵥ x ≤ c ⬝ᵥ y := by
    obtain ⟨y, hy, hxy, -⟩ :=
      LPBasic.exists_extremePoint_improvement_subset_support L φ b hx0 hx hbdd'
    exact ⟨y, hy.1.1, hy.1.2,
      (LPBasic.isBasicPt_iff_mem_extremePoints L b hy.1.1 hy.1.2).2 hy, hxy⟩
  obtain ⟨x₀, hx₀, hx₀0⟩ := hfeas
  obtain ⟨y₀, hy₀0, hLy₀, hby₀, -⟩ := hdom x₀ hx₀ hx₀0
  obtain ⟨y, ⟨hy0, hLy, hby⟩, hymax⟩ := Set.exists_max_image _ (fun y ↦ c ⬝ᵥ y)
    (LPBasic.finite_basic L b) ⟨y₀, hy₀0, hLy₀, hby₀⟩
  obtain ⟨B, hB, hyB⟩ := exists_basis_eq_extend_of_isBasicPt A b hrank hLy hby
  refine ⟨B, hB, fun r ↦ ?_, ?_⟩
  · have h := hy0 (B r)
    rwa [hyB, B.injective.extend_apply] at h
  · rw [← hyB, isMaxOn_iff]
    rintro x ⟨hx, hx0⟩
    obtain ⟨z, hz0, hLz, hbz, hxz⟩ := hdom x hx hx0
    exact hxz.trans (hymax z ⟨hz0, hLz, hbz⟩)

/-- **Degenerate basic solutions and basis exchange.** Let $A$ be a real $m \times n$ matrix and
$b \in \mathbb R^m$, and let $B$ be a basis: an injective map from the positions
$0, \dots, m - 1$ to the columns of $A$ whose square submatrix $A_B$, with column $r$ equal to
column $B(r)$ of $A$, is invertible. Write $\bar b = A_B^{-1} b$ and let $x^B$ be the basic
solution, with $x^B_{B(r)} = \bar b_r$ for every position $r$ and $x^B_k = 0$ for every column $k$
outside the image of $B$; the basic solution $x^{B'}$ of any injective map $B'$ is defined in the
same way from $A_{B'}^{-1} b$, where the inverse of a singular matrix is read as $0$. First, if
an injective map $B'$ has a different set of columns and $x^{B'} = x^B$, then $\bar b_r = 0$ for
some position $r$. Second, if $\bar b_i = 0$ at a position $i$ and a column $j$ outside the image
of $B$ is not in the span of the columns $B(r)$ of $A$ with $r \ne i$, then the map $B'$ equal to
$B$ except that $B'(i) = j$ is a basis with a different set of columns and the same basic
solution, $x^{B'} = x^B$.

Source: as stated on the repository page
[Re-using an optimal basis in community dynamic FBA](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/systems-biology/metabolic-networks/basis-tracking-dynamic-flux-balance-analysis/re-using-an-optimal-basis-in-community-dynamic-fba.md),
which credits [J. D. Brunner and N. Chia, *Minimizing the number of optimizations for efficient
community dynamic flux balance analysis* (Methods (Equations (10)–(19), Definition 1, Lemma 1,
Example 1, Algorithm 1))][brunner2020minimizing] (not read; unverified). -/
theorem degenerate_basis_exchange (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (B : Fin m ↪ Fin n) (hB : IsUnit (A.submatrix id B).det) :
    let bbar := (A.submatrix id B)⁻¹ *ᵥ b
    let xB : Fin n → ℝ := Function.extend B bbar 0
    (∀ B' : Fin m ↪ Fin n, Finset.univ.map B' ≠ Finset.univ.map B →
      Function.extend B' ((A.submatrix id B')⁻¹ *ᵥ b) 0 = xB → ∃ r, bbar r = 0) ∧
    (∀ i : Fin m, bbar i = 0 → ∀ j : Fin n, j ∉ Finset.univ.map B →
      A.col j ∉ Submodule.span ℝ ((fun r ↦ A.col (B r)) '' {r | r ≠ i}) →
      IsUnit (A.submatrix id (B.setValue i j)).det ∧
        Finset.univ.map (B.setValue i j) ≠ Finset.univ.map B ∧
        Function.extend (B.setValue i j)
          ((A.submatrix id (B.setValue i j))⁻¹ *ᵥ b) 0 = xB) := by
  classical
  intro bbar xB
  have hxB (r : Fin m) : xB (B r) = bbar r := B.injective.extend_apply _ _ r
  refine ⟨fun B' hne heq ↦ ?_, fun i hi j hj hspan ↦ ?_⟩
  · -- some column of `B` is not a column of `B'`, and `x^B` vanishes there
    obtain ⟨k, hkB, hkB'⟩ : ∃ k ∈ Finset.univ.map B, k ∉ Finset.univ.map B' := by
      by_contra hall
      push Not at hall
      exact hne (Finset.eq_of_subset_of_card_le hall (by simp)).symm
    obtain ⟨r, -, rfl⟩ := Finset.mem_map.1 hkB
    refine ⟨r, ?_⟩
    have hnot : ¬∃ s, B' s = B r := fun ⟨s, hs⟩ ↦ hkB' (Finset.mem_map.2 ⟨s, Finset.mem_univ _, hs⟩)
    rw [← hxB r, ← heq, Function.extend_apply' _ _ _ hnot, Pi.zero_apply]
  · set B' := B.setValue i j with hB'def
    have hjB (r : Fin m) : B r ≠ j := fun h ↦ hj (Finset.mem_map.2 ⟨r, Finset.mem_univ _, h⟩)
    have hB'i : B' i = j := Function.Embedding.setValue_eq B i j
    have hB'r (r : Fin m) (hr : r ≠ i) : B' r = B r :=
      Function.Embedding.setValue_eq_of_ne hr (hjB r)
    set M := A.submatrix id B
    set M' := A.submatrix id B'
    -- the exchanged columns are linearly independent
    have hMcol : LinearIndependent ℝ M.col :=
      linearIndependent_col_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det M).2 hB)
    have hM'col : LinearIndependent ℝ M'.col := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hcol (r : Fin m) (hr : r ≠ i) : M'.col r = M.col r := by
        funext row
        simp [M', M, Matrix.col, hB'r r hr]
      have hcoli : M'.col i = A.col j := by
        funext row
        simp [M', Matrix.col, hB'i]
      have hsplit : ∑ r, g r • M'.col r =
          g i • A.col j + ∑ r ∈ Finset.univ.erase i, g r • A.col (B r) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hcoli]
        congr 1
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        rw [hcol r (Finset.ne_of_mem_erase hr)]
        rfl
      have hrest : ∑ r ∈ Finset.univ.erase i, g r • A.col (B r) ∈
          Submodule.span ℝ ((fun r ↦ A.col (B r)) '' {r | r ≠ i}) :=
        Submodule.sum_mem _ fun r hr ↦ Submodule.smul_mem _ _
          (Submodule.subset_span ⟨r, Finset.ne_of_mem_erase hr, rfl⟩)
      have hgi : g i = 0 := by
        by_contra hgi
        apply hspan
        have hj' : A.col j = -(g i)⁻¹ • ∑ r ∈ Finset.univ.erase i, g r • A.col (B r) := by
          have h0 : g i • A.col j + ∑ r ∈ Finset.univ.erase i, g r • A.col (B r) = 0 := by
            rw [← hsplit, hg]
          calc A.col j = (g i)⁻¹ • (g i • A.col j) := by
                rw [smul_smul, inv_mul_cancel₀ hgi, one_smul]
            _ = -(g i)⁻¹ • ∑ r ∈ Finset.univ.erase i, g r • A.col (B r) := by
                rw [eq_neg_of_add_eq_zero_left h0, smul_neg, neg_smul]
        rw [hj']
        exact Submodule.smul_mem _ _ hrest
      have hM : ∑ r, g r • M.col r = 0 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hgi, zero_smul, zero_add]
        rw [hsplit, hgi, zero_smul, zero_add] at hg
        rw [← hg]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rfl
      exact (Fintype.linearIndependent_iff.1 hMcol) g hM
    have hM'unit : IsUnit M'.det := by
      rw [← Matrix.isUnit_iff_isUnit_det, ← linearIndependent_col_iff_isUnit]
      exact hM'col
    refine ⟨hM'unit, fun h ↦ hj ?_, ?_⟩
    · rw [← h]
      exact Finset.mem_map.2 ⟨i, Finset.mem_univ _, hB'i⟩
    · -- `x^B` vanishes off the columns of `B'`, and solves `A x = b`
      have hvanish : ∀ k, (¬∃ r, B' r = k) → xB k = 0 := by
        intro k hk
        rcases em (∃ r, B r = k) with ⟨r, rfl⟩ | hkB
        · have hri : r = i := by
            by_contra hri
            exact hk ⟨r, hB'r r hri⟩
          rw [hxB r, hri, hi]
        · simp [xB, Function.extend_apply' _ _ _ hkB]
      have hAxB : A *ᵥ xB = b := by
        rw [mulVec_extend, mulVec_mulVec, mul_nonsing_inv _ hB, one_mulVec]
      have hext := extend_comp_of_vanish hvanish
      have hg : M' *ᵥ (fun r ↦ xB (B' r)) = b := by
        rw [← mulVec_extend, hext, hAxB]
      rw [← hg, mulVec_mulVec, nonsing_inv_mul _ hM'unit, one_mulVec, hext]

end MathlibExt.Analysis.Convex.LPSimplex
