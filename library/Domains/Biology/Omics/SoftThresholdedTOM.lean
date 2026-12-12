/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Graph.WeightedTopologicalOverlap

/-!
# Soft-thresholded co-expression and topological overlap

In unsigned weighted gene co-expression network analysis (WGCNA), each gene has a
nonconstant expression profile over the same samples. We use the empirical Pearson
coefficient and the `adjacency`, `connectivity` and `overlap` of `WeightedTopologicalOverlap`:
for distinct genes $i, j$, the direct weight is $|r_{ij}|^{\beta}$; self-weights are zero.
Connectivity is the sum of incident weights. TOM also counts indirect connections, weighted
by the product along each two-edge path. Its complement is the dissimilarity used for clustering.

`adjacency_ratio` gives the power law for a pair of edges with a nonzero comparison
correlation. `strictAnti_adjacency_ratio` shows that a strictly weaker, nonzero correlation
loses weight relative to a stronger one, while `adjacency_pos_iff` shows that it survives
every model power. Below we also compare the sets of genes meeting a fixed edge cutoff.
This comparison is about edge weights, not the number of clusters returned by a tree cut.

Sources: B. Zhang and S. Horvath, *A general framework for weighted gene co-expression
network analysis* (2005), equations (3)–(4); K. L. Childs, R. M. Davidson and C. R. Buell,
*Gene coexpression network analysis as a source of functional annotation for rice genes*
(2011), Materials and Methods (unsigned network construction and clustering).
-/

@[expose] public section

namespace Domains.Biology.Omics.SoftThresholdedTOM

open WeightedTopologicalOverlap

variable {Gene : Type*} {n : ℕ} [DecidableEq Gene]

/-- For nonconstant gene profiles on the same $n + 2$ samples, raising the unsigned WGCNA
power from $\beta \ge 1$ to $\gamma \ge \beta$ can only shrink the set of genes with a distinct
partner of weight at least a given real cutoff. Derived here from Zhang and Horvath (2005),
equation (3). -/
theorem genesAboveCutoff_subset (x : Gene → Profile n) (cutoff : ℝ) {β γ : ℝ}
    (hβ : 1 ≤ β) (hγ : β ≤ γ) :
    {i : Gene | ∃ j, i ≠ j ∧ cutoff ≤ adjacency x γ i j} ⊆
      {i : Gene | ∃ j, i ≠ j ∧ cutoff ≤ adjacency x β i j} := by
  rintro i ⟨j, hij, hj⟩
  refine ⟨j, hij, hj.trans ?_⟩
  have hunit : |(x i).pearson (x j)| ≤ 1 := by
    simpa [adjacency, hij] using ((adjacency_isWeightMatrix x (β := 1) le_rfl).weight i j).2
  simp only [adjacency, Matrix.of_apply, ite_eq_right hij]
  rcases eq_or_lt_of_le (abs_nonneg ((x i).pearson (x j))) with hz | hp
  · simp [← hz, Real.zero_rpow (by linarith : β ≠ 0), Real.zero_rpow (by linarith : γ ≠ 0)]
  rcases lt_or_eq_of_le hunit with hl | ho
  · exact (Real.strictAnti_rpow_of_base_lt_one hp hl).antitone hγ
  · simp [ho]

variable [Fintype Gene]

/-- For a finite gene family with nonconstant profiles on $n + 2$ common samples and any
real power $\beta$, the unsigned TOM dissimilarity is one minus the topological overlap of the
powered Pearson adjacency, using overlap one on the diagonal. The WGCNA construction uses
$\beta \ge 1$; the definition here accepts any real exponent.

Source: Zhang and Horvath (2005), equation (4) and its associated dissimilarity.

Source: Childs, Davidson and Buell (2011), Methods. -/
noncomputable def tomDissimilarity (x : Gene → Profile n) (β : ℝ) (i j : Gene) : ℝ :=
  1 - overlap (adjacency x β) i j

/-- For two distinct genes in a finite family of nonconstant profiles on $n + 2$ common
samples with real power $\beta \ge 1$, let $a$ be unsigned adjacency, $k$ connectivity and $l$
the sum of products through genes other than the two endpoints. Their TOM is
$(l + a_{ij}) / (\min(k_i, k_j) + 1 - a_{ij})$. Its numerator is at most the smaller
connectivity and its denominator is at least one. Source: Zhang and Horvath (2005),
equations (3)–(4) for the network formulas; the two bounds are derived here. -/
theorem genePairTOM_formula (x : Gene → Profile n) {β : ℝ} (hβ : 1 ≤ β)
    {i j : Gene} (hij : i ≠ j) :
    let a := adjacency x β
    let k := connectivity a
    let l := ∑ u ∈ Finset.univ.filter (fun u => u ≠ i ∧ u ≠ j), a i u * a u j
    overlap a i j = (l + a i j) / (min (k i) (k j) + 1 - a i j) ∧
      l + a i j ≤ min (k i) (k j) ∧ 1 ≤ min (k i) (k j) + 1 - a i j := by
  dsimp only
  have hw := adjacency_isWeightMatrix x hβ
  rw [← square_eq_sum_off_endpoints hw.diag i j]
  refine ⟨by simp [overlap, hij], ?_, one_le_denominator hw.symm (fun u v => (hw.weight u v).1) i j⟩
  have h := square_le_min_sub hw i j
  rwa [min_sub_sub_right, le_sub_iff_add_le] at h

/-- For distinct genes in a finite family of nonconstant profiles on the same $n + 2$ samples
and real power $\beta \ge 1$, unsigned TOM lies in $[0, 1]$. It is zero exactly when the direct
weight is zero and there is no gene joined to both by positive weights. Derived here for
the unsigned network of Zhang and Horvath (2005), equations (3)–(4). -/
theorem genePairTOM_spec (x : Gene → Profile n) {β : ℝ} (hβ : 1 ≤ β)
    {i j : Gene} (hij : i ≠ j) :
    let a := adjacency x β
    overlap a i j ∈ Set.Icc 0 1 ∧
      (overlap a i j = 0 ↔ a i j = 0 ∧ ¬ ∃ u, 0 < a i u ∧ 0 < a u j) := by
  have hw := adjacency_isWeightMatrix x hβ
  exact ⟨overlap_mem_Icc hw i j, overlap_eq_zero_iff hw.symm (fun u v => (hw.weight u v).1) hij⟩

/-- For distinct genes in a finite family of nonconstant profiles on the same $n + 2$ samples
and real power $\beta \ge 1$, unsigned TOM dissimilarity lies in $[0, 1]$. It equals one exactly
when the two profiles have zero Pearson correlation and no third, distinct gene has nonzero
Pearson correlation with both. This power-independent criterion is derived here from Zhang
and Horvath (2005), equations (3)–(4), and the TOM dissimilarity of Childs et al. (2011). -/
theorem tomDissimilarity_spec (x : Gene → Profile n) {β : ℝ} (hβ : 1 ≤ β)
    {i j : Gene} (hij : i ≠ j) :
    tomDissimilarity x β i j ∈ Set.Icc 0 1 ∧
      (tomDissimilarity x β i j = 1 ↔ (x i).pearson (x j) = 0 ∧
        ¬ ∃ u, i ≠ u ∧ (x i).pearson (x u) ≠ 0 ∧ u ≠ j ∧ (x u).pearson (x j) ≠ 0) := by
  obtain ⟨h, hz⟩ := empirical_overlap_spec x hβ i j
  unfold tomDissimilarity
  refine ⟨⟨sub_nonneg.mpr h.2, sub_le_self 1 h.1⟩, ?_⟩
  rw [sub_eq_self]
  exact hz hij

end Domains.Biology.Omics.SoftThresholdedTOM
