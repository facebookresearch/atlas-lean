/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.ComputationalBiology.MultilayerPageRank
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Pi.Basic

/-!
# Additive decomposition of multilayer versatility

The decomposability theorem for the MultiCens centrality measures on a
multilayer network with `L` layers over `n` genes: versatility splits into
local and global centrality, the layer-specific centralities sum to the global
ones, and the query-set centralities sum over partitions of a layer's nodes.
-/

@[expose] public section

namespace WantedExt.Biology.MultilayerDecomposabilityWanted

open WantedExt.Biology.MultilayerPageRankWanted

open scoped Topology Matrix ENNReal BigOperators

/-- **Additive decomposition of the MultiCens multilayer centralities
(decomposability).** On a multilayer network with `L` layers over `n` genes
(`N = n * L` gene-tissue nodes, indexed here by `Fin n × Fin L`), let the
supra-adjacency matrix split as `M = A + C` with `A` block-diagonal
(within-layer edges) and `C` having zero diagonal blocks (between-layer edges),
entrywise nonnegative, with `ρ(p * M) < 1` for damping `0 ≤ p < 1`. Let `x`,
`l`, `g`, `lᵢ`, `gᵢ` and the local-set and query-set vectors be the versatility,
local, global, layer-specific and query-set centralities defined by their
PageRank-type fixed-point equations (the same equations as in
`multicens_convergence`). Then versatility splits into local and global
centrality (`l + g = (L + 1) * x`); the layer-specific centralities sum to the
global ones (`∑ i, lᵢ = l` and `∑ i, gᵢ = g`); and if the sets `Q₁, …, Q_K`
partition the nodes of layer `i`, the local-set vectors sum to `lᵢ` and the
query-set vectors sum to `gᵢ`.

The hypotheses `0 < n` and `0 < L` (nonempty gene set and tissue set) and the
block structure and nonnegativity of `A` and `C` are the page's setup, made
explicit as in `multicens_convergence`. The partition hypothesis is stated as
each gene lying in a unique `Q k`.

Source: T. Kumar, R. Sethuraman, S. Mitra, B. Ravindran, M. Narayanan,
"MultiCens: Multilayer network centrality measures to uncover molecular
mediators of tissue-tissue communication", PLoS Computational Biology (2023),
Methods Eqs. 1-10, Lemmas 5-8 and Theorem 2 (decomposability, Eqs. 11-14),
https://doi.org/10.1371/journal.pcbi.1011022. -/
theorem_wanted multicens_decomposability
    (n L : ℕ) (hn : 0 < n) (hL : 0 < L)
    (A C : Matrix (Fin n × Fin L) (Fin n × Fin L) ℝ)
    (hA_nonneg : ∀ x y, 0 ≤ A x y)
    (hC_nonneg : ∀ x y, 0 ≤ C x y)
    (hA_block : ∀ x y, x.2 ≠ y.2 → A x y = 0)
    (hC_block : ∀ x y, x.2 = y.2 → C x y = 0)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p < 1)
    (hρ : matrixSpectralRadius (p • (A + C)) < 1) :
    (∀ (x l g : Fin n × Fin L → ℝ),
      (x = p • ((A + C) *ᵥ x) +
        ((1 - p) / ((n * L : ℕ) : ℝ)) • allOnesVec n L) →
      (l = p • (A *ᵥ l) + ((1 - p) / (n : ℝ)) • allOnesVec n L) →
      (g = p • (((A + C) *ᵥ g) + (C *ᵥ l)) +
        ((1 - p) / ((n * L : ℕ) : ℝ)) • allOnesVec n L) →
      l + g = ((L + 1 : ℕ) : ℝ) • x) ∧
    (∀ (l : Fin n × Fin L → ℝ) (li : Fin L → Fin n × Fin L → ℝ),
      (l = p • (A *ᵥ l) + ((1 - p) / (n : ℝ)) • allOnesVec n L) →
      (∀ i, li i = p • ((colBlockZero n L A i) *ᵥ (li i)) +
        ((1 - p) / (n : ℝ)) • layerIndicator n L i) →
      ∑ i, li i = l) ∧
    (∀ (l g : Fin n × Fin L → ℝ)
      (li gi : Fin L → Fin n × Fin L → ℝ),
      (l = p • (A *ᵥ l) + ((1 - p) / (n : ℝ)) • allOnesVec n L) →
      (g = p • (((A + C) *ᵥ g) + (C *ᵥ l)) +
        ((1 - p) / ((n * L : ℕ) : ℝ)) • allOnesVec n L) →
      (∀ i, li i = p • ((colBlockZero n L A i) *ᵥ (li i)) +
        ((1 - p) / (n : ℝ)) • layerIndicator n L i) →
      (∀ i, gi i = p • (((A + C) *ᵥ (gi i)) + (C *ᵥ (li i))) +
        ((1 - p) / ((n * L : ℕ) : ℝ)) • layerIndicator n L i) →
      ∑ i, gi i = g) ∧
    (∀ (i : Fin L) (li0 : Fin n × Fin L → ℝ) (K : ℕ)
      (Q : Fin K → Finset (Fin n)) (s : Fin K → Fin n × Fin L → ℝ),
      (li0 = p • ((colBlockZero n L A i) *ᵥ li0) +
        ((1 - p) / (n : ℝ)) • layerIndicator n L i) →
      (∀ a : Fin n, ∃! k : Fin K, a ∈ Q k) →
      (∀ k, s k = p • ((colBlockZero n L A i) *ᵥ (s k)) +
        ((1 - p) / (n : ℝ)) • queryIndicator n L i (Q k)) →
      ∑ k, s k = li0) ∧
    (∀ (i : Fin L) (li0 gi0 : Fin n × Fin L → ℝ) (K : ℕ)
      (Q : Fin K → Finset (Fin n))
      (s q : Fin K → Fin n × Fin L → ℝ),
      (li0 = p • ((colBlockZero n L A i) *ᵥ li0) +
        ((1 - p) / (n : ℝ)) • layerIndicator n L i) →
      (gi0 = p • (((A + C) *ᵥ gi0) + (C *ᵥ li0)) +
        ((1 - p) / ((n * L : ℕ) : ℝ)) • layerIndicator n L i) →
      (∀ a : Fin n, ∃! k : Fin K, a ∈ Q k) →
      (∀ k, s k = p • ((colBlockZero n L A i) *ᵥ (s k)) +
        ((1 - p) / (n : ℝ)) • queryIndicator n L i (Q k)) →
      (∀ k, q k = p • (((A + C) *ᵥ (q k)) + (C *ᵥ (s k))) +
        ((1 - p) / ((n * L : ℕ) : ℝ)) • queryIndicator n L i (Q k)) →
      ∑ k, q k = gi0)

end WantedExt.Biology.MultilayerDecomposabilityWanted
