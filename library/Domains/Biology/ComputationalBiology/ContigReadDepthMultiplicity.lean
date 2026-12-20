/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Assembly.ReadDepthMultiplicity
public import MathlibExt.Probability.Statistics.MidpointMedianMajority
public import MathlibExt.Probability.Statistics.RoundedRatio

/-!
# Contig multiplicity from read depth

We use the circular Lander–Waterman model for the expected depth of a collapsed base. There are
two distinct copy indices: copies of the replicon per cell, and copies of the sequence on each
replicon. The expected depth depends only on their product.

Wick, Judd, Gorrie and Holt, *Unicycler* (2017), “Multiplicity”, use both depth and graph
connections. The rounded ratio of `MeasureTheory.roundedRatio_consistent` is a depth-only estimator.
Its consistency is conditional on the two normalized depth statistics converging in probability;
expected depth alone does not establish either limit. The median counterexample
`Multiset.twoCopyMajority_median_failure` counts assembled bases, not contigs, and uses exact depths
on the two-copy bases, not just their expectations.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Domains.Biology.ComputationalBiology.ContigReadDepthMultiplicity

open Cslib.Bioinformatics.Assembly.ReadDepthMultiplicity

/-- For natural genome length $G$, read count $N$, read length $L$, positive replicon copy
number $n$ and positive within-replicon multiplicity $k$, let $p(r, c)$, one of the $G$ genome
positions, be the position of one contig base in copy $c$ of replicon $r$. Average its summed
read depths over the $G^N$ start tuples, counting every indexed copy even if positions
coincide. The divisor is nonzero because $p$ has a nonempty domain. This finite average uses
Lander and Waterman (1988) for uniform circular placement and Wick et al. (2017),
“Multiplicity”, for pooling reads; the two-index aggregation is defined here. -/
noncomputable def meanCollapsedDepth {G : ℕ} (N L : ℕ) (n k : ℕ+)
    (p : Fin n → Fin k → Fin G) : ℝ :=
  (∑ starts : Fin N → Fin G, ∑ r, (contigDepth L starts (p r) : ℝ)) / (G : ℝ) ^ N

/-- For `N` independent uniform read starts on a circle of length `G`, reads of length `L ≤ G`,
positive integers `n, k`, and any copy positions `p : Fin n → Fin k → Fin G`, the expected depth
of the collapsed base is `n k (N L / G)`. In particular the factor for a once-present replicon is
`k`. The circular single-copy depth is from the Lander–Waterman model (1988); the product law
for the pooling convention of Wick et al. (2017), “Multiplicity”, is derived here. -/
theorem meanCollapsedDepth_eq {G N L : ℕ} (hL : L ≤ G) (n k : ℕ+)
    (p : Fin n → Fin k → Fin G) :
    meanCollapsedDepth N L n k p = (n : ℕ) * (k : ℕ) * ((N : ℝ) * L / G) := by
  have hsingle (r : Fin n) :
      (∑ starts : Fin N → Fin G, (contigDepth L starts (p r) : ℝ)) / (G : ℝ) ^ N =
        (k : ℕ) * ((N : ℝ) * L / G) :=
    (round_medianContigDepth_div_eq_multiplicity k.property (fun _ => G) (fun _ => N)
      (fun _ => L) (fun _ => 1) (fun _ => hL) (fun _ => one_pos) (fun _ _ => p r)
      (fun _ => (N : ℝ) * L / G) (fun _ => rfl) (fun _ _ => 0)).1 0 0
  unfold meanCollapsedDepth
  rw [Finset.sum_comm, Finset.sum_div]
  simp [hsingle, mul_assoc]

/-- Fix a natural read count `N` and read length `L ≤ G` on a circular genome of length `G`.
For positive replicon counts `n₁, n₂`, positive within-replicon multiplicities `k₁, k₂`, and
arbitrary positions `p₁, p₂` for the respective copies, equality of the integer products
`n₁ k₁ = n₂ k₂` implies equality of the two expected depths under uniform placement.
This non-identifiability of the factors from expected depth is derived here from the depth
model of Lander and Waterman (1988) and Wick et al. (2017), “Multiplicity”. -/
theorem meanCollapsedDepth_eq_of_copyProduct_eq {G N L : ℕ} (hL : L ≤ G)
    {n₁ k₁ n₂ k₂ : ℕ+} (hp : (n₁ : ℕ) * k₁ = (n₂ : ℕ) * k₂)
    (p₁ : Fin n₁ → Fin k₁ → Fin G) (p₂ : Fin n₂ → Fin k₂ → Fin G) :
    meanCollapsedDepth N L n₁ k₁ p₁ = meanCollapsedDepth N L n₂ k₂ p₂ := by
  have hcast : ((n₁ : ℕ) : ℝ) * (k₁ : ℕ) = ((n₂ : ℕ) : ℝ) * (k₂ : ℕ) := by exact_mod_cast hp
  simp only [meanCollapsedDepth_eq hL, hcast]

end Domains.Biology.ComputationalBiology.ContigReadDepthMultiplicity
