/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.DetectionPower
public import Mathlib.Data.Set.Pairwise.Lattice
public import Mathlib.Order.Interval.Set.OrdConnectedComponent
public import Mathlib.Order.Minimal
public import Mathlib.Probability.Distributions.Binomial
import Domains.Biology.CancerGenomics.VariantPanelFalsePositives
import MathlibExt.Probability.Statistics.ExactTests.BinomialTest

/-!
# Binomial scan for recombination on a phylogenetic branch

The input is a branch summary from a joint ancestral reconstruction. There are $g$ called
positions at the child node and $s$ substitutions on the branch. In genomic order, each
substitution indexes one window centered on it. The observed counts in these windows are
inputs; the scan does not prescribe how to center a window at an alignment boundary.

The uniform point-mutation null specifies a binomial law for a single window. It is not a
joint independence assumption on the windows, or a law conditional on the observed center.
The window-length guidance is $100 \le w \le 10{,}000$ with $w d_0 \ge 10$, where $d_0=s/g$.
The definitions do not enforce this recommendation.

## References

The ATLAS roadmap page *Binomial scan statistic for recombination on a phylogenetic branch*
credits N. J. Croucher et al., *Rapid phylogenetic analysis of large samples of recombinant
bacterial whole genome sequences using Gubbins*, Nucleic Acids Research 43(3) (2015), e15,
Materials and Methods, Description of algorithm (not read; unverified).
-/

public noncomputable section

namespace Domains.Biology.Phylogenetics.RecombinationScan

open MeasureTheory ProbabilityTheory Set
open MathlibExt.Biology.CancerGenomics.DetectionPower (upperTail)
open Domains.Biology.CancerGenomics.VariantPanelFalsePositives (upperTail_eq_binomTail)
open MathlibExt.Probability.Statistics.ExactTests (upperTail_binomial)

variable {s g : ℕ} (h : s ≤ g) (w : ℕ)

/-- Null substitution probability per called position on a branch with $s$ substitutions
among $g$ called positions, $s \le g$. The ratio $s/g$ is taken as zero when $g=0$. -/
def substitutionDensity : unitInterval :=
  ⟨(s : ℝ) / g, div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
    div_le_one_of_le₀ (Nat.cast_le.mpr h) (Nat.cast_nonneg _)⟩

/-- For $s \le g$ substitutions in $g$ called positions, the per-site probability as a real
number is $s/g$, with $0/0=0$ for an empty branch summary. -/
@[simp] theorem coe_substitutionDensity : (substitutionDensity h : ℝ) = s / (g : ℝ) := by
  simp [substitutionDensity]

/-- Null law of the substitution count in $w$ called positions on a branch with $s \le g$
substitutions among $g$ called positions: the binomial law with rate $s/g$ (zero for $g=0$). -/
def windowCountLaw : Measure ℕ := binomial w (substitutionDensity h)

/-- For $s \le g$ substitutions among $g$ calls, the null distribution of the window count
is binomial with $w$ trials and probability $s/g$ (zero if $g=0$). -/
theorem windowCountLaw_eq_binomial : windowCountLaw h w = binomial w (substitutionDensity h) := by
  rw [windowCountLaw]

/-- One-sided p-value at count $k$ in a window of $w$ called positions: the inclusive binomial
upper tail with rate $s/g$ for $s \le g$ branch substitutions among $g$ calls. The rate is zero
for $g=0$, and the tail is empty for $k>w$. -/
def windowPValue (k : ℕ) : ℝ := upperTail w (substitutionDensity h) k

/-- The branch p-value at count $k$ is the inclusive upper tail for $w$ trials at rate $s/g$
with $s \le g$, taking $0/0=0$. -/
theorem windowPValue_eq_upperTail (k : ℕ) : windowPValue h w k = upperTail w ((s : ℝ) / g) k := by
  rw [windowPValue, coe_substitutionDensity]

/-- Under the branch null, the probability of at least $k$ substitutions in $w$ called positions
is the one-sided window p-value, including at $k=0$ and above $w$. -/
theorem windowCountLaw_real_Ici (k : ℕ) :
    (windowCountLaw h w).real (Ici k) = windowPValue h w k := by
  exact (upperTail_binomial w k (substitutionDensity h)).trans
    (upperTail_eq_binomTail w k (substitutionDensity h)).symm

/-- For $s \le g$ substitutions among $g$ called positions, the p-value of a count $k$ is the sum
of the binomial masses from $k$ through $w$, empty for $k>w$. Division by zero gives zero. -/
theorem windowPValue_eq_sum (k : ℕ) :
    windowPValue h w k = ∑ i ∈ Finset.Icc k w,
      (w.choose i : ℝ) * ((s : ℝ) / g) ^ i * (1 - (s : ℝ) / g) ^ (w - i) :=
  upperTail_eq_binomTail w k (substitutionDensity h)

variable (count : Fin s → Icc 1 (min s w))

/-- The significant windows of a branch with $s \le g$ substitutions among $g$ calls.
The $i$-th substitution in genomic order centers a window of $w$ calls with observed count
between one and $\min(s,w)$. Its p-value must be strictly below $0.05/s$. For $s=0$ there
are no tests. -/
def significantWindows : Set (Fin s) :=
  {i | windowPValue h w (count i) < 0.05 / s}

/-- For the window centered on substitution $i$, significance is equivalent to the null
probability of at least its observed count being strictly below the Bonferroni cutoff $0.05/s$. -/
theorem mem_significantWindows_iff (i : Fin s) :
    i ∈ significantWindows h w count ↔
      (windowCountLaw h w).real (Ici (count i).val) < 0.05 / s := by
  rw [windowCountLaw_real_Ici]
  rfl

/-- **Binomial scan statistic for recombination on a phylogenetic branch.** With $s \le g$
substitutions among $g$ called positions, take one window of $w$ calls centered on each
substitution, in genomic order. Each observed count lies between one and $\min(s,w)$.
Candidate blocks are the maximal nonempty runs of consecutive window indices whose binomial
upper tails, inclusive of the observed count and evaluated at rate $s/g$, are strictly below
$0.05/s$. A nonsignificant index breaks a run. There are no blocks for $s=0$.

Source: the ATLAS roadmap page credits Croucher et al. (2015), Materials and Methods,
Description of algorithm (not read; unverified). -/
def binomialRecombinationScan : Set (Set (Fin s)) :=
  let S := significantWindows h w count
  ordConnectedComponent S '' S

/-- A set of window indices is a candidate block exactly when it is nonempty and inclusion-maximal
among the sets of significant indices that contain every index between any two of their members. -/
theorem mem_binomialRecombinationScan_iff (B : Set (Fin s)) :
    B ∈ binomialRecombinationScan h w count ↔
      B.Nonempty ∧ Maximal (fun A : Set (Fin s) => A.OrdConnected ∧
        A ⊆ significantWindows h w count) B := by
  constructor
  · rintro ⟨i, hi, rfl⟩
    refine ⟨nonempty_ordConnectedComponent.mpr hi, ⟨inferInstance, ordConnectedComponent_subset⟩,
      ?_⟩
    intro A hA hsub
    have := hA.1
    exact subset_ordConnectedComponent (hsub (self_mem_ordConnectedComponent.mpr hi)) hA.2
  · rintro ⟨⟨i, hi⟩, hB⟩
    have := hB.prop.1
    refine ⟨i, hB.prop.2 hi, ?_⟩
    exact hB.eq_of_superset ⟨inferInstance, ordConnectedComponent_subset⟩
      (subset_ordConnectedComponent hi hB.prop.2)

/-- The candidate blocks are nonempty, pairwise disjoint and have union exactly the significant
windows, including the empty partition when no window is significant. -/
theorem binomialRecombinationScan_partition :
    ∅ ∉ binomialRecombinationScan h w count ∧
    (binomialRecombinationScan h w count).PairwiseDisjoint id ∧
    ⋃₀ binomialRecombinationScan h w count = significantWindows h w count := by
  refine ⟨fun he => ((mem_binomialRecombinationScan_iff h w count ∅).mp he).1.ne_empty rfl,
    pairwiseDisjoint_iff.mpr ?_, ?_⟩
  · rintro _ ⟨i, _, rfl⟩ _ ⟨j, _, rfl⟩ ⟨k, hik, hjk⟩
    exact (ordConnectedComponent_eq (mem_ordConnectedComponent.mp hik)).trans
      (ordConnectedComponent_eq (mem_ordConnectedComponent.mp hjk)).symm
  · ext i
    rw [mem_sUnion]
    constructor
    · rintro ⟨_, ⟨j, _, rfl⟩, hij⟩
      exact ordConnectedComponent_subset hij
    · exact fun hi => ⟨_, mem_image_of_mem _ hi, self_mem_ordConnectedComponent.mpr hi⟩

end Domains.Biology.Phylogenetics.RecombinationScan
