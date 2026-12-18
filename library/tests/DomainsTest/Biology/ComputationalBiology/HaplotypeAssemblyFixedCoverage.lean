/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.HaplotypeAssemblyFixedCoverage

/-!
# Tests for optimal coverage of haplotype assembly from a fixed number of reads

Concrete values of `fixedReadCount`, the trivial target `ε = 1` of `FixedSuffices`, and
instances of the fixed-count optimal-coverage theorem: the noiseless threshold on both sides and
the optimal coverage of error-free reads.
-/

@[expose] public section

open MeasureTheory Filter

namespace DomainsTest.Biology.ComputationalBiology.HaplotypeAssemblyFixedCoverage

open WantedExt.Biology.HaplotypeAssemblyCoverageWanted

/-- With zero coverage there are no reads. -/
example (m : ℕ) : fixedReadCount 0 m = 0 := by simp [fixedReadCount]

/-- A single SNP gives `log 1 = 0`, so no reads. -/
example (c : ℝ) : fixedReadCount c 1 = 0 := by simp [fixedReadCount]

/-- The target `ε = 1` asks for nothing: any assembler succeeds with probability at least `0`. -/
example (p : ℝ) (n N : ℕ) : FixedSuffices p n N 1 :=
  ⟨fun _ _ => false, fun _ => by rw [sub_self]; exact measureReal_nonneg⟩

/-- Noiseless reads: `⌊2 (n - 1) log (n - 1)⌋₊` reads suffice. -/
example (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, FixedSuffices 0 n (fixedReadCount 2 (n - 1)) ε :=
  (optimal_coverage_adjacent_snp_fixedReadCount.2.2.2 2 (by norm_num)).1 (by norm_num) ε hε

/-- Noiseless reads: `⌊(n - 1) log (n - 1) / 2⌋₊` reads do not suffice. -/
example (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∀ᶠ n in atTop, ¬ FixedSuffices 0 n (fixedReadCount (1 / 2) (n - 1)) ε :=
  (optimal_coverage_adjacent_snp_fixedReadCount.2.2.2 (1 / 2) (by norm_num)).2 (by norm_num)
    ε hε0 hε1

/-- Error-free reads have optimal fixed-count coverage `1`. -/
example : IsOptimalFixedCoverage 0 1 := optimal_coverage_adjacent_snp_fixedReadCount.2.1

/-- So do reads whose two calls are always both wrong. -/
example : IsOptimalFixedCoverage 1 1 := optimal_coverage_adjacent_snp_fixedReadCount.2.2.1

end DomainsTest.Biology.ComputationalBiology.HaplotypeAssemblyFixedCoverage
