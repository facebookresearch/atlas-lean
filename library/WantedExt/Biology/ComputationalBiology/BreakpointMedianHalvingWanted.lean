/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Computability.Complexity
public import Domains.Biology.ComputationalBiology.BreakpointMedianHalving

/-!
# Breakpoint median and halving in polynomial time

The breakpoint median of three genomes, halving of an all-duplicates genome and guided halving,
for mixed and for circular multichromosomal genomes, with the genomes, the breakpoint distance and
the double distance of `Domains.Biology.ComputationalBiology.BreakpointMedianHalving`.
Polynomial time is measured by `MetaMathlibExt.ComplexityTheory.IsPolyTime` on the canonical
bitstring encodings: the gene count `n` is given in unary (a list of `n` entries `true`) and
each genome as a list of its adjacencies `(x, y)` with `x < y`.

Source: E. Tannier, C. Zheng and D. Sankoff, "Multichromosomal median and halving problems under
different genomic distances", BMC Bioinformatics 10 (2009), 120, doi:10.1186/1471-2105-10-120
(Theorem 1 with Claims 1, 2 and 3).
-/

@[expose] public section

namespace WantedExt.Biology.ComputationalBiology.BreakpointMedianHalvingWanted

open MetaMathlibExt.Complexity.NPComplete.DCJMedian (IsGenome)
open Cslib.Bioinformatics.SigmaKDoubleDistance
open Cslib.Complexity.Karp (edgeGraph)
open MetaMathlibExt.ComplexityTheory (IsPolyTime)
open Domains.Biology.ComputationalBiology.BreakpointMedianHalving

/-- **Breakpoint median, halving and guided halving are solvable in polynomial time for mixed
and for circular multichromosomal genomes.** A genome on `n` genes is a set of adjacencies on the
`2n` gene extremities, each extremity in at most one adjacency; an extremity in no adjacency is a
telomere. For genomes on the same `n` genes, `d_BP(Π, Γ) = n - a - e / 2`, where `a` counts the
adjacencies of both and `e` the telomeres of both (`breakpointDistance`). For an all-duplicates
genome `Δ` on `2n` genes (two copies of each gene) and a genome `M` on `n` genes, `d_BP(Δ, M)` is
the least breakpoint distance from `Δ` to a doubled genome of `M` (`doubleDistance`).

Let `layout` be `.unrestricted` (mixed genomes: linear and circular chromosomes allowed) or
`.circular` (circular genomes: no telomeres). Then there are polynomial-time algorithms for:

1. **Median.** Given `n` in unary and three genomes `Π₁, Π₂, Π₃` on `n` genes with that layout,
   output a genome `M` on `n` genes with that layout minimizing
   `d_BP(Π₁, M) + d_BP(Π₂, M) + d_BP(Π₃, M)` among all genomes on `n` genes with that layout.
2. **Halving.** Given `n` in unary and an all-duplicates genome `Δ` on `2n` genes with that
   layout, output a genome `M` on `n` genes with that layout minimizing the double distance
   `d_BP(Δ, M)` among all genomes on `n` genes with that layout.
3. **Guided halving.** Given `n` in unary, a genome `Π` on `n` genes and an all-duplicates
   genome `Δ` on `2n` genes, both with that layout (`SigmaKDoubleDistance.WellFormed layout`),
   output a genome `M` on `n` genes with that layout minimizing `d_BP(Δ, M) + d_BP(M, Π)` among
   all genomes on `n` genes with that layout.

Each algorithm reads `n` in unary and the genomes as adjacency lists, and outputs `M` as an
adjacency list (`IsGenomeList`); polynomial time is `IsPolyTime` on the canonical bitstring
encodings, and the output is constrained only on well-formed inputs. The source's proof (a
maximum-weight perfect matching on the extremities plus one extra vertex per extremity) is not
stated here.

Source: Tannier, Zheng and Sankoff (2009), Theorem 1 with Claims 1, 2 and 3. -/
public theorem_wanted breakpoint_median_halving_polyTime (layout : Layout)
    (hlayout : layout ≠ .linear) :
    (∃ solve : List Bool × List (ℕ × ℕ) × List (ℕ × ℕ) × List (ℕ × ℕ) → List (ℕ × ℕ),
      IsPolyTime solve ∧ ∀ i : List Bool × List (ℕ × ℕ) × List (ℕ × ℕ) × List (ℕ × ℕ),
        let n := i.1.length
        let score := fun M : SimpleGraph (Fin (2 * n)) =>
          breakpointDistance (edgeGraph (2 * n) i.2.1) M +
            breakpointDistance (edgeGraph (2 * n) i.2.2.1) M +
            breakpointDistance (edgeGraph (2 * n) i.2.2.2) M
        (∀ b ∈ i.1, b = true) → IsGenomeList layout n i.2.1 → IsGenomeList layout n i.2.2.1 →
          IsGenomeList layout n i.2.2.2 →
          IsGenomeList layout n (solve i) ∧
            ∀ M : SimpleGraph (Fin (2 * n)), IsGenome M → HasLayout layout M →
              score (edgeGraph (2 * n) (solve i)) ≤ score M) ∧
    (∃ solve : List Bool × List (ℕ × ℕ) → List (ℕ × ℕ),
      IsPolyTime solve ∧ ∀ i : List Bool × List (ℕ × ℕ),
        let n := i.1.length
        (∀ b ∈ i.1, b = true) → IsGenomeList layout (2 * n) i.2 →
          IsGenomeList layout n (solve i) ∧
            ∀ M : SimpleGraph (Fin (2 * n)), IsGenome M → HasLayout layout M →
              doubleDistance (edgeGraph (2 * (2 * n)) i.2) (edgeGraph (2 * n) (solve i)) ≤
                doubleDistance (edgeGraph (2 * (2 * n)) i.2) M) ∧
    (∃ solve : InstanceData → List (ℕ × ℕ),
      IsPolyTime solve ∧ ∀ i : InstanceData,
        let score := fun M : SimpleGraph (Fin (2 * familyCount i)) =>
          doubleDistance (duplicated i) M + breakpointDistance M (singular i)
        WellFormed layout i →
          IsGenomeList layout (familyCount i) (solve i) ∧
            ∀ M : SimpleGraph (Fin (2 * familyCount i)), IsGenome M → HasLayout layout M →
              score (edgeGraph (2 * familyCount i) (solve i)) ≤ score M)

end WantedExt.Biology.ComputationalBiology.BreakpointMedianHalvingWanted
