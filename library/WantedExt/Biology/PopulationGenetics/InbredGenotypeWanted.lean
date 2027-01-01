/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.InbredGenotype
public import Domains.Biology.PopulationGenetics.KinshipCorrectedGeneDiversity

/-!
# Genotype frequencies of an inbred individual

In a pedigree the parameter is the gene-dropping coefficient
`MathlibExt.Biology.StatisticalGenetics.Kinship.Pedigree.inbreeding` of the individual.
The statement also allows coefficients not realised by any finite pedigree.
-/

@[expose] public section

namespace Domains.Biology.PopulationGenetics

open KinshipCorrectedGeneDiversity (populationGeneDiversity)

/-- **Genotype frequencies under inbreeding.** At a locus with `k` alleles let the base
population be in Hardy–Weinberg proportions with allele frequencies `pᵢ ≥ 0` summing to one.
With probability `F ∈ [0, 1]` the individual's two copies are identical by descent and share
one draw from `p`; with probability `1 - F` they come from distinct base genes with independent
alleles of law `p`. There is no mutation or selection.

The unordered genotype probabilities are `F pᵢ + (1 - F) pᵢ²` for `ii` and
`2 (1 - F) pᵢ pⱼ` for `ij` with `i ≠ j`. They sum to one. The expected fraction of copies of
allele `i` is `pᵢ`, and the probability of heterozygosity is `(1 - F) (1 - ∑ᵢ pᵢ²)`.
For two alleles `i, j`, writing `x = pᵢ` and `y = 1 - x = pⱼ`, the three probabilities for
`ii`, `ij`, `jj` are `x² + F x y`, `2 x y (1 - F)`, `y² + F x y`, respectively.

Source: ATLAS, *Genotype frequencies of an inbred individual*. The page credits J. Felsenstein,
*Theoretical Evolutionary Genetics* (GENOME 562, University of Washington, December 2019),
§V.2, equation (V-2), p. 219 (not read; unverified) for the model and biallelic case, and cites
§V.14, equations (V-46)–(V-47), p. 243 (not read; unverified). The multiallelic formulas are
those of the ATLAS page, not attributed there to the course text. -/
theorem_wanted genotypeFrequenciesUnderInbreeding {k : ℕ} (p : PMF (Fin k)) (F : unitInterval) :
    let G := inbredGenotype p F
    let f := (F : ℝ)
    let a := fun i => (p i).toReal
    (∀ i, (G s(i, i)).toReal = f * a i + (1 - f) * a i ^ 2) ∧
    (∀ i j, i ≠ j → (G s(i, j)).toReal = 2 * (1 - f) * a i * a j) ∧
    (∑ g, (G g).toReal) = 1 ∧
    (∀ i, (∑ g, (G g).toReal * (g.toMultiset.count i : ℝ) / 2) = a i) ∧
    (∑ g : Sym2 (Fin k) with ¬g.IsDiag, (G g).toReal) = (1 - f) * populationGeneDiversity a ∧
    (k = 2 → ∀ i j, i ≠ j →
      let x := a i
      let y := 1 - x
      a j = y ∧
      (G s(i, i)).toReal = x ^ 2 + f * x * y ∧
      (G s(i, j)).toReal = 2 * x * y * (1 - f) ∧
      (G s(j, j)).toReal = y ^ 2 + f * x * y)

end Domains.Biology.PopulationGenetics
