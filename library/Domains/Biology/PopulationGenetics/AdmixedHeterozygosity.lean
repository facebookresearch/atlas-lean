/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.KinshipCorrectedGeneDiversity
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Basic.Real.Basic
public import Mathlib.Geometry.Convex.ConvexSpace.Defs

/-!
# Heterozygosity of an admixed population

Take source populations indexed by `κ`, each with a distribution `p k` of allele frequencies on
a finite set of allelic types (`Fin J` for the heterozygosity). The frequency matrix `P` has the
columns `p k`. An admixed population with admixture fractions `γ` has allele frequencies `P γ`,
and its heterozygosity is the gene diversity `1 - ∑ j, x j ^ 2` of the vector `x = P γ`
(`KinshipCorrectedGeneDiversity.populationGeneDiversity`; gene diversity is the expected
heterozygosity). The matrix `A = 𝟙 𝟙ᵀ - Pᵀ P` has entries `1 - p k ⬝ p ℓ`; for fractions
summing to one, `1 - ‖P γ‖² = γᵀ A γ`.

## Main definitions

* `sourceMatrix`: the matrix whose columns are the source allele frequencies.
* `admixedHeterozygosity`: the heterozygosity (gene diversity) of `P γ`.
* `admixtureMatrix`: the matrix `𝟙 𝟙ᵀ - Pᵀ P`.

## References

* [S. M. Boca, L. Huang and N. A. Rosenberg, *On the heterozygosity of an admixed population*
  (§2)][boca2020heterozygosity]
-/

@[expose] public noncomputable section

namespace Domains.Biology.PopulationGenetics.AdmixedHeterozygosity

open Convexity Matrix
open Domains.Biology.PopulationGenetics.KinshipCorrectedGeneDiversity (populationGeneDiversity)

variable {ι κ : Type*}

/-- The allele-frequency matrix of a family of source populations: its entry at allelic type
`i` and source `k` is the frequency of `i` in source `k`, so its columns are the source
distributions. -/
def sourceMatrix (source : κ → StdSimplex ℝ ι) : Matrix ι κ ℝ :=
  Matrix.of fun i k => (source k).weights i

/-- The heterozygosity of the admixed population with admixture fractions `γ`: the gene
diversity `1 - ∑ j, x j ^ 2` (expected heterozygosity) of the allele frequencies `x = P γ`,
where `P` is `sourceMatrix source`. No condition is put on `γ`; admixture fractions are the
points of the standard simplex. -/
def admixedHeterozygosity {J : ℕ} [Fintype κ] (source : κ → StdSimplex ℝ (Fin J))
    (γ : κ → ℝ) : ℝ :=
  populationGeneDiversity (sourceMatrix source *ᵥ γ)

/-- The matrix `𝟙 𝟙ᵀ - Pᵀ P` of the admixed heterozygosity, where `P` is `sourceMatrix source`;
its entry at sources `k, ℓ` is `1 - p k ⬝ p ℓ`. -/
def admixtureMatrix [Fintype ι] (source : κ → StdSimplex ℝ ι) : Matrix κ κ ℝ :=
  vecMulVec 1 1 - (sourceMatrix source)ᵀ * sourceMatrix source

end Domains.Biology.PopulationGenetics.AdmixedHeterozygosity
