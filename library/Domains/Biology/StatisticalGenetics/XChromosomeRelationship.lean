/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Matrix.Block

/-!
# X-chromosome relationship matrix and dosage compensation

For `N` X-chromosome SNPs with reference allele frequencies `p i`, males carry `0` or `1` reference
alleles and females `0`, `1` or `2`. Standardizing each genotype by its variance under
Hardy–Weinberg equilibrium gives the X-chromosome relationship estimates for male–male,
female–female and male–female pairs. With the lyonization coefficient `d`, the X-linked
covariances of the phenotypes of two males, two females, or a male and a female are
`d² A^M σ²_X(F)`, `A^F σ²_X(F)` and `d A^MF σ²_X(F)`.

## Main definitions

* `maleRelationship`, `femaleRelationship`, `maleFemaleRelationship`: the X-chromosome
  relationship estimates `Â^M`, `Â^F` and `Â^MF`.
* `relationshipMatrix`: the three estimates as one matrix over the males and the females.
* `xLinkedCovariance`: the X-linked phenotypic covariance matrix of males and females.
* `DosageCompensation`, `lyonizationCoefficient`: the three dosage-compensation scenarios and their
  lyonization coefficients `1`, `1 / √2` and `√2`.

## Conventions

* The `N` SNPs are indexed by `Fin N`, the males by a finite type `ι` and the females by a finite
  type `κ`; the genotype of individual `j` at SNP `i` is `x i j`, as in the source's `x_ij`.
* The relationship and covariance matrices of males and females are indexed by `ι ⊕ κ`, males
  first.
-/

@[expose] public section

open Matrix

namespace Domains.Biology.StatisticalGenetics.XChromosomeRelationship

/-- **Male–male X-chromosome relationship estimate.** For $N$ X-chromosome SNPs with reference
allele frequencies $p_i$ and the reference allele counts $x^M_{ij} \in \{0, 1\}$ of males $j$,

$$\hat A^M_{jk} = \frac{1}{N} \sum_{i=1}^{N}
  \frac{(x^M_{ij} - p_i)(x^M_{ik} - p_i)}{p_i (1 - p_i)}.$$

The page's range $\{0, 1\}$ of the counts is kept as a hypothesis that the formula does not use.
The average and the denominators need $N > 0$ SNPs, each polymorphic, $0 < p_i < 1$; the page leaves
these conditions implicit, and keeping them as hypotheses that the formula does not use is
introduced here.

Source: as defined on the repository page *X-chromosome relationship matrix and dosage
compensation* (`x-chromosome-relationship-matrix-and-dosage-compensation.md` under
`graph/roadmap/Biology/statistical-genetics/greml-and-haseman-elston-estimation-of-snp-herit`),
which credits [J. Yang et al., *Genome partitioning of genetic variation for complex traits using
common SNPs* (Online Methods, variance attributable to the X chromosome)][yang2011partitioning]
(not read; unverified). -/
noncomputable def maleRelationship {N : ℕ} {ι : Type*} (p : Fin N → ℝ) (xM : Fin N → ι → ℝ)
    (_hN : 0 < N) (_hp : ∀ i, 0 < p i ∧ p i < 1) (_hxM : ∀ i j, xM i j = 0 ∨ xM i j = 1) :
    Matrix ι ι ℝ :=
  fun j k => (∑ i, (xM i j - p i) * (xM i k - p i) / (p i * (1 - p i))) / N

/-- **Female–female X-chromosome relationship estimate.** For $N$ X-chromosome SNPs with
reference allele frequencies $p_i$ and the reference allele counts $x^F_{ij} \in \{0, 1, 2\}$ of
females $j$,

$$\hat A^F_{jk} = \frac{1}{N} \sum_{i=1}^{N}
  \frac{(x^F_{ij} - 2p_i)(x^F_{ik} - 2p_i)}{2 p_i (1 - p_i)}.$$

The page's range $\{0, 1, 2\}$ of the counts is kept as a hypothesis that the formula does not use.
The average and the denominators need $N > 0$ SNPs, each polymorphic, $0 < p_i < 1$; the page leaves
these conditions implicit, and keeping them as hypotheses that the formula does not use is
introduced here.

Source: as defined on the repository page *X-chromosome relationship matrix and dosage
compensation* (`x-chromosome-relationship-matrix-and-dosage-compensation.md` under
`graph/roadmap/Biology/statistical-genetics/greml-and-haseman-elston-estimation-of-snp-herit`),
which credits [J. Yang et al., *Genome partitioning of genetic variation for complex traits using
common SNPs* (Online Methods, variance attributable to the X chromosome)][yang2011partitioning]
(not read; unverified). -/
noncomputable def femaleRelationship {N : ℕ} {κ : Type*} (p : Fin N → ℝ) (xF : Fin N → κ → ℝ)
    (_hN : 0 < N) (_hp : ∀ i, 0 < p i ∧ p i < 1)
    (_hxF : ∀ i j, xF i j = 0 ∨ xF i j = 1 ∨ xF i j = 2) : Matrix κ κ ℝ :=
  fun j k => (∑ i, (xF i j - 2 * p i) * (xF i k - 2 * p i) / (2 * p i * (1 - p i))) / N

/-- **Male–female X-chromosome relationship estimate.** For $N$ X-chromosome SNPs with reference
allele frequencies $p_i$, the reference allele counts $x^M_{ij} \in \{0, 1\}$ of males $j$ and
$x^F_{ik} \in \{0, 1, 2\}$ of females $k$,

$$\hat A^{MF}_{jk} = \frac{1}{N} \sum_{i=1}^{N}
  \frac{(x^M_{ij} - p_i)(x^F_{ik} - 2p_i)}{\sqrt{2}\, p_i (1 - p_i)}.$$

The page's ranges $\{0, 1\}$ and $\{0, 1, 2\}$ of the counts are kept as hypotheses that the
formula does not use. The average and the denominators need $N > 0$ SNPs, each polymorphic,
$0 < p_i < 1$; the page leaves these conditions implicit, and keeping them as hypotheses that the
formula does not use is introduced here.

Source: as defined on the repository page *X-chromosome relationship matrix and dosage
compensation* (`x-chromosome-relationship-matrix-and-dosage-compensation.md` under
`graph/roadmap/Biology/statistical-genetics/greml-and-haseman-elston-estimation-of-snp-herit`),
which credits [J. Yang et al., *Genome partitioning of genetic variation for complex traits using
common SNPs* (Online Methods, variance attributable to the X chromosome)][yang2011partitioning]
(not read; unverified). -/
noncomputable def maleFemaleRelationship {N : ℕ} {ι κ : Type*} (p : Fin N → ℝ)
    (xM : Fin N → ι → ℝ) (xF : Fin N → κ → ℝ) (_hN : 0 < N) (_hp : ∀ i, 0 < p i ∧ p i < 1)
    (_hxM : ∀ i j, xM i j = 0 ∨ xM i j = 1)
    (_hxF : ∀ i j, xF i j = 0 ∨ xF i j = 1 ∨ xF i j = 2) : Matrix ι κ ℝ :=
  fun j k => (∑ i, (xM i j - p i) * (xF i k - 2 * p i) / (Real.sqrt 2 * p i * (1 - p i))) / N

/-- **X-chromosome relationship matrix.** For $N$ X-chromosome SNPs with reference allele
frequencies $p_i$, the reference allele counts $x^M_{ij} \in \{0, 1\}$ of males $j$ and
$x^F_{ij} \in \{0, 1, 2\}$ of females $j$, the matrix over the males and the females, males first,
whose male–male, female–female and male–female entries are the relationship estimates
$\hat A^M_{jk}$ (`maleRelationship`), $\hat A^F_{jk}$ (`femaleRelationship`) and
$\hat A^{MF}_{jk}$ (`maleFemaleRelationship`), with the female–male block the transpose of the
male–female one.

The page's ranges of the counts, and the conditions $N > 0$ and $0 < p_i < 1$ introduced for the
three estimates, are kept as hypotheses. Assembling the three estimates into one matrix, with the
female–male block the transpose of the male–female one, is introduced here.

Source: as defined on the repository page *X-chromosome relationship matrix and dosage
compensation* (`x-chromosome-relationship-matrix-and-dosage-compensation.md` under
`graph/roadmap/Biology/statistical-genetics/greml-and-haseman-elston-estimation-of-snp-herit`),
which credits [J. Yang et al., *Genome partitioning of genetic variation for complex traits using
common SNPs* (Online Methods, variance attributable to the X chromosome)][yang2011partitioning]
(not read; unverified). -/
noncomputable def relationshipMatrix {N : ℕ} {ι κ : Type*} (p : Fin N → ℝ) (xM : Fin N → ι → ℝ)
    (xF : Fin N → κ → ℝ) (hN : 0 < N) (hp : ∀ i, 0 < p i ∧ p i < 1)
    (hxM : ∀ i j, xM i j = 0 ∨ xM i j = 1) (hxF : ∀ i j, xF i j = 0 ∨ xF i j = 1 ∨ xF i j = 2) :
    Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ :=
  fromBlocks (maleRelationship p xM hN hp hxM) (maleFemaleRelationship p xM xF hN hp hxM hxF)
    (maleFemaleRelationship p xM xF hN hp hxM hxF)ᵀ (femaleRelationship p xF hN hp hxF)

/-- **X-linked phenotypic covariance matrix.** With male–female genetic correlation $1$ and
X-linked genetic standard deviations $\sigma_{X(M)} = d\, \sigma_{X(F)}$ in males and females, the
X-linked phenotypic covariances of males $j, k$ and females $j, k$, for relationship matrices
$A^M$ (male–male), $A^F$ (female–female) and $A^{MF}$ (male–female), are

$$\operatorname{cov}_X(y^M_j, y^M_k) = d^2 A^M_{jk} \sigma^2_{X(F)}, \quad
  \operatorname{cov}_X(y^F_j, y^F_k) = A^F_{jk} \sigma^2_{X(F)}, \quad
  \operatorname{cov}_X(y^M_j, y^F_k) = d\, A^{MF}_{jk} \sigma^2_{X(F)}.$$

This is the matrix of these covariances over the males and the females, males first, with the
female–male block the transpose of the male–female one.

Taking the covariances of a female and a male as the transpose of the male–female block is
introduced here.

Source: as defined on the repository page *X-chromosome relationship matrix and dosage
compensation* (`x-chromosome-relationship-matrix-and-dosage-compensation.md` under
`graph/roadmap/Biology/statistical-genetics/greml-and-haseman-elston-estimation-of-snp-herit`),
which credits [J. Yang et al., *Genome partitioning of genetic variation for complex traits using
common SNPs* (Online Methods, variance attributable to the X chromosome)][yang2011partitioning]
(not read; unverified). -/
noncomputable def xLinkedCovariance {ι κ : Type*} (AM : Matrix ι ι ℝ) (AF : Matrix κ κ ℝ)
    (AMF : Matrix ι κ ℝ) (d σXF2 : ℝ) : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ :=
  fromBlocks ((d ^ 2 * σXF2) • AM) ((d * σXF2) • AMF) ((d * σXF2) • AMFᵀ) (σXF2 • AF)

/-- **Dosage-compensation scenarios.** The X-linked genetic variance is equal in both sexes
(`equalVariance`), there is no dosage compensation, with both female X chromosomes active
(`noCompensation`), or there is full dosage compensation, with one female X chromosome inactive
(`fullCompensation`).

Source: as defined on the repository page *X-chromosome relationship matrix and dosage
compensation* (`x-chromosome-relationship-matrix-and-dosage-compensation.md` under
`graph/roadmap/Biology/statistical-genetics/greml-and-haseman-elston-estimation-of-snp-herit`),
which credits [J. Yang et al., *Genome partitioning of genetic variation for complex traits using
common SNPs* (Online Methods, variance attributable to the X chromosome)][yang2011partitioning]
(not read; unverified). -/
inductive DosageCompensation where
  /-- Equal X-linked genetic variance in both sexes. -/
  | equalVariance
  /-- No dosage compensation: both female X chromosomes are active. -/
  | noCompensation
  /-- Full dosage compensation: one female X chromosome is inactive. -/
  | fullCompensation

/-- **Lyonization coefficient.** The lyonization coefficient $d$, with
$\sigma_{X(M)} = d\, \sigma_{X(F)}$, is $d = 1$ for equal X-linked genetic variance in both sexes,
$d = 1/\sqrt{2}$ with no dosage compensation (both female X chromosomes active), and $d = \sqrt{2}$
with full dosage compensation (one female X chromosome inactive).

Source: as defined on the repository page *X-chromosome relationship matrix and dosage
compensation* (`x-chromosome-relationship-matrix-and-dosage-compensation.md` under
`graph/roadmap/Biology/statistical-genetics/greml-and-haseman-elston-estimation-of-snp-herit`),
which credits [J. Yang et al., *Genome partitioning of genetic variation for complex traits using
common SNPs* (Online Methods, variance attributable to the X chromosome)][yang2011partitioning]
(not read; unverified). -/
noncomputable def lyonizationCoefficient : DosageCompensation → ℝ
  | .equalVariance => 1
  | .noCompensation => 1 / Real.sqrt 2
  | .fullCompensation => Real.sqrt 2

end Domains.Biology.StatisticalGenetics.XChromosomeRelationship
