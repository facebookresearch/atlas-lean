/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.StatisticalGenetics.CisTransIBDHeritability
public import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.FinCases

/-!
# Cross-tissue heritability from identity by descent

Stack the standardized expression of one gene in two tissues, first `b` and then `a`,
using the same individual indices for each. The covariance `W` separates the local and
genome-wide identity-by-descent (IBD) contributions from a residual shared only by the
two observations of the same individual. `covarianceBlocks` identifies the entries of the
centered Gaussian covariance. `singleTissueBlocks` recovers the two single-tissue models.
-/

@[expose] public noncomputable section

namespace Domains.Biology.StatisticalGenetics.TissuePair

open Matrix ProbabilityTheory MeasureTheory MetaMathlibExt
open scoped Kronecker

/-- Parameters for one gene in the two tissues. The shared components are covariances,
not squares of additional parameters, and may have either sign. -/
structure Traits where
  /-- Cis variance in tissue `b`. -/
  cisB : ℝ
  /-- Cis variance in tissue `a`. -/
  cisA : ℝ
  /-- Trans variance in tissue `b`. -/
  transB : ℝ
  /-- Trans variance in tissue `a`. -/
  transA : ℝ
  /-- Cross-tissue covariance attributable to cis regulation. -/
  sharedC : ℝ
  /-- Cross-tissue covariance attributable to trans regulation. -/
  sharedT : ℝ
  /-- Within-individual correlation of standardized expression in the two tissues. -/
  ρ : ℝ

/-- Tissue covariance factor for local IBD. -/
def cis (p : Traits) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![p.cisB, p.sharedC; p.sharedC, p.cisA]

/-- Tissue covariance factor for genome-wide IBD. -/
def transG (p : Traits) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![p.transB, p.sharedT; p.sharedT, p.transA]

/-- Cross-tissue heritability: the sum of the two inherited cross-covariances. -/
def inherited (p : Traits) := p.sharedC + p.sharedT

/-- The residual variances are one minus each tissue's total heritability. The residual
cross-covariance is the within-individual correlation minus cross-tissue heritability. -/
def residual (p : Traits) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1 - (p.cisB + p.transB), p.ρ - inherited p;
     p.ρ - inherited p, 1 - (p.cisA + p.transA)]

variable {n : ℕ} (G H : Matrix (Fin n) (Fin n) ℝ)

/-- Covariance of the stacked vector, indexed by tissue then individual, with local IBD
`G` and genome-wide IBD `H`. Tissue `0` is `b`, tissue `1` is `a`. -/
def W (p : Traits) :=
  cis p ⊗ₖ G + transG p ⊗ₖ H + residual p ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)

/-- Centered Gaussian model, with covariance `W G H p` when it is positive semidefinite. -/
def law (p : Traits) := multivariateGaussian 0 (W G H p)

/-- Joint maximum likelihood fits of all seven parameters to a stacked observation `y`.
Use the centered Gaussian density on the positive definite covariance domain. The fit set
need not be a singleton and no attainment is assumed. -/
def fits (y : Fin 2 × Fin n → ℝ) : Set Traits :=
  {p | (W G H p).PosDef ∧ IsMaxOn (fun q => multivariateGaussianPDFReal 0 (W G H q)
    (WithLp.toLp 2 y)) {q | (W G H q).PosDef} p}

/-- The mean over genes of the cis fraction of cross-tissue heritability. It is undefined
for an empty collection or if any gene has zero cross-tissue heritability. -/
def meanRatio {g : ℕ} (p : Fin g → Traits) : Option ℝ :=
  if g = 0 ∨ ∃ i, inherited (p i) = 0 then none
  else some ((∑ i, (p i).sharedC / inherited (p i)) / g)

/-- Ratio of the sums of the cis and total inherited covariances, undefined for a zero
total. This alternative aggregation need not equal the mean of the per-gene ratios. -/
def meanShare {g : ℕ} (p : Fin g → Traits) : Option ℝ :=
  if ∑ i, inherited (p i) = 0 then none else some ((∑ i, (p i).sharedC) / ∑ i, inherited (p i))

/-- **Cross-tissue heritability by Kronecker-structured variance components.** For positive
semidefinite local and genome-wide IBD matrices with unit diagonals, if all three tissue
factors are positive semidefinite, `W` is positive semidefinite and gives the coordinate
covariances of the centered Gaussian law. Every variance is one. The upper-left and upper-right
cis blocks are `cisB` and `sharedC` times local IBD. The cross-tissue covariance is `ρ` within an
individual and the sum of the two inherited contributions between distinct individuals.

Source: A. L. Price, A. Helgason, G. Thorleifsson, S. A. McCarroll, A. Kong and K. Stefansson,
*Single-tissue and cross-tissue heritability of gene expression via identity-by-descent in
related or unrelated individuals*, PLoS Genetics (2011), e1001317, Methods "Cross-tissue
analysis" and Results "Cross-tissue analysis", <https://doi.org/10.1371/journal.pgen.1001317>,
PMCID PMC3044684 (not read; unverified). -/
theorem covarianceBlocks (p : Traits) :
  G.PosSemidef → H.PosSemidef → (∀ i, G i i = 1) → (∀ i, H i i = 1) →
  (cis p).PosSemidef → (transG p).PosSemidef → (residual p).PosSemidef →
  (W G H p).PosSemidef ∧
  (∀ i j, cov[fun x => x i, fun x => x j; law G H p] = W G H p i j) ∧
  (∀ i, W G H p i i = 1) ∧
  (∀ s t, (cis p ⊗ₖ G) (0,s) (0,t) = p.cisB * G s t ∧
    (cis p ⊗ₖ G) (0,s) (1,t) = p.sharedC * G s t ∧
    W G H p (0,s) (1,t) = if s = t then p.ρ else p.sharedC * G s t + p.sharedT * H s t) := by
  intro hg hh dg dh hc ht hr
  have hw : (W G H p).PosSemidef :=
    ((hc.kronecker hg).add (ht.kronecker hh)).add (hr.kronecker Matrix.PosSemidef.one)
  refine ⟨hw, fun i j => covariance_eval_multivariateGaussian hw i j, ?_, ?_⟩
  · rintro ⟨i, s⟩
    fin_cases i <;> simp [W, cis, transG, residual, dg, dh]
  · intro s t
    refine ⟨rfl, rfl, ?_⟩
    by_cases h : s = t
    · subst t
      simp [W, cis, transG, residual, inherited, dg, dh]
    · simp [W, cis, transG, h]

/-- A positive semidefinite cis factor bounds the squared shared cis covariance by the
product of the two tissue-specific cis variances. -/
theorem sharedC_sq_le (p : Traits) (hc : (cis p).PosSemidef) :
    p.sharedC ^ 2 ≤ p.cisB * p.cisA := by
  simpa [cis, Matrix.det_fin_two, sub_nonneg, sq] using hc.det_nonneg

open WantedExt.Biology.CisTransIBDHeritabilityWanted
open MathlibExt.Biology.StatisticalGenetics.LDScore (IsStandardized)

/-- For two standardized expression matrices on the same nonempty sets of individuals and
genes, use the same nonempty collection of local IBD blocks with entries `0`, `1/2`, `1` and
unit diagonals, and the same gene-to-block assignment. With the resulting local and genome-wide
IBD matrices, the two diagonal tissue blocks are exactly the single-tissue cis–trans covariances
for the corresponding pairs of variance components. -/
theorem singleTissueBlocks {k m : ℕ} (hn : 0 < n) (hk : 0 < k) (hm : 0 < m)
    (blocks : Fin m → Matrix (Fin n) (Fin n) ℝ) (geneBlock : Fin k → Fin m)
    (hlocal : ∀ b s t, blocks b s t ∈ ({0, 1 / 2, 1} : Set ℝ))
    (hdiag : ∀ b s, blocks b s s = 1)
    (eb ea : Matrix (Fin n) (Fin k) ℝ) (hb : IsStandardized eb) (ha : IsStandardized ea)
    (g : Fin k) (p : Traits) :
    let model := cisTransIBDAnalysis n k m hn hk hm blocks geneBlock hlocal hdiag
    let B := (model eb hb).val
    let A := (model ea ha).val
    let V := W (B.geneIBD g) B.genomeIBD p
    V.submatrix (Prod.mk 0) (Prod.mk 0) = B.cisTransCov g (p.cisB, p.transB) ∧
      V.submatrix (Prod.mk 1) (Prod.mk 1) = A.cisTransCov g (p.cisA, p.transA) := by
  intro model B A V
  obtain ⟨_, _, _, _, _, _, _, _, hB, _⟩ := (model eb hb).property
  obtain ⟨_, _, _, _, _, _, _, _, hA, _⟩ := (model ea ha).property
  constructor
  · rw [hB]
    ext s t
    simp [V, W, cis, transG, residual, B, sub_sub]
  · rw [hA]
    have hg : A.geneIBD g = B.geneIBD g := rfl
    have hh : A.genomeIBD = B.genomeIBD := rfl
    change _ = p.cisA • A.geneIBD g + p.transA • A.genomeIBD + (1 - p.cisA - p.transA) • 1
    rw [hg, hh]
    ext s t
    simp [V, W, cis, transG, residual, sub_sub]

end Domains.Biology.StatisticalGenetics.TissuePair
