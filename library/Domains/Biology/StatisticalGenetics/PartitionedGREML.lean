/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.StatisticalGenetics.GREMLREML
public import MathlibExt.Probability.Moments.CovarianceMatrix

/-!
# Partitioned GREML with several relationship matrices

`partitionedGreml_eq` identifies the covariance of the phenotype and the variance fractions
for a mixed model with one random effect per block of markers.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix CDIS

namespace MathlibExt.Biology.StatisticalGenetics.GREMLREML

variable {n k p : ℕ} {m : Fin k → ℕ}

-- The covariance and the blockwise fractions. The genetic covariance already includes the
-- component weights, so its coefficient in `gremlCov` is one.
noncomputable def partitionedGreml (Z : (c : Fin k) → Matrix (Fin n) (Fin (m c)) ℝ)
    (σSq : Fin k → ℝ) (σeSq σPSq : ℝ) : Matrix (Fin n) (Fin n) ℝ × (Fin k → ℝ) :=
  (gremlCov (∑ c, σSq c • Matrix.of (GREML.grm (Z c))) (1, σeSq), fun c => σSq c / σPSq)

/-- Partitioned GREML. For `n` individuals, the disjoint SNP blocks have real genotype
matrices `Z c` with `m c` columns and relationship matrices `A c = Z c (Z c)ᵀ / m c`.
On a probability space let `g c` and `ε` be square-integrable random vectors, mutually
uncorrelated across blocks and with the residual, with covariances `σSq c • A c` and
`σeSq • I`, respectively. For fixed real design `X` and coefficients `β`, the model
`y = X β + ∑ c, g c + ε` has covariance `∑ c, σSq c • A c + σeSq • I`.
The second output gives the fractions `h² c = σSq c / σPSq` for supplied phenotypic
variance `σPSq`. The formulas use real parameters, with division by zero giving zero;
an empty block has zero relationship matrix and with no blocks only the residual remains.

Source: [J. Yang et al., *Genome partitioning of genetic variation for complex traits using
common SNPs* (Online Methods, partitioning by chromosome, segment, and genic and intergenic
regions)][yang2011partitioning] (not read; unverified) -/
theorem partitionedGreml_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (Z : (c : Fin k) → Matrix (Fin n) (Fin (m c)) ℝ)
    (σSq : Fin k → ℝ) (σeSq σPSq : ℝ) (X : Matrix (Fin n) (Fin p) ℝ) (β : Fin p → ℝ)
    (g : Fin k → Fin n → Ω → ℝ) (ε : Fin n → Ω → ℝ)
    (hg : ∀ c i, MemLp (g c i) 2 μ) (hε : ∀ i, MemLp (ε i) 2 μ)
    (hgg : Pairwise fun c d => ∀ i j, cov[g c i, g d j; μ] = 0)
    (hgε : ∀ c i j, cov[g c i, ε j; μ] = 0)
    (hG : ∀ c, covMatrix (g c) μ = σSq c • Matrix.of (GREML.grm (Z c)))
    (hE : covMatrix ε μ = σeSq • (1 : Matrix (Fin n) (Fin n) ℝ)) :
    let y := fun i ω => (X *ᵥ β) i + ((∑ c, g c i) + ε i) ω
    (covMatrix y μ, fun c => σSq c / σPSq) = partitionedGreml Z σSq σeSq σPSq := by
  refine Prod.ext ?_ rfl
  ext i j
  have hs (a : Fin n) : MemLp (∑ c, g c a) 2 μ :=
    memLp_finsetSum' _ fun c _ => hg c a
  have hcross (a b : Fin n) : cov[∑ c, g c a, ε b; μ] = 0 := by
    rw [covariance_sum_left (fun c => hg c a) (hε b)]
    simp [hgε]
  have hblock (c : Fin k) :
      ∑ d, cov[g c i, g d j; μ] = (σSq c • Matrix.of (GREML.grm (Z c))) i j := by
    rw [Fintype.sum_eq_single c (fun d hd => hgg hd.symm i j)]
    exact congrArg (fun A => A i j) (hG c)
  simp only [partitionedGreml, gremlCov, one_smul, Matrix.add_apply, Matrix.sum_apply,
    covMatrix, Matrix.of_apply]
  rw [covariance_const_add_left (((hs i).add (hε i)).integrable one_le_two),
    covariance_const_add_right (((hs j).add (hε j)).integrable one_le_two),
    covariance_add_left (hs i) (hε i) ((hs j).add (hε j)),
    covariance_add_right (hs i) (hs j) (hε j), covariance_add_right (hε i) (hs j) (hε j),
    covariance_comm (ε i) (∑ c, g c j), hcross, hcross, add_zero, zero_add,
    covariance_sum_sum (fun c => hg c i) (fun c => hg c j)]
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun c _ => hblock c)
    (congrArg (fun A => A i j) hE)

end MathlibExt.Biology.StatisticalGenetics.GREMLREML
