/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.Topology.Algebra.Star.Unitary
public import MathlibExt.MeasureTheory.OptimalTransport.Wasserstein
public import MathlibExt.Probability.SampleEmpiricalMeasure
public import MathlibExt.Probability.SpinGlass.SherringtonKirkpatrick

/-!
# Rotated Ising pressure and spectral data

The rotation acts on the spin vector in the quadratic term only. The linear term uses
unrotated spins, and the partition sum is averaged over all spin configurations before
we take its logarithm. The same empirical law construction applies to either input vector.

## References

These definitions follow the ATLAS page *Rotated Ising pressure and spectral data*,
which credits [OpenAI, *openai/math* (`ComparatorChallenges/InvariantIsing.lean`,
lines 14–226)][openai2026math3344da59] (not read; unverified).
-/

@[expose] public section

namespace MathlibExt.Probability.InvariantIsing

open _root_.MeasureTheory TopologicalSpace
open scoped ENNReal Matrix.Norms.L2Operator
open MathlibExt.Probability.SherringtonKirkpatrick (spin)
open MathlibExt.Probability.SampleEmpiricalMeasure
open MathlibExt.MeasureTheory.OptimalTransport.Wasserstein
open MathlibExt.MeasureTheory.OptimalTransport.KantorovichWanted (IsCoupling)

variable {N : ℕ}

/-- For $N>0$, an energy with eigenvalues $d$, field $c$ and orthogonal matrix $U$.
A true spin is $+1$ and a false spin is $-1$. For the resulting vector $s$ the energy is
$\frac12\sum_i d_i(Us)_i^2 + \sum_i c_i s_i$. -/
noncomputable def energy [NeZero N] (d c : Fin N → ℝ) (U : Matrix.orthogonalGroup (Fin N) ℝ)
    (σ : Fin N → Bool) : ℝ :=
  let s := spin ∘ σ
  (1 / 2 : ℝ) * (∑ i, d i * (U.val.mulVec s i) ^ 2) + ∑ i, c i * s i

/-- For $N>0$, the pressure of the rotated Ising model with eigenvalues $d$, field $c$
and orthogonal matrix $U$ is $N^{-1}\log(2^{-N}\sum_s \exp(H(s)))$, summed over every
sign vector, with $H(s)=\frac12\sum_i d_i(Us)_i^2 + \sum_i c_i s_i$. -/
noncomputable def pressure [NeZero N] (d c : Fin N → ℝ) (U : Matrix.orthogonalGroup (Fin N) ℝ) :
    ℝ :=
  Real.log ((∑ σ : Fin N → Bool, Real.exp (energy d c U σ)) / (2 : ℝ) ^ N) / N

/-- The empirical spectral or field law for a real vector of positive length $N$:
$N^{-1}\sum_i \delta_{x_i}$. Entries beyond the sample play no role. -/
noncomputable def empiricalLaw [NeZero N] (x : Fin N → ℝ) : ProbabilityMeasure ℝ :=
  sampleEmpiricalMeasure (fun i => if h : i < N then x ⟨i, h⟩ else 0) N

/-- The empirical law gives weight $1/N$ to each coordinate, counting repetitions. -/
theorem toMeasure_empiricalLaw [NeZero N] (x : Fin N → ℝ) :
    (empiricalLaw x : Measure ℝ) = (N : ℝ≥0∞)⁻¹ • ∑ i, Measure.dirac (x i) := by
  rw [empiricalLaw, toMeasure_sampleEmpiricalMeasure _ (NeZero.ne N), Finset.sum_range]
  simp

/-- The orthogonal group in positive dimension is compact: it is closed and lies in the
closed unit ball for the operator norm. -/
theorem orthogonalGroup_compactSpace (N : ℕ) [NeZero N] :
    CompactSpace (Matrix.orthogonalGroup (Fin N) ℝ) := by
  let M := Matrix (Fin N) (Fin N) ℝ
  change CompactSpace (unitary M)
  apply isCompact_iff_compactSpace.mp
  refine (isCompact_closedBall (0 : M) 1).of_isClosed_subset isClosed_unitary ?_
  intro U hU
  rw [Metric.mem_closedBall, dist_zero_right, CStarRing.norm_of_mem_unitary hU]

attribute [local instance] orthogonalGroup_compactSpace

/-- The Haar probability law on the full real orthogonal group in positive dimension.
Inversion turns the left-invariant law normalized on the whole group into a right-invariant one. -/
noncomputable def rotationLaw (N : ℕ) [NeZero N] :
    ProbabilityMeasure (Matrix.orthogonalGroup (Fin N) ℝ) :=
  let K : PositiveCompacts (Matrix.orthogonalGroup (Fin N) ℝ) := ⊤
  have : IsProbabilityMeasure (Measure.haarMeasure K) := ⟨Measure.haarMeasure_self⟩
  ⟨(Measure.haarMeasure K).inv, by rw [Measure.inv_def]; infer_instance⟩

/-- A probability law on $O(N)$ for $N>0$ is the rotation law exactly when it is invariant
under right multiplication by each orthogonal matrix. -/
theorem eq_rotationLaw_iff [NeZero N] (μ : ProbabilityMeasure (Matrix.orthogonalGroup (Fin N) ℝ)) :
    μ = rotationLaw N ↔ μ.toMeasure.IsMulRightInvariant := by
  constructor
  · rintro rfl
    change (Measure.haarMeasure
      (⊤ : PositiveCompacts (Matrix.orthogonalGroup (Fin N) ℝ))).inv.IsMulRightInvariant
    infer_instance
  · intro hμ
    have : IsProbabilityMeasure μ.toMeasure.inv := by rw [Measure.inv_def]; infer_instance
    have h := (Measure.haarMeasure_eq_iff (⊤ : PositiveCompacts (Matrix.orthogonalGroup (Fin N) ℝ))
      μ.toMeasure.inv).mpr (by simp)
    apply Subtype.ext
    exact (μ.toMeasure.inv_inv).symm.trans (congrArg Measure.inv h.symm)

/-- A joint law of $((d,c),U)$ at size $N>0$ is conditionally Haar when it is the product
of the joint marginal of the eigenvalues and field with the Haar rotation law. There is no
independence requirement between $d$ and $c$, or between data at different sizes. -/
def IsConditionallyHaar [NeZero N] (ρ : ProbabilityMeasure
    (((Fin N → ℝ) × (Fin N → ℝ)) × Matrix.orthogonalGroup (Fin N) ℝ)) : Prop :=
  ρ = (ρ.map Prod.fst).prod (rotationLaw N)

/-- The order-one Wasserstein distance of real field laws is the infimum, over all their
couplings, of the expected absolute difference. Infinite costs are allowed. -/
theorem wasserstein_one_fieldLaw (μ ν : ProbabilityMeasure ℝ) :
    wasserstein 1 μ ν = ⨅ (π : ProbabilityMeasure (ℝ × ℝ)) (_ : IsCoupling μ ν π),
      ∫⁻ z, ENNReal.ofReal |z.1 - z.2| ∂(π : Measure (ℝ × ℝ)) := by
  simp [wasserstein, transportCost, edist_dist, Real.dist_eq]

end MathlibExt.Probability.InvariantIsing
