/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import MathlibExt.Probability.SmallUrn

/-!
# Limit laws for strictly balanced small urns

The target combines convergence of the normalized configuration with the Gaussian limit
of its centered fluctuations.
-/

open Filter MeasureTheory ProbabilityTheory Topology

namespace ProbabilityTheory.IsSmallUrn

/-- **Strong law and central limit theorem for a strictly balanced small urn.** Let $C_n$
be the configuration after $n$ draws on a filtered probability space. Its initial mass is
fixed and positive. At each step a color is drawn in proportion to its current mass and its
row of the real replacement matrix $R$ is added. The urn is tenable: almost surely all masses
remain nonnegative and the total stays positive. Write $U$ for a real right eigenbasis of $R$
and $V$ for its inverse. Index the eigenvalues $a_i$ in decreasing order, allowing ties,
from $0$ through $d$. Assume $s=a_0>0$ and $2a_i<s$ for all $i>0$, with $U$'s first column
all ones and $v=V_{0,\cdot}$ a probability vector.

Then $C_n/(ns)$ tends to $v$ almost surely and in $L^r$ for every real $r>0$. The matrix
$\Sigma$ given by the small-urn covariance formula is positive semidefinite and
$(C_n-ns v)/\sqrt n$ converges in distribution to the centered Gaussian with covariance
$\Sigma$, including the singular case. Both rescalings at $n=0$ give zero.

Source: [K. P. Choi, G. Kaur and T. Wu, *On asymptotic joint distributions of cherries and
pitchforks for random phylogenetic trees* (Theorems 1–2)
(not read; unverified)][choi2021cherries]. -/
public theorem_wanted limitLaws {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℕ m} {d : ℕ}
    {C : ℕ → Ω → Fin (d + 1) → ℝ} {D : ℕ → Ω → Fin (d + 1)} {t₀ : ℝ}
    {R U V : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} {a : Fin (d + 1) → ℝ}
    (h : IsSmallUrn P ℱ C D t₀ R U V a) :
    (∀ᵐ ω ∂P, Tendsto (fun n : ℕ => (n * a 0)⁻¹ • C n ω) atTop (𝓝 (V 0))) ∧
    (∀ r : ℝ, 0 < r → Tendsto (fun n : ℕ =>
      eLpNorm (fun ω => (n * a 0)⁻¹ • C n ω - V 0) (ENNReal.ofReal r) P) atTop (𝓝 0)) ∧
    (smallUrnCovariance U V a).PosSemidef ∧
    TendstoInDistribution (fun (n : ℕ) (ω : Ω) =>
      WithLp.toLp 2 ((Real.sqrt n)⁻¹ • (C n ω - (n * a 0) • V 0)))
      atTop id (fun _ => P) (multivariateGaussian 0 (smallUrnCovariance U V a))

end ProbabilityTheory.IsSmallUrn
