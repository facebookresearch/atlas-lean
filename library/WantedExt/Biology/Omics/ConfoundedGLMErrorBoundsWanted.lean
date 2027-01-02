/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Omics.ConfoundedGLMSample
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Error bounds for GCATE estimation in a confounded exponential-family GLM

The first two steps of the GCATE algorithm of Du, Wasserman and Roeder fit the natural parameters
`Θ = X Fᵀ + W Γᵀ` by joint maximum likelihood under `P_X W = 0`, then estimate the column space of
the confounder loadings from a condensed singular value decomposition of the fitted latent
component. Under Assumptions 1–3, Theorem 3 bounds the error of the estimated projection `P_Γ̂` in
operator norm, in probability, as `n, p → ∞`. It is stated here over the sampling model
`Domains.Biology.Omics.ConfoundedGLM.IsConfoundedSample` and the
estimation steps `Domains.Biology.Omics.ConfoundedGLM.IsJointMLEFeasible` and
`Domains.Biology.Omics.ConfoundedGLM.latentCoefEstimate`, with `P_Γ̂` the hat matrix of the linear
model library. Theorem 2, the bound on the fitted natural parameters, is proved in
`Domains.Biology.Omics.ConfoundedGLMErrorBounds`.

## Main statements

* `latentCoef_projection_error`: the operator-norm part of Theorem 3,
  `‖P_Γ̂ - P_Γ*‖_op = O_P((n ∧ p)^(-1/2))`. The entrywise part is left out: it is false for
  a step-1 estimate that is only known to fit at least as well as the truth.

## References

* J.-H. Du, L. Wasserman and K. Roeder, "Simultaneous inference for generalized linear models
  with unmeasured confounders", arXiv:2309.07261v5, Section 3.2 and Appendix C.
-/

@[expose] public section

namespace WantedExt.Biology.Omics.ConfoundedGLMErrorBoundsWanted

open Matrix MeasureTheory ProbabilityTheory Filter Topology
open MathlibExt.Probability Domains.Biology.Omics.ConfoundedGLM
open MathlibExt.Probability.Statistics.LinearModel
open scoped Matrix.Norms.L2Operator

/-- **Estimation error of the projection onto the latent coefficients.** Fix a regular exponential
family `F`, the numbers `d` of covariates and `r` of confounders, constants `C > 1` and `ν > 0`, and
a deterministic sequence `ι_n → 1`. For all large `n` and `p` (both at least some `N₀`) let a sample
of size `n` with `p` genes satisfy the sampling model (`IsConfoundedSample`) and Assumptions 1–3
with the constants `C` and `ν` and the probability `ι_n`. Let step 1 of GCATE give `(F̂, Ŵ₀, Γ̂₀)`,
feasible for problem (3.4) (`IsJointMLEFeasible`), with `L(X F̂ᵀ + Ŵ₀ Γ̂₀ᵀ) ≤ L(Θ*)` (`negLogLik`)
whenever `Θ* ∈ R_C^(n×p)`, the property of the step-1 estimate that Theorem 2 uses, and let step 2
give `Γ̂ = √p V Σ^(1/2)` (`latentCoefEstimate`) from a condensed singular value decomposition
`Ŵ₀ Γ̂₀ᵀ = √(n p) U Σ Vᵀ` (`IsCondensedSVD`). Then, as `n, p → ∞`,
`‖P_Γ̂ - P_Γ*‖_op = O_P((n ∧ p)^(-1/2))`: for every `ε > 0` there are `K` and `N` such that,
whenever `n, p ≥ N`, the bound with constant `K` fails with probability at most `ε`. Here
`‖·‖_op` is the spectral norm (`Matrix.Norms.L2Operator`), `P_A = A (Aᵀ A)⁻¹ Aᵀ` the hat matrix
(`hatMatrix`), and probabilities of events are outer measures. The hypotheses are only required for
`n, p ≥ N₀`, since Assumptions 1 and 3 and the decomposition need `p ≥ r` and `n ≥ r`.

Theorem 3 of the source also bounds the entries,
`max_(i,j) |(P_Γ̂ - P_Γ*)_ij| = O_P(√(1 / (p² (n ∧ p))))`. That part is not stated here: it is false
under these hypotheses, which ask only that step 1 fit at least as well as the truth. Take
`d = r = 1`, `n = p`, unit Gaussian noise, `C = ν = 2`, independent random signs `x_i` and `w_i`,
`B = 0`, `D = 0` and `γ_j = 1` for every `j`. Let step 1 fit the genes `2, …, p` by least squares on
`x` and the residual `w̃` of `w` on `x`, and give gene 1 its true coefficient on `x` but the loading
`3/2` instead of `1` on `w̃`; where this is not feasible or fits worse than the truth, let it return
the truth. The least-squares fit gains more likelihood than gene 1 loses with probability tending to
`1`, and then `(P_Γ̂ - P_Γ*)_11` is close to `5 / (4 p)`, not of order `p^(-3/2)`.

Source: J.-H. Du, L. Wasserman and K. Roeder, "Simultaneous inference for generalized linear models
with unmeasured confounders", arXiv:2309.07261v5, Section 3.2, Theorem 3 (its operator-norm part),
and Appendix C. -/
theorem_wanted latentCoef_projection_error (F : RegularExpFamily) (d r : ℕ) {C ν : ℝ}
    (hC : 1 < C) (hν : 0 < ν) (Ω : ℕ → ℕ → Type) [∀ n p, MeasurableSpace (Ω n p)]
    (μ : ∀ n p, Measure (Ω n p)) [∀ n p, IsProbabilityMeasure (μ n p)]
    (X : ∀ n p, Ω n p → Matrix (Fin n) (Fin d) ℝ) (W : ∀ n p, Ω n p → Matrix (Fin n) (Fin r) ℝ)
    (Y : ∀ n p, Ω n p → Fin n → Fin p → ℝ) (B : ∀ n p, Matrix (Fin p) (Fin d) ℝ)
    (Γ : ∀ n p, Matrix (Fin p) (Fin r) ℝ) (D : ℕ → ℕ → Matrix (Fin r) (Fin d) ℝ)
    (s : ℕ → ℕ → ℕ) (ι : ℕ → ℝ) (Sx : ℕ → ℕ → Matrix (Fin d) (Fin d) ℝ)
    (Sw : ℕ → ℕ → Matrix (Fin r) (Fin r) ℝ) (hι : Tendsto ι atTop (𝓝 1)) (N₀ : ℕ)
    (hsample : ∀ n p, N₀ ≤ n → N₀ ≤ p →
      IsConfoundedSample F (μ n p) (X n p) (W n p) (Y n p) (B n p) (Γ n p) (D n p))
    (h1 : ∀ n p, N₀ ≤ n → N₀ ≤ p →
      Assumption1 F C (s n p) (μ n p) (X n p) (W n p) (B n p) (Γ n p) (D n p) (ι n))
    (h2 : ∀ n p, N₀ ≤ n → N₀ ≤ p → Assumption2 (μ n p) (X n p) C ν (Sx n p))
    (h3 : ∀ n p, N₀ ≤ n → N₀ ≤ p → Assumption3 (μ n p) (W n p) (Γ n p) C ν (Sw n p))
    (Fh : ∀ n p, Ω n p → Matrix (Fin p) (Fin d) ℝ) (W0 : ∀ n p, Ω n p → Matrix (Fin n) (Fin r) ℝ)
    (G0 : ∀ n p, Ω n p → Matrix (Fin p) (Fin r) ℝ) (U : ∀ n p, Ω n p → Matrix (Fin n) (Fin r) ℝ)
    (σ : ∀ n p, Ω n p → Fin r → ℝ) (V : ∀ n p, Ω n p → Matrix (Fin p) (Fin r) ℝ)
    (hfeas : ∀ n p, N₀ ≤ n → N₀ ≤ p → ∀ ω,
      IsJointMLEFeasible F C (X n p ω) (Fh n p ω) (W0 n p ω) (G0 n p ω))
    (hlik : ∀ n p, N₀ ≤ n → N₀ ≤ p → ∀ ω,
      (∀ i j, trueNaturalParam (X n p) (W n p) (B n p) (Γ n p) (D n p) ω i j ∈ boundedDomain F C) →
        negLogLik F (Matrix.of (Y n p ω))
            (naturalParamMatrix (X n p ω) (Fh n p ω) (W0 n p ω) (G0 n p ω)) ≤
          negLogLik F (Matrix.of (Y n p ω))
            (trueNaturalParam (X n p) (W n p) (B n p) (Γ n p) (D n p) ω))
    (hsvd : ∀ n p, N₀ ≤ n → N₀ ≤ p → ∀ ω,
      IsCondensedSVD (W0 n p ω * (G0 n p ω)ᵀ) (U n p ω) (σ n p ω) (V n p ω)) :
    ∀ ε > 0, ∃ (K : ℝ) (N : ℕ), ∀ n p, N ≤ n → N ≤ p →
      (μ n p).real {ω | K * √(1 / (min n p : ℕ)) <
        ‖hatMatrix (latentCoefEstimate (V n p ω) (σ n p ω)) - hatMatrix (Γ n p)‖} ≤ ε

end WantedExt.Biology.Omics.ConfoundedGLMErrorBoundsWanted
