/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Dynamics.MichaelisMenten

/-!
# Eigenvalue-ratio criterion for Michaelis–Menten kinetics
-/

@[expose] public section

namespace WantedExt.Biology.EigenvalueRatioWanted

open MathlibExt.Biology.Dynamics.MichaelisMenten

/-- **Local anti-quasi-steady-state criterion.** For the irreversible Michaelis–Menten
mechanism, the sum and product hypotheses specify the characteristic polynomial
`τ² + (kb + k₂ + k₁ * e₀) * τ + k₁ * k₂ * e₀` with roots `-λ₁` and `-λ₂`.
For `k₁, k₂, e₀ > 0`, `kb ≥ 0` and `0 < δ ≤ 1`, comparing the ratio `λ₁ / λ₂` of the
ordered positive eigenvalue magnitudes with `δ` is
equivalent to the explicit rate-constant inequality, in both directions. The magnitudes
coincide exactly when `k₁ * e₀ = k₂` and `kb = 0`; the backward rate is allowed to vanish.
The final identity expresses `K * e₀ / (K_M + e₀)²`, with `K = k₂ / k₁`, using the
eigenvalue ratio and the existing Michaelis constant.

Source: J. Eilertsen, S. Schnell and S. Walcher, "On the anti-quasi-steady-state conditions
of enzyme kinetics", Mathematical Biosciences 350 (2022), 108870; arXiv:2112.04098,
Section 3, Lemma 1, Proposition 1 and Remark 2.
https://doi.org/10.1016/j.mbs.2022.108870; https://doi.org/10.48550/arXiv.2112.04098. -/
public theorem_wanted eigenvalue_ratio_criterion (k₁ kb k₂ e₀ lam₁ lam₂ δ : ℝ)
    (hk₁ : 0 < k₁) (hkb : 0 ≤ kb) (hk₂ : 0 < k₂) (he₀ : 0 < e₀)
    (hpos : 0 < lam₁) (horder : lam₁ ≤ lam₂)
    (hsum : lam₁ + lam₂ = kb + k₂ + k₁ * e₀)
    (hprod : lam₁ * lam₂ = k₁ * k₂ * e₀) (hδ : 0 < δ) (hδ_one : δ ≤ 1) :
    (δ ≤ lam₁ / lam₂ ↔
      δ / (1 + δ ^ 2) * ((kb + k₂ + k₁ * e₀) ^ 2 - 2 * k₁ * k₂ * e₀) ≤
        k₁ * k₂ * e₀) ∧
    (lam₁ / lam₂ ≤ δ ↔
      k₁ * k₂ * e₀ ≤
        δ / (1 + δ ^ 2) * ((kb + k₂ + k₁ * e₀) ^ 2 - 2 * k₁ * k₂ * e₀)) ∧
    (lam₁ = lam₂ ↔ k₁ * e₀ = k₂ ∧ kb = 0) ∧
    (k₂ / k₁) * e₀ / (michaelisConstant k₁ kb k₂ + e₀) ^ 2 =
      (lam₁ / lam₂) / (1 + lam₁ / lam₂) ^ 2

end WantedExt.Biology.EigenvalueRatioWanted
