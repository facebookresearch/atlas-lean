/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.DualFearSIPHopf
import Mathlib.Tactic.NormNum

/-!
# Tests for the Hopf bifurcation of the dual-fear SIP model

`hopf_bifurcation` applied with each choice of the fear level varied: `k₁`, through
`κ k = (k, k₂)`, and `k₂`, through `κ k = (k₁, k)`; and its conclusion for a fixed `ε`.
-/

open Filter Topology Matrix Domains.Biology.Ecology.DualFearSIP

namespace DomainsTest.Biology.Ecology.DualFearSIPHopf

open WantedExt.Biology.Ecology.DualFearSIPWanted

-- Varying the fear level `k₁` that reduces reproduction.
example (p : Params) (kH : ℝ) (hk : 0 < kH) (e : ℝ → Fin 3 → ℝ)
    (he : ∀ᶠ k in 𝓝 kH, p.fieldAt k p.k₂ (e k) = 0) (hec : ContinuousAt e kH)
    (hpos : ∀ i, 0 < e kH i) (hΨ₁ : 0 < (p.jacobianAt kH p.k₂ (e kH)).charpoly.coeff 2)
    (hΨ₃ : 0 < (p.jacobianAt kH p.k₂ (e kH)).charpoly.coeff 0)
    (hΨ : (p.jacobianAt kH p.k₂ (e kH)).charpoly.coeff 2 *
        (p.jacobianAt kH p.k₂ (e kH)).charpoly.coeff 1 =
      (p.jacobianAt kH p.k₂ (e kH)).charpoly.coeff 0) (c : ℝ) (hc : c ≠ 0)
    (htrans : HasDerivAt (fun k => (p.jacobianAt k p.k₂ (e k)).charpoly.coeff 2 *
        (p.jacobianAt k p.k₂ (e k)).charpoly.coeff 1 -
        (p.jacobianAt k p.k₂ (e k)).charpoly.coeff 0) c kH) :
    ∃ k T : ℝ, ∃ γ : ℝ → Fin 3 → ℝ, |k - kH| < 1 / 2 ∧ 0 < T ∧
      (∀ t, HasDerivAt γ (p.fieldAt k p.k₂ (γ t)) t) ∧ (∀ t, γ (t + T) = γ t) ∧
      (∃ t, γ t ≠ γ 0) ∧ ∀ t, dist (γ t) (e kH) < 1 / 2 :=
  hopf_bifurcation p (fun k => (k, p.k₂)) (Or.inl rfl) kH hk e he hec hpos hΨ₁ hΨ₃ hΨ c hc
    htrans (1 / 2) (by norm_num)

-- Varying the fear level `k₂` that reduces transmission.
example (p : Params) (kH : ℝ) (hk : 0 < kH) (e : ℝ → Fin 3 → ℝ)
    (he : ∀ᶠ k in 𝓝 kH, p.fieldAt p.k₁ k (e k) = 0) (hec : ContinuousAt e kH)
    (hpos : ∀ i, 0 < e kH i) (hΨ₁ : 0 < (p.jacobianAt p.k₁ kH (e kH)).charpoly.coeff 2)
    (hΨ₃ : 0 < (p.jacobianAt p.k₁ kH (e kH)).charpoly.coeff 0)
    (hΨ : (p.jacobianAt p.k₁ kH (e kH)).charpoly.coeff 2 *
        (p.jacobianAt p.k₁ kH (e kH)).charpoly.coeff 1 =
      (p.jacobianAt p.k₁ kH (e kH)).charpoly.coeff 0) (c : ℝ) (hc : c ≠ 0)
    (htrans : HasDerivAt (fun k => (p.jacobianAt p.k₁ k (e k)).charpoly.coeff 2 *
        (p.jacobianAt p.k₁ k (e k)).charpoly.coeff 1 -
        (p.jacobianAt p.k₁ k (e k)).charpoly.coeff 0) c kH) :
    ∀ ε > 0, ∃ k T : ℝ, ∃ γ : ℝ → Fin 3 → ℝ, |k - kH| < ε ∧ 0 < T ∧
      (∀ t, HasDerivAt γ (p.fieldAt p.k₁ k (γ t)) t) ∧ (∀ t, γ (t + T) = γ t) ∧
      (∃ t, γ t ≠ γ 0) ∧ ∀ t, dist (γ t) (e kH) < ε :=
  hopf_bifurcation p (fun k => (p.k₁, k)) (Or.inr rfl) kH hk e he hec hpos hΨ₁ hΨ₃ hΨ c hc
    htrans

end DomainsTest.Biology.Ecology.DualFearSIPHopf
