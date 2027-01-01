/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Conservation for weak transport balances with exchange

A flux between two compartments is tested on their common interface. Its two contributions have
opposite signs. Spatially constant tests therefore recover a first integral even when neither
compartment separately has constant mass.
-/

@[expose] public section

namespace BulkSurfaceTransport

open MeasureTheory Set

/-- On a time set `I`, two real densities `v,u` measured by `μ,σ` satisfy the weak transport
balances with currents `J,K` and interface influx `r` into the second compartment if, for each
`C¹` real spatial test `φ` and each `t ∈ I`, all five integrands below are integrable and the
within-`I` derivatives of the tested masses are respectively `∫ Dφ(J) dμ − ∫ φr dσ` and
`∫ Dφ(K) dσ + ∫ φr dσ`. Tests are functions on the common ambient real normed space, and can
be chosen independently for the two identities.

Sources: Derived from the weak flux balances in Dirks et al., arXiv:1912.08627v1, §§2.1–2.2,
(3)–(5); formulated here for general measures on one space. -/
def IsWeakExchangeBalance {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    (μ σ : Measure E) (I : Set ℝ) (v u : ℝ → E → ℝ)
    (J K : ℝ → E → E) (r : ℝ → E → ℝ) : Prop :=
  ∀ (φ : E → ℝ), ContDiff ℝ 1 φ → ∀ t ∈ I,
    Integrable (fun x => v t x * φ x) μ ∧ Integrable (fun x => u t x * φ x) σ ∧
    Integrable (fun x => fderiv ℝ φ x (J t x)) μ ∧ Integrable (fun x => fderiv ℝ φ x (K t x)) σ ∧
    Integrable (fun x => r t x * φ x) σ ∧
    HasDerivWithinAt (fun s => ∫ x, v s x * φ x ∂μ)
      ((∫ x, fderiv ℝ φ x (J t x) ∂μ) - ∫ x, r t x * φ x ∂σ) I t ∧
    HasDerivWithinAt (fun s => ∫ x, u s x * φ x ∂σ)
      ((∫ x, fderiv ℝ φ x (K t x) ∂σ) + ∫ x, r t x * φ x ∂σ) I t

/-- For two measures on a real normed space and any weak exchange balance of densities `v,u`,
currents `J,K` and rate `r` on `I`, the sum of the two masses has derivative zero within `I`
at every `t ∈ I`. Neither current needs to vanish pointwise.

Sources: Dirks et al., arXiv:1912.08627v1, §2.2, total molecule number;
generalization derived here. -/
theorem IsWeakExchangeBalance.mass_hasDerivWithinAt_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    {μ σ : Measure E} {I : Set ℝ}
    {v u : ℝ → E → ℝ} {J K : ℝ → E → E} {r : ℝ → E → ℝ}
    (h : IsWeakExchangeBalance μ σ I v u J K r) {t : ℝ} (ht : t ∈ I) :
    HasDerivWithinAt (fun s => (∫ x, v s x ∂μ) + ∫ x, u s x ∂σ) 0 I t := by
  obtain ⟨_, _, _, _, _, hv, hu⟩ := h (fun _ => 1) contDiff_const t ht
  simpa using hv.fun_add hu

/-- For two measures on a real normed space, a weak exchange balance of densities `v,u`,
currents `J,K` and rate `r` on a convex time set `I` has the same total mass at any `s,t ∈ I`.
This includes the endpoints of a closed time interval.

Sources: Dirks et al., arXiv:1912.08627v1, §2.2, total molecule number;
generalization derived here. -/
theorem IsWeakExchangeBalance.mass_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    {μ σ : Measure E} {I : Set ℝ} {v u : ℝ → E → ℝ}
    {J K : ℝ → E → E} {r : ℝ → E → ℝ} (h : IsWeakExchangeBalance μ σ I v u J K r)
    (hI : Convex ℝ I) {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) :
    (∫ x, v t x ∂μ) + ∫ x, u t x ∂σ = (∫ x, v s x ∂μ) + ∫ x, u s x ∂σ := by
  have hz := hI.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x hx => h.mass_hasDerivWithinAt_zero hx) (C := 0) (by simp) hs ht
  simpa [sub_eq_zero] using hz

end BulkSurfaceTransport
