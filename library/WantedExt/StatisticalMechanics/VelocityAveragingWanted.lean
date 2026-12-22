/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Data.PNat.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual

/-! # Velocity averaging for the free transport operator -/

open Filter MeasureTheory Set TopologicalSpace
open scoped Distributions ENNReal Topology

namespace KineticTheory

/-- In positive dimension `d` and for `θ > 0`, use Lebesgue measure on the phase slab
`Ω = (0, θ) × ℝᵈ × ℝᵈ` with coordinates `(t, x, v)` and on `S = (0, θ) × ℝᵈ`.
The hypothesis `_hθ` retains the positive time horizon even though the restricted measures
can be formed for any `θ`.

Suppose the complex functions `g n` form a relatively weakly compact sequence in `L¹(Ω)`.
Their distributional derivatives `F n = (∂ₜ + v · ∇ₓ) g n` must be relatively weakly compact
in local `L¹`: on every open set with compact closure inside `Ω`, their restrictions have
weakly compact closure in `L¹`. The derivative is tested by moving the direction `(1, v, 0)`
onto a smooth test function of compact support in `Ω` with a minus sign.

If `ψ n` are uniformly bounded in complex `L∞(Ω)` and tend almost everywhere to `ψ₀`, then
the velocity integrals of `g n * ψ n` have compact closure in the norm of `L¹(S)`. If also
`g n` tends weakly to `g₀` in `L¹(Ω)`, their `L¹(S)` distance to the velocity integral of
`g₀ * ψ₀` tends to zero. The integrals represent functions up to almost-everywhere equality.

Source: [P. Gérard, *Solutions globales du problème de Cauchy pour l'équation de Boltzmann
(d'après R. J. Di Perna et P. L. Lions)* (notation, pp. 261–262; §6.1, Proposition 5 and
Corollary 2, p. 270)][gerard1988boltzmann]. -/
theorem_wanted golse_lions_perthame_sentis_velocity_averaging (d : ℕ+) (θ : ℝ) (_hθ : 0 < θ) :
    let X := Fin d → ℝ
    let Ω : Opens (ℝ × X × X) := ⟨Prod.fst ⁻¹' Ioo 0 θ, isOpen_Ioo.preimage continuous_fst⟩
    let μ := volume.restrict (Ω : Set (ℝ × X × X))
    let ν : Measure (ℝ × X) := volume.restrict (Prod.fst ⁻¹' Ioo 0 θ)
    let avg := fun (f : Lp ℂ 1 μ) (w : ℝ × X × X → ℂ) (y : ℝ × X) =>
      ∫ v : X, f (y.1, y.2, v) * w (y.1, y.2, v)
    ∀ (g : ℕ → Lp ℂ 1 μ) (F : ℕ → ℝ × X × X → ℂ)
      (ψ : ℕ → Lp ℂ ∞ μ) (ψ₀ : ℝ × X × X → ℂ),
    IsCompact (closure (range fun n => toWeakSpace ℂ _ (g n))) →
    (∀ (n : ℕ) (φ : 𝓓(Ω, ℂ)),
      (∫ z, F n z * φ z ∂μ) = -(∫ z, g n z * fderiv ℝ φ z (1, z.2.2, 0) ∂μ)) →
    (∀ U : Set (ℝ × X × X), IsOpen U → IsCompact (closure U) → closure U ⊆ Ω →
      ∃ u : ℕ → Lp ℂ 1 (volume.restrict U),
        (∀ n, ⇑(u n) =ᵐ[volume.restrict U] F n) ∧
        IsCompact (closure (range fun n => toWeakSpace ℂ _ (u n)))) →
    (∃ C : ℝ, ∀ n, ‖ψ n‖ ≤ C) →
    (∀ᵐ z ∂μ, Tendsto (fun n => ψ n z) atTop (𝓝 (ψ₀ z))) →
    ∃ A : ℕ → Lp ℂ 1 ν,
      (∀ n, ⇑(A n) =ᵐ[ν] avg (g n) (ψ n)) ∧
      IsCompact (closure (range A)) ∧
      ∀ g₀ : Lp ℂ 1 μ, Tendsto (fun n => toWeakSpace ℂ _ (g n)) atTop
        (𝓝 (toWeakSpace ℂ _ g₀)) →
        ∃ A₀ : Lp ℂ 1 ν, ⇑A₀ =ᵐ[ν] avg g₀ ψ₀ ∧
          Tendsto (fun n => ‖A n - A₀‖) atTop (𝓝 0)

end KineticTheory
