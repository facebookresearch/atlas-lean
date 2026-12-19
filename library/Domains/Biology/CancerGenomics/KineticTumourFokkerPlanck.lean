/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.KineticTumourGrowth

/-!
# Fokker–Planck equilibria of kinetic tumour growth models with clinical uncertainty

The results of Medaglia et al. on the Fokker–Planck limit of their kinetic tumour growth model,
stated together from the model of `Domains.Biology.CancerGenomics.KineticTumourGrowth`:

* **quasi-invariant limit:** in the time scale `τ = ε t`, the weak form of the kinetic equation
  converges as `ε → 0⁺` to that of the Fokker–Planck equation
  `∂_τ f = ∂_x [-Φ_δ(x / x_L) x f + (σ² / 2) ∂_x (x² f)]`, when `⟨|η_ε|³⟩ = o(ε)`;
* **Gompertz equilibrium (`δ = 0`):** the unique no-flux equilibrium is lognormal, with every
  moment finite;
* **von Bertalanffy equilibria (`δ < 0`):** the unique no-flux equilibrium is an Amoroso
  (generalized inverse gamma) law with shape `k`; its moments of order at least `k` are infinite,
  and it decays like `x ^ -(k + 1)`;
* **Gompertz limit:** the Amoroso equilibria tend to the lognormal one as `δ → 0⁻`;
* **stochastic Galerkin stability:** the Galerkin system satisfies
  `‖f̂(τ)‖² ≤ e^((M + 1) C_A τ) ‖f̂(0)‖²`.

The clinical parameters `z` enter only through `μ`, `σ`, `x_L` (and `δ`), so the statement
holds for each fixed `z`.

## Main results

* `fokkerPlanck_equilibria`.

## References

* A. Medaglia, G. Colelli, L. Farina, A. Bacila, P. Bini, E. Marchioni, S. Figini,
  A. Pichiecchio, M. Zanella, "Uncertainty quantification and control of kinetic models of
  tumour growth under clinical uncertainties", International Journal of Non-Linear Mechanics
  141 (2022), 103933, <https://doi.org/10.1016/j.ijnonlinmec.2022.103933>; preprint
  arXiv:2110.05814, Sections 2.2 and 5.1.
-/

@[expose] public section

namespace Domains.Biology.CancerGenomics.KineticTumourFokkerPlanck

open Real Filter Topology Set MeasureTheory
open Domains.Biology.CancerGenomics.KineticTumourGrowth

/-- **Fokker–Planck equilibria of kinetic tumour growth models with clinical uncertainty.** Let
`μ > 0`, `σ ≠ 0` and `x_L > 0`, write `γ = σ² / μ`, and let
`Φ_δ(y) = (μ / (2 δ)) (1 - y ^ δ)` for `δ ≠ 0` and `Φ_0(y) = -(μ / 2) log y` (`transition`).

1. **Quasi-invariant limit.** Let `φ` be differentiable with differentiable `φ'`, `|φ'| ≤ M₁`,
   `|φ''| ≤ M₂` and `K`-Lipschitz `φ''`. Let `ν_ε` be a probability law of the noise `η` for
   every real `ε`, and for every transition size `ε > 0` let `ν_ε` have `∫ |η|³ dν_ε < ∞`,
   mean `0` and variance `ε σ²`; assume `(∫ |η|³ dν_ε) / ε → 0` as `ε → 0⁺`. For every
   `ε > 0` let the transition function `Φε(ε, ·)` be measurable with
   `|Φε(ε, x / x_L)| ≤ ε g(x)` for `x > 0`, let `Φε(ε, x / x_L) / ε → Φ_δ(x / x_L)` as
   `ε → 0⁺` for every `x > 0`, and let `f` be measurable, `f ≥ 0` on `(0, ∞)`, with
   `(x g(x) + x² g(x)² + x³ g(x)³ + x² + x³) f(x)` integrable on `(0, ∞)`. Then
   `(1 / ε) ∫_{(0, ∞)} ⟨φ(x') - φ(x)⟩ f(x) dx → ∫_{(0, ∞)} (L φ)(x) f(x) dx` as `ε → 0⁺`, where
   `x' = x + Φε(ε, x / x_L) x + x η` (`collisionIncrement`) and
   `(L φ)(x) = Φ_δ(x / x_L) x φ'(x) + (σ² / 2) x² φ''(x)` (`fokkerPlanckGenerator`): the weak
   kinetic equation converges to the weak form of
   `∂_τ f = ∂_x [-Φ_δ(x / x_L) x f + (σ² / 2) ∂_x (x² f)]`.
2. **Gompertz equilibrium (`δ = 0`).** The lognormal density
   `f^∞(x) = exp(-(log x - k)² / (2 γ)) / (√(2 π γ) x)`, `k = log x_L - γ`
   (`lognormalEquilibrium`), is a stationary probability density of the Fokker–Planck equation
   with no flux at `0` (`IsNoFluxEquilibrium`), every such density equals it on `(0, ∞)`, and
   every power moment `∫_{(0, ∞)} x ^ n f^∞(x) dx` is finite (thin tails).
3. **von Bertalanffy equilibria (`δ < 0`).** The Amoroso density
   `f^∞(x) = (|δ| / Γ(k / |δ|)) θ ^ k / x ^ (k + 1) exp(-(θ / x) ^ |δ|)`, with
   `k = 1 / (γ |δ|) + 1` and `θ = x_L (1 / (γ δ²)) ^ (1 / |δ|)` (`amorosoEquilibrium`,
   `amorosoShape`, `amorosoScale`), is a no-flux equilibrium, every no-flux equilibrium equals
   it on `(0, ∞)`, `x ↦ x ^ n f^∞(x)` is integrable on `(0, ∞)` exactly when `n < k`, and
   `x ^ (k + 1) f^∞(x) → (|δ| / Γ(k / |δ|)) θ ^ k` as `x → ∞` (fat, polynomially decaying
   tails).
4. **Gompertz limit.** For every `x > 0` the Amoroso equilibrium at `x` tends to the lognormal
   equilibrium at `x` as `δ → 0⁻`.
5. **Stochastic Galerkin stability.** Let `f̂_k(τ, x)`, `k = 0, …, M`, solve
   `∂_τ f̂_k = ∂_x [∑_h A_kh(x) f̂_h + D(x) ∂_x f̂_k]` for `τ, x > 0`. Assume the symmetry
   `A_kh(x) = A_hk(x)` for all `x`; that each `A_kh` is differentiable at every `x > 0` with
   `|∂_x A_kh(x)| ≤ C_A`; and `D ≥ 0` on `(0, ∞)`. Assume, for every `τ > 0`: `f̂_k(τ, ·)` and
   the flux `∑_h A_kh f̂_h + D ∂_x f̂_k` are differentiable at every `x > 0`; the energy
   `‖f̂(τ)‖²` (`galerkinEnergy`) has derivative `∑_k ∫_{(0, ∞)} 2 f̂_k ∂_τ f̂_k dx` at `τ`;
   `f̂_k²`, `f̂_k ∂_τ f̂_k`, `∂_x f̂_k A_kh f̂_h` and `D (∂_x f̂_k)²` are integrable on `(0, ∞)`;
   and `f̂_k` times the flux and `A_kh f̂_k f̂_h` tend to `0` as `x → 0⁺` and as `x → ∞`.
   Assume also that `‖f̂(τ)‖²` is continuous at `τ = 0` from the right. Then
   `‖f̂(τ)‖² ≤ e^((M + 1) C_A τ) ‖f̂(0)‖²` for every `τ ≥ 0`.

Source: A. Medaglia et al., arXiv:2110.05814, Section 2.2, equations (8) to (13) and the
lognormal and Amoroso densities after equation (13), and Section 5.1, equations (29) and (30)
and Theorem 5.1. -/
theorem fokkerPlanck_equilibria {μ σ xL : ℝ} (hμ : 0 < μ) (hσ : σ ≠ 0) (hxL : 0 < xL) :
    (∀ (δ M₁ M₂ : ℝ) (Φε : ℝ → ℝ → ℝ) (ν : ℝ → Measure ℝ) [∀ ε, IsProbabilityMeasure (ν ε)]
        (φ f g : ℝ → ℝ) (K : NNReal),
        Differentiable ℝ φ → Differentiable ℝ (deriv φ) → LipschitzWith K (deriv (deriv φ)) →
        (∀ x, |deriv φ x| ≤ M₁) → (∀ x, |deriv (deriv φ) x| ≤ M₂) →
        (∀ ε, 0 < ε → Integrable (fun η => |η| ^ 3) (ν ε)) →
        (∀ ε, 0 < ε → ∫ η, η ∂(ν ε) = 0) →
        (∀ ε, 0 < ε → ∫ η, η ^ 2 ∂(ν ε) = ε * σ ^ 2) →
        Tendsto (fun ε => (∫ η, |η| ^ 3 ∂(ν ε)) / ε) (𝓝[>] 0) (𝓝 0) →
        (∀ x, 0 < x →
          Tendsto (fun ε => Φε ε (x / xL) / ε) (𝓝[>] 0) (𝓝 (transition μ δ (x / xL)))) →
        (∀ ε, 0 < ε → Measurable (Φε ε)) →
        (∀ ε, 0 < ε → ∀ x, 0 < x → |Φε ε (x / xL)| ≤ ε * g x) →
        Measurable f → (∀ x, 0 < x → 0 ≤ f x) →
        IntegrableOn
          (fun x => (x * g x + x ^ 2 * g x ^ 2 + x ^ 3 * g x ^ 3 + x ^ 2 + x ^ 3) * f x)
          (Ioi 0) →
        Tendsto (fun ε => ∫ x in Ioi 0, collisionIncrement (Φε ε) (ν ε) xL φ x / ε * f x)
          (𝓝[>] 0) (𝓝 (∫ x in Ioi 0, fokkerPlanckGenerator μ σ xL δ φ x * f x))) ∧
    (IsNoFluxEquilibrium μ σ xL 0 (lognormalEquilibrium μ σ xL) ∧
      (∀ f, IsNoFluxEquilibrium μ σ xL 0 f → EqOn f (lognormalEquilibrium μ σ xL) (Ioi 0)) ∧
      ∀ n : ℝ, IntegrableOn (fun x => x ^ n * lognormalEquilibrium μ σ xL x) (Ioi 0)) ∧
    (∀ δ, δ < 0 →
      IsNoFluxEquilibrium μ σ xL δ (amorosoEquilibrium μ σ xL δ) ∧
      (∀ f, IsNoFluxEquilibrium μ σ xL δ f → EqOn f (amorosoEquilibrium μ σ xL δ) (Ioi 0)) ∧
      (∀ n : ℝ, IntegrableOn (fun x => x ^ n * amorosoEquilibrium μ σ xL δ x) (Ioi 0) ↔
        n < amorosoShape μ σ δ) ∧
      Tendsto (fun x => x ^ (amorosoShape μ σ δ + 1) * amorosoEquilibrium μ σ xL δ x) atTop
        (𝓝 (|δ| / Gamma (amorosoShape μ σ δ / |δ|) *
          amorosoScale μ σ xL δ ^ amorosoShape μ σ δ))) ∧
    (∀ x, 0 < x → Tendsto (fun δ => amorosoEquilibrium μ σ xL δ x) (𝓝[<] 0)
      (𝓝 (lognormalEquilibrium μ σ xL x))) ∧
    ∀ (M : ℕ) (CA : ℝ) (A A' : Fin (M + 1) → Fin (M + 1) → ℝ → ℝ) (D : ℝ → ℝ)
      (f fx G' : Fin (M + 1) → ℝ → ℝ → ℝ),
      (∀ k h x, A k h x = A h k x) →
      (∀ k h x, 0 < x → HasDerivAt (A k h) (A' k h x) x) →
      (∀ k h x, 0 < x → |A' k h x| ≤ CA) →
      (∀ x, 0 < x → 0 ≤ D x) →
      (∀ k τ x, 0 < τ → 0 < x → HasDerivAt (f k τ) (fx k τ x) x) →
      (∀ k τ x, 0 < τ → 0 < x →
        HasDerivAt (fun y => ∑ h, A k h y * f h τ y + D y * fx k τ y) (G' k τ x) x) →
      (∀ k τ x, 0 < τ → 0 < x → HasDerivAt (fun s => f k s x) (G' k τ x) τ) →
      (∀ τ, 0 < τ → HasDerivAt (galerkinEnergy f)
        (∑ k, ∫ x in Ioi 0, 2 * f k τ x * deriv (fun s => f k s x) τ) τ) →
      ContinuousWithinAt (galerkinEnergy f) (Ici 0) 0 →
      (∀ k τ, 0 < τ → IntegrableOn (fun x => f k τ x ^ 2) (Ioi 0)) →
      (∀ k τ, 0 < τ → IntegrableOn (fun x => f k τ x * G' k τ x) (Ioi 0)) →
      (∀ k h τ, 0 < τ → IntegrableOn (fun x => fx k τ x * (A k h x * f h τ x)) (Ioi 0)) →
      (∀ k τ, 0 < τ → IntegrableOn (fun x => fx k τ x * (D x * fx k τ x)) (Ioi 0)) →
      (∀ k τ, 0 < τ → Tendsto
        (fun x => f k τ x * (∑ h, A k h x * f h τ x + D x * fx k τ x)) (𝓝[>] 0) (𝓝 0)) →
      (∀ k τ, 0 < τ → Tendsto
        (fun x => f k τ x * (∑ h, A k h x * f h τ x + D x * fx k τ x)) atTop (𝓝 0)) →
      (∀ k h τ, 0 < τ → Tendsto (fun x => A k h x * f k τ x * f h τ x) (𝓝[>] 0) (𝓝 0)) →
      (∀ k h τ, 0 < τ → Tendsto (fun x => A k h x * f k τ x * f h τ x) atTop (𝓝 0)) →
      ∀ τ, 0 ≤ τ → galerkinEnergy f τ ≤ exp ((M + 1) * CA * τ) * galerkinEnergy f 0 :=
  ⟨fun _ _ _ _ _ _ _ _ _ _ hφ hφ' hK hM₁ hM₂ h3 hmean hvar hthird hΦ hΦm hΦb hfm hf0 hi =>
      tendsto_integral_collisionIncrement_div hφ hφ' hK hM₁ hM₂ h3 hmean hvar hthird hΦ hΦm hΦb
        hfm hf0 hi,
    ⟨isNoFluxEquilibrium_lognormalEquilibrium hμ hσ hxL,
      fun _ hf => eqOn_lognormalEquilibrium hμ hσ hxL hf,
      fun n => integrableOn_rpow_mul_lognormalEquilibrium xL n hμ hσ⟩,
    fun _ hδ => ⟨isNoFluxEquilibrium_amorosoEquilibrium hμ hσ hxL hδ,
      fun _ hf => eqOn_amorosoEquilibrium hμ hσ hxL hδ hf,
      fun n => integrableOn_rpow_mul_amorosoEquilibrium_iff n hμ hσ hxL hδ,
      tendsto_rpow_mul_amorosoEquilibrium_atTop hδ⟩,
    fun _ hx => tendsto_amorosoEquilibrium_lognormalEquilibrium hμ hσ hxL hx,
    fun _ _ _ _ _ _ _ _ hsymm hA' hCA hD hfx hG' hsys hE hE0 hf2 hfG' hfxA hfxD hb0 hbinf hc0
        hcinf _ hτ =>
      galerkinEnergy_le hsymm hA' hCA hD hfx hG' hsys hE hE0 hf2 hfG' hfxA hfxD hb0 hbinf hc0
        hcinf hτ⟩

end Domains.Biology.CancerGenomics.KineticTumourFokkerPlanck
