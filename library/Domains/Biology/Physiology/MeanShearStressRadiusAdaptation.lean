/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Analysis.Normed.Group.Constructions

/-!
# Mean-shear-stress radius adaptation in a parallel two-vessel loop

Qi et al. (2024) compare their peak-shear-stress model with the mean-shear-stress (MSS) rule
`dr_i/dt = C (τ_i - τ̄) (r_i - r_min)` (their Eq. 5), where `τ_i = ΔP_i r_i / (2 L)` is the mean
wall shear stress of vessel `i` (their Eq. 4). For two parallel unit-length vessels carrying a
constant total inflow `Q`, the common pressure drop is `Q / (κ(r₁) + κ(r₂))`, so
`τ_i = Q r_i / (2 (κ(r₁) + κ(r₂)))`.

This file constructs `meanShearStressRadiusAdaptation`, the model `Model` with exactly these
shear stresses, this radius-adaptation vector field, the admissible solutions (radii at least
`r_min` that are integral curves of the field) and the symmetric equilibria. Every field of
`Model` is fixed by its defining equation, so the construction gives each field its stated value
and proves the equations by `rfl`. The hypotheses of `meanShearStressRadiusAdaptation` are part of
its statement; the construction does not need them, so they are named with a leading underscore.

## References

* Y. Qi et al., *Hemodynamic regulation allows stable growth of microvascular networks*,
  Proceedings of the National Academy of Sciences 121(9) (2024), e2310993121,
  doi:10.1073/pnas.2310993121, Materials and Methods, Eqs. 4–5, and Results, the parallel
  two-vessel network.
-/

@[expose] public section

namespace WantedExt.Biology.MeanShearStressRadiusAdaptationWanted

/-- **Mean-shear-stress adaptation model for two parallel vessels.** For real parameters
$r_{\min}$, $Q$, $C$, $\bar\tau$ and a conductance–radius function $\kappa$, a model of two
unit-length vessels $i = 1, 2$ between the same two nodes, with radii $r = (r_1, r_2)$, fixes:

- the mean wall shear stress $\tau_i(r) = Q r_i / \bigl(2(\kappa(r_1) + \kappa(r_2))\bigr)$;
- the radius-adaptation vector field $C\,(\tau_i(r) - \bar\tau)(r_i - r_{\min})$;
- the admissible solutions on a set $s$ of times: radii with $r_i(t) \ge r_{\min}$ for $t \in s$
  whose derivative within $s$ equals the vector field;
- the symmetric equilibria: radii $r^* > r_{\min}$ with $\tau_1 = \tau_2 = \bar\tau$ at
  $r_1 = r_2 = r^*$.

The structure accepts arbitrary real parameters and any function $\kappa$, and any set of
times, though solutions are usually taken on an interval; the hypotheses $r_{\min} > 0$,
$\kappa > 0$ on positive radii, $Q > 0$ and $C \ne 0$ belong to
`meanShearStressRadiusAdaptation`. Qi et al. (2024, Materials and Methods, Eqs. 4–5, and
Results) state the model for the parallel network of two unit-length vessels with constant
inflow $Q$, one common target $\bar\tau$, and $r_{\min} = R/2$, where $R$ is the volumetric
radius of an undeformed red blood cell. -/
structure Model (rMin Q C target : ℝ) (κ : ℝ → ℝ) where
  /-- Mean wall shear stress of each vessel at a radius configuration. -/
  shearStress : (Fin 2 → ℝ) → Fin 2 → ℝ
  shearStress_eq : ∀ (r : Fin 2 → ℝ) (i : Fin 2),
    shearStress r i = Q * r i / (2 * (κ (r 0) + κ (r 1)))
  /-- The autonomous radius-adaptation vector field. -/
  field : (Fin 2 → ℝ) → Fin 2 → ℝ
  field_eq : ∀ (r : Fin 2 → ℝ) (i : Fin 2),
    field r i = C * (shearStress r i - target) * (r i - rMin)
  /-- Admissible solutions on a specified time domain. -/
  IsSolution : (ℝ → Fin 2 → ℝ) → Set ℝ → Prop
  isSolution_iff : ∀ (r : ℝ → Fin 2 → ℝ) (s : Set ℝ),
    IsSolution r s ↔ (∀ t ∈ s, ∀ i, rMin ≤ r t i) ∧
      IsIntegralCurveOn r (fun _ => field) s
  /-- Common interior radii at which both vessels attain the target shear stress. -/
  IsSymmetricEquilibrium : ℝ → Prop
  isSymmetricEquilibrium_iff : ∀ rStar : ℝ,
    IsSymmetricEquilibrium rStar ↔ rMin < rStar ∧
      ∀ i : Fin 2, shearStress (fun _ => rStar) i = target

/-- **Mean-shear-stress radius adaptation in a parallel two-vessel loop.**
For two unit-length vessels between the same two nodes, fix a positive minimum radius,
a common conductance–radius function positive on positive radii, a positive constant total
inflow, a nonzero constant adaptation rate, and one common target mean shear stress.
The requested model has shear stress `Q rᵢ / (2 (κ(r₁) + κ(r₂)))`, admissible solutions
`rᵢ ≥ rMin` of `rᵢ' = C (τᵢ - target) (rᵢ - rMin)`, and symmetric equilibria given by
`r₁ = r₂ = rStar > rMin` with both shear stresses equal to `target`.
The restriction `C ≠ 0` belongs to this definition's convention; the source does not
impose it. The target has no positivity restriction, and no regularity of `κ` is assumed.

The construction uses none of the hypotheses `_hrMin`, `_hκ`, `_hQ` and `_hC`: each field of
`Model` is fixed by its defining equation, which holds for all parameters, so they are named
with a leading underscore.

Source: Y. Qi et al., "Hemodynamic regulation allows stable growth of microvascular networks",
*Proceedings of the National Academy of Sciences* 121(9) (2024), e2310993121,
Materials and Methods, Eqs. 4–5, and Results, the parallel two-vessel network;
https://doi.org/10.1073/pnas.2310993121;
https://pmc.ncbi.nlm.nih.gov/articles/PMC10907248/. -/
noncomputable def meanShearStressRadiusAdaptation (rMin Q C target : ℝ) (κ : ℝ → ℝ)
    (_hrMin : 0 < rMin) (_hκ : ∀ r : ℝ, 0 < r → 0 < κ r)
    (_hQ : 0 < Q) (_hC : C ≠ 0) : Model rMin Q C target κ where
  shearStress r i := Q * r i / (2 * (κ (r 0) + κ (r 1)))
  shearStress_eq _ _ := rfl
  field r i := C * (Q * r i / (2 * (κ (r 0) + κ (r 1))) - target) * (r i - rMin)
  field_eq _ _ := rfl
  IsSolution r s := (∀ t ∈ s, ∀ i, rMin ≤ r t i) ∧
    IsIntegralCurveOn r
      (fun _ x i => C * (Q * x i / (2 * (κ (x 0) + κ (x 1))) - target) * (x i - rMin)) s
  isSolution_iff _ _ := Iff.rfl
  IsSymmetricEquilibrium rStar := rMin < rStar ∧
    ∀ _ : Fin 2, Q * rStar / (2 * (κ rStar + κ rStar)) = target
  isSymmetricEquilibrium_iff _ := Iff.rfl

end WantedExt.Biology.MeanShearStressRadiusAdaptationWanted
