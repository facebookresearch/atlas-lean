/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.AwarenessSISThreshold
public import Domains.Biology.Epidemiology.NextGenerationMatrix
public import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Within-host HIV and SARS-CoV-2 coinfection under HAART

The state records target cells, the two singly infected cell populations, the two free viral
populations and coinfected cells, in that order. New infections count cells, not free virions.
-/

namespace WantedExt.Biology.Epidemiology.HIVSARSCoV2CoinfectionWanted

open Filter Set Topology
open MathlibExt.Biology.Epidemiology.NextGenerationMatrix
open WantedExt.Biology.Epidemiology.AwarenessSISThresholdWanted

/-- The six equations in coordinates `(T, I_H, I_S, V_H, V_S, C)`, with effective infection
rates `βH, βS` and effective burst sizes `nH, nS`. -/
private noncomputable def field (Λ μ βH βS nH nS σH σS : ℝ) (x : Fin 6 → ℝ) : Fin 6 → ℝ :=
  ![Λ - βH * x 0 * x 3 - βS * x 0 * x 4 - μ * x 0,
    βH * x 0 * x 3 - βS * x 1 * x 4 - μ * x 1,
    βS * x 0 * x 4 - βH * x 2 * x 3 - μ * x 2,
    nH * μ * x 1 - σH * x 3,
    nS * μ * x 2 - σS * x 4,
    βH * x 2 * x 3 + βS * x 1 * x 4 - μ * x 5]

/-- Next-generation spectral radius for one virus in infected coordinates `(I, V)` at
`T = Λ / μ`. The effective infection rate is `β`, and the effective burst size is `n`. -/
private noncomputable def singleR (Λ μ β n σ : ℝ) : ℝ :=
  R0 !![0, β * (Λ / μ); 0, 0] !![μ, 0; -(n * μ), σ]

/-- Single-virus dynamics in `(T, I, V)`. The transcritical bifurcation is a transverse
intersection of the two local equilibrium branches as the effective infection rate varies,
with the stable physical branch changing from disease-free to endemic. -/
private def SingleThreshold (Λ μ β n σ : ℝ) : Prop :=
  let f := fun (b : ℝ) (x : Fin 3 → ℝ) =>
    ![Λ - b * x 0 * x 2 - μ * x 0, b * x 0 * x 2 - μ * x 1, n * μ * x 1 - σ * x 2]
  let d := ![Λ / μ, 0, 0]
  let e := fun b : ℝ =>
    let T := σ / (b * n)
    let I := Λ / μ - T
    ![T, I, n * μ * I / σ]
  let critical := μ * σ / (n * Λ)
  let R := singleR Λ μ β n σ
  f β d = 0 ∧ f β (e β) = 0 ∧
    (R < 1 → LyapunovStable (f β) (Ici 0) d ∧ e β 1 < 0) ∧
    (1 < R → Unstable (f β) (Ici 0) d ∧ (∀ i, 0 < e β i) ∧
      LocallyAsymptoticallyStable (f β) (Ici 0) (e β)) ∧
    singleR Λ μ critical n σ = 1 ∧ e critical = d ∧
    (∃ v : Fin 3 → ℝ, 0 < v 1 ∧ HasDerivAt e v critical) ∧
    ∀ᶠ z : ℝ × (Fin 3 → ℝ) in 𝓝 (critical, d), f z.1 z.2 = 0 ↔ z.2 = d ∨ z.2 = e z.1

/-- **Reproduction numbers and stability under HAART.** The claim attributed to Maurício de
Carvalho is as follows. Let the target-cell supply `Λ`, cell loss rate `μ`, infection rates
`k₁, k₂`, burst sizes `nH, nS` and clearance rates `σH, σS` be positive. For inhibitor efficacies
`εRT, εP` in `[0, 1)`, use `k₁ (1 - εRT)` and `nH (1 - εP)` for HIV and `k₂` and `nS` for
SARS-CoV-2. Forward solutions from nonnegative data stay nonnegative and bounded.

At the disease-free equilibrium `(Λ / μ, 0, 0, 0, 0, 0)`, let `F` and `V` be the linearizations
of new cell infections and net outward transfers in coordinates `(I_H, I_S, V_H, V_S, C)`.
The next-generation spectral radius is the maximum of the single-virus radii
`k₁ nH (1 - εRT) (1 - εP) Λ / (μ σH)` and `k₂ nS Λ / (μ σS)`. The equilibrium is locally
asymptotically stable below one and unstable above one, relative to nonnegative states.

For either virus with effective rate `b`, burst size `n` and clearance rate `σ`, the
single-virus disease-free equilibrium is stable below one. The other equilibrium has
`T = σ / (b n)`, `I = Λ / μ - T` and `V = n μ I / σ`. It crosses the disease-free branch
transversely at `b = μ σ / (n Λ)`, where the single-virus radius is one, with positive
derivative of `I` with respect to `b`. These are the only branches locally. The endemic
branch has negative infected-cell coordinate below one and is positive and locally
asymptotically stable above one, where the disease-free equilibrium is unstable. Therapy
scales the untreated HIV radius by `(1 - εRT) (1 - εP)` and can bring it below one (the
clearance threshold), leaving the SARS-CoV-2 radius unchanged.

Source: [J. P. S. Maurício de Carvalho, *Qualitative analysis of HAART effects on HIV and
SARS-CoV-2 coinfection model* (pp. 495–516, model equations, boundedness theorem,
submodel and full-model reproduction numbers and
bifurcation theorem) (not read; unverified)][mauriciodecarvalho2025haart]. -/
theorem_wanted reproductionNumber_and_stability (Λ μ k₁ k₂ nH nS σH σS εRT εP : ℝ)
    (hΛ : 0 < Λ) (hμ : 0 < μ) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (hnH : 0 < nH) (hnS : 0 < nS) (hσH : 0 < σH) (hσS : 0 < σS)
    (hRT : εRT ∈ Ico 0 1) (hP : εP ∈ Ico 0 1) :
    let β := k₁ * (1 - εRT)
    let n := nH * (1 - εP)
    let f := field Λ μ β k₂ n nS σH σS
    let T := Λ / μ
    let d := ![T, 0, 0, 0, 0, 0]
    let F := !![0, 0, β * T, 0, 0;
                0, 0, 0, k₂ * T, 0;
                0, 0, 0, 0, 0;
                0, 0, 0, 0, 0;
                0, 0, 0, 0, 0]
    let V := !![μ, 0, 0, 0, 0;
                0, μ, 0, 0, 0;
                -(n * μ), 0, σH, 0, 0;
                0, -(nS * μ), 0, σS, 0;
                0, 0, 0, 0, μ]
    let RH := singleR Λ μ β n σH
    let RS := singleR Λ μ k₂ nS σS
    (∀ x : ℝ → Fin 6 → ℝ, IsIntegralCurveOn x (fun _ => f) (Ici 0) → 0 ≤ x 0 →
      (∀ t ≥ 0, 0 ≤ x t) ∧ Bornology.IsBounded (x '' Ici 0)) ∧
    RH = k₁ * nH * (1 - εRT) * (1 - εP) * Λ / (μ * σH) ∧
    RS = k₂ * nS * Λ / (μ * σS) ∧ R0 F V = max RH RS ∧
    f d = 0 ∧ (R0 F V < 1 → LocallyAsymptoticallyStable f (Ici 0) d) ∧
    (1 < R0 F V → Unstable f (Ici 0) d) ∧
    SingleThreshold Λ μ β n σH ∧ SingleThreshold Λ μ k₂ nS σS ∧
    RH = (1 - εRT) * (1 - εP) * singleR Λ μ k₁ nH σH ∧
    ∃ a ∈ Ico (0 : ℝ) 1, ∃ b ∈ Ico (0 : ℝ) 1,
      singleR Λ μ (k₁ * (1 - a)) (nH * (1 - b)) σH < 1

end WantedExt.Biology.Epidemiology.HIVSARSCoV2CoinfectionWanted
