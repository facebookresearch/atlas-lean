/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Antigen-driven effector-memory T-cell model

The solution predicate of a within-host model coupling pathogen load, antigen-specific effector
T cells and memory T cells during acute infection.
-/

@[expose] public section

namespace WantedExt.Biology.AntigenDrivenEffectorMemoryWanted

/-- The right-hand sides of the antigen-driven effector-memory T-cell equations: pathogen
growth minus effector-mediated killing, `rP * P - kP * E * P`; saturated
antigen-stimulated effector proliferation minus contraction and differentiation,
`rho * (P / (KP + P)) * E - (dE + fM) * E`; and effector-to-memory differentiation
minus memory decay, `fM * E - dM * M`. The arguments are any reals; a quotient by `0`
is `0`. -/
noncomputable def effectorMemoryRates
    (rP kP rho KP dE fM dM : ℝ) (P E M : ℝ) : ℝ × ℝ × ℝ :=
  (rP * P - kP * E * P,
    rho * (P / (KP + P)) * E - (dE + fM) * E,
    fM * E - dM * M)

/-- The solution predicate for the antigen-driven effector-memory T-cell model of acute
pathogen clearance: a three-population within-host ODE system coupling pathogen load `P`,
antigen-specific effector T-cell abundance `E` and memory T-cell abundance `M`. The
pathogen growth rate `rP`, killing rate `kP`, maximal proliferation rate `rho`,
half-saturation constant `KP` and contraction rate `dE` are positive; the
differentiation rate `fM` and memory decay rate `dM` are nonnegative; the initial
effector abundance `E₀` is positive.

`IsSolution P E M` holds exactly when the initial data satisfy `0 < P 0`, `E 0 = E₀`
and `M 0 = 0`, the three populations stay nonnegative on `[0, ∞)`, and they satisfy
the three model ODEs, with right-hand sides `effectorMemoryRates`, at every time
`t ≥ 0`. Each derivative at `0` is taken within `Set.Ici 0`, hence one-sided, so
nothing before the initial time is constrained. This specifies a model without an
existence, uniqueness or positivity-preservation claim.

Sources: R. Antia, V. V. Ganusov and R. Ahmed, "The role of models in understanding
CD8+ T cell memory", Nature Reviews Immunology 5(2) (2005), 101–111,
https://doi.org/10.1038/nri1550; D. Wodarz, Killer Cell Dynamics: Mathematical and
Computational Approaches to Immunology, Springer (2007), Chapter 3,
https://doi.org/10.1007/978-0-387-68733-9. -/
@[nolint unusedArguments defsWithUnderscore]
public def antigen_driven_effector_memory
    (rP kP rho KP dE fM dM E₀ : ℝ)
    (hrP : 0 < rP) (hkP : 0 < kP) (hrho : 0 < rho) (hKP : 0 < KP)
    (hdE : 0 < dE) (hfM : 0 ≤ fM) (hdM : 0 ≤ dM) (hE₀ : 0 < E₀) :
    { IsSolution : (ℝ → ℝ) → (ℝ → ℝ) → (ℝ → ℝ) → Prop //
      ∀ (P E M : ℝ → ℝ), IsSolution P E M ↔
        (0 < P 0 ∧ E 0 = E₀ ∧ M 0 = 0) ∧
        (∀ t : ℝ, 0 ≤ t → 0 ≤ P t ∧ 0 ≤ E t ∧ 0 ≤ M t) ∧
        ∀ t : ℝ, 0 ≤ t →
          let rates := effectorMemoryRates rP kP rho KP dE fM dM (P t) (E t) (M t)
          HasDerivWithinAt P rates.1 (Set.Ici 0) t ∧
            HasDerivWithinAt E rates.2.1 (Set.Ici 0) t ∧
            HasDerivWithinAt M rates.2.2 (Set.Ici 0) t } :=
  ⟨_, fun _ _ _ => Iff.rfl⟩

end WantedExt.Biology.AntigenDrivenEffectorMemoryWanted
