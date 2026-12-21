/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.FixedDurationLockdownFinalSize
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Optimal timing of a fixed-duration lockdown for the SIR final size

The controlled SIR system, the lockdowns `U_{α,T,T'}` and `u_{T,T'}`, the invariant `Φ_R`, the
switching function `ψ` and the optimal value and start time of the fixed-duration lockdown
problem are defined in `Domains.Biology.Epidemiology.FixedDurationLockdownFinalSize`, which also
proves the derivative of `Φ_R`, its conservation where the control is constant, the
characterization of the limit `S_∞` after the release of the control, and the vanishing of `ψ`
for `α = 0`. The statement below is the main result of P.-A. Bliman and M. Duprez, *How best can
finite-time social distancing reduce epidemic final size?*, arXiv:2009.14648 (2020): Theorem 1,
with Section 4.4, Step 4 for the case `α = 0`, and Theorem 2.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.FixedDurationLockdownFinalSizeWanted

open Domains.Biology.Epidemiology.FixedDurationLockdownFinalSize
open Set Filter MeasureTheory
open scoped Topology

/-- **Optimal timing of a fixed-duration lockdown for the SIR final size** (Bliman and Duprez).
Consider the controlled SIR system `S' = -u(t) β S I`, `I' = u(t) β S I - γ I` (`IsSolution`, in
integral form) with `γ > 0` and basic reproduction number `R₀ = β / γ > 1`, herd-immunity
threshold `S_herd = 1 / R₀`, and initial state `(S₀, I₀)` with `S₀ > 0`, `I₀ > 0` and
`S₀ + I₀ ≤ 1`. For a lockdown intensity bound `α ∈ [0, 1)` and a duration `D > 0`, a lockdown
starting at `T ≥ 0` is a measurable control `u ∈ U_{α,T,T+D}`: `α ≤ u ≤ 1` on `[T, T + D]` and
`u = 1` elsewhere (`controlSet`); `S_∞(u) = lim_{t → ∞} S(t)` (`IsFinalSusceptible`), and the
final size is `1 - S_∞(u)`. The bang-bang lockdown `u_{T,T+D}` equals `α` on `[T, T + D]` and `1`
elsewhere (`lockdownControl`). For every `T ≥ 0` let `(S T, I T)` be the solution under
`u_{T,T+D}` from `(S₀, I₀)`, and
`ψ(T) = 1 - I T (T + D) / I T T + (α - 1) γ ∫_T^{T+D} I T (T + D) / I T t dt`
(`switchingFunction γ α D (I T) T`). Then:

1. (Theorem 1) The problem `max_{T ≥ 0} max_{u ∈ U_{α,T,T+D}} S_∞(u)` is solved by a bang-bang
   lockdown `u_{T*,T*+D}` with `T* ≥ 0` (`IsOptimalLockdownStart`), and by no other control:
   every `u ∈ U_{α,T,T+D}`, `T ≥ 0`, whose limit `S_∞(u)` is the optimal value
   (`IsOptimalFinalSusceptible`) equals `u_{T*,T*+D}` almost everywhere on `[0, ∞)`.
2. (Theorem 1, `α ∈ (0, 1)`) If `ψ(0) ≥ 0`, then `T* = 0`. If `ψ(0) < 0`, then `ψ(T*) = 0`,
   `ψ(T) < 0` for `0 ≤ T < T*` and `ψ(T) > 0` for `T > T*`, so `T*` is the unique root of `ψ`.
   If `T* > 0`, then `S(T*) > S_herd`, where `S(T*) = S T* T*`.
3. (Section 4.4, Step 4, `α = 0`) If `S₀ ≤ S_herd`, then `T* = 0`; if `S₀ > S_herd`, then
   `S(T*) = S_herd`: the lockdown starts when the uncontrolled epidemic peaks. For `α = 0` the
   function `ψ` vanishes identically (`IsSolution.switchingFunction_eq_zero`), so this case is
   characterized by `S(T*)`. In both cases a lockdown never starts after herd immunity is
   reached.
4. (Theorem 1) For fixed `S₀ ∈ (S_herd, 1)`, `α ∈ [0, 1)` and `D > 0`, `T* → ∞` as `I₀ → 0⁺`:
   for every `M`, every optimal start time is at least `M` once `I₀ > 0` is small enough.
5. (Theorem 2) The optimal value `S*_∞` is strictly increasing in `D` and strictly decreasing in
   `α`: if `0 ≤ α' ≤ α < 1`, `0 < D ≤ D'` and `(α', D') ≠ (α, D)`, then the optimal value for
   `(α, D)` is strictly smaller than that for `(α', D')`.

Source: P.-A. Bliman and M. Duprez, *How best can finite-time social distancing reduce epidemic
final size?*, arXiv:2009.14648 (2020), Theorem 1 (items 1, 2 and 4), Section 4.4, Step 4
(item 3) and Theorem 2 (item 5). -/
theorem_wanted optimal_timing_of_fixed_duration_lockdown {β γ : ℝ} (hγ : 0 < γ)
    (hR₀ : 1 < basicReproductionNumber β γ) :
    (∀ (S₀ I₀ α D : ℝ) (S I : ℝ → ℝ → ℝ), 0 < S₀ → 0 < I₀ → S₀ + I₀ ≤ 1 → 0 ≤ α → α < 1 →
      0 < D →
      (∀ T, 0 ≤ T → IsSolution β γ (lockdownControl α T (T + D)) (S T) (I T) ∧
        S T 0 = S₀ ∧ I T 0 = I₀) →
      ∃ Tstar, IsOptimalLockdownStart β γ α D S₀ I₀ Tstar ∧
        (∀ T u s, 0 ≤ T → u ∈ controlSet α T (T + D) → IsFinalSusceptible β γ S₀ I₀ u s →
          IsOptimalFinalSusceptible β γ α D S₀ I₀ s →
          ∀ᵐ t ∂(volume.restrict (Ici 0)), u t = lockdownControl α Tstar (Tstar + D) t) ∧
        (0 < α →
          (0 ≤ switchingFunction γ α D (I 0) 0 → Tstar = 0) ∧
          (switchingFunction γ α D (I 0) 0 < 0 →
            switchingFunction γ α D (I Tstar) Tstar = 0 ∧
            (∀ T, 0 ≤ T → T < Tstar → switchingFunction γ α D (I T) T < 0) ∧
            ∀ T, Tstar < T → 0 < switchingFunction γ α D (I T) T) ∧
          (0 < Tstar → herdImmunityThreshold β γ < S Tstar Tstar)) ∧
        (α = 0 →
          (S₀ ≤ herdImmunityThreshold β γ → Tstar = 0) ∧
          (herdImmunityThreshold β γ < S₀ → S Tstar Tstar = herdImmunityThreshold β γ))) ∧
    (∀ S₀ α D : ℝ, herdImmunityThreshold β γ < S₀ → S₀ < 1 → 0 ≤ α → α < 1 → 0 < D →
      ∀ M : ℝ, ∀ᶠ I₀ in 𝓝[>] (0 : ℝ), ∀ Tstar,
        IsOptimalLockdownStart β γ α D S₀ I₀ Tstar → M ≤ Tstar) ∧
    (∀ S₀ I₀ α α' D D' v v' : ℝ, 0 < S₀ → 0 < I₀ → S₀ + I₀ ≤ 1 → 0 ≤ α' → α' ≤ α → α < 1 →
      0 < D → D ≤ D' → (α', D') ≠ (α, D) → IsOptimalFinalSusceptible β γ α D S₀ I₀ v →
      IsOptimalFinalSusceptible β γ α' D' S₀ I₀ v' → v < v')

end WantedExt.Biology.Epidemiology.FixedDurationLockdownFinalSizeWanted
