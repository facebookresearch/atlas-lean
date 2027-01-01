/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# The nutrient-driven self-cycling fermentor

`n` populations `x_j` consume one nutrient `s`. Between decanting events
`s' = -∑ⱼ xⱼ fⱼ(s)` and `xⱼ' = xⱼ (fⱼ(s) - dⱼ)`; when `s` falls to the trigger level `s̄`, a
fraction `r` of the medium is replaced by fresh medium at concentration `s_in`, so that
`s ↦ r s_in + (1 - r) s̄` and `xⱼ ↦ (1 - r) xⱼ`. States are points of `ℝ × (Fin n → ℝ)`: the
nutrient level, then the biomasses.

## Main definitions

* `IsSolution`: a solution on `t ≥ 0`, with the value at a decanting time taken just after the
  decanting event; `IsPeriodicSolution`: one that is periodic on `t ≥ 0`.
* `flow`: the state at time `t` of a solution from a given state.
* `decantTimes`: the decanting times of a nutrient path.
* `postDecant`, `cycleGrowth`, `minCycleGrowth`: the post-decanting level `s̄⁺`, the cycle growth
  `μⱼ` and the quantity `μ_min`.

## References

* [S. R. Smith?, T. Meadows and G. S. K. Wolkowicz, *Competition in the nutrient-driven
  self-cycling fermentation process* (§2)][smith2024selfcycling]
-/

@[expose] public section

namespace Domains.Biology.Dynamics.SelfCyclingFermentor

open Filter Set
open scoped BigOperators Topology

-- The nutrient level `s̄⁺ = r s_in + (1 - r) s̄` just after a decanting event at the trigger
-- level `s̄`.
@[nolint docBlame]
def postDecant (r sIn sBar : ℝ) : ℝ :=
  r * sIn + (1 - r) * sBar

-- The cycle growth `μⱼ = ∫_{s̄}^{s̄⁺} (1 - dⱼ / fⱼ(s)) ds` of species `j`.
@[nolint docBlame]
noncomputable def cycleGrowth {n : ℕ} (f : Fin n → ℝ → ℝ) (d : Fin n → ℝ) (r sIn sBar : ℝ)
    (j : Fin n) : ℝ :=
  ∫ s in sBar..postDecant r sIn sBar, (1 - d j / f j s)

-- The quantity `μ_min = ∫_{s̄}^{λ_max} minⱼ(fⱼ(s) - dⱼ) / minⱼ fⱼ(s) ds
--   + ∫_{λ_max}^{s̄⁺} minⱼ(fⱼ(s) - dⱼ) / maxⱼ fⱼ(s) ds`, with oriented integrals, for a given
-- `λ_max`.
@[nolint docBlame]
noncomputable def minCycleGrowth {n : ℕ} (f : Fin n → ℝ → ℝ) (d : Fin n → ℝ)
    (lamMax r sIn sBar : ℝ) : ℝ :=
  (∫ s in sBar..lamMax, (⨅ j, (f j s - d j)) / ⨅ j, f j s) +
    ∫ s in lamMax..postDecant r sIn sBar, (⨅ j, (f j s - d j)) / ⨆ j, f j s

-- The state `(s(t), x(t))` at time `t`.
@[nolint docBlame]
def state {n : ℕ} (s : ℝ → ℝ) (x : Fin n → ℝ → ℝ) (t : ℝ) : ℝ × (Fin n → ℝ) :=
  (s t, fun j => x j t)

-- The set of states `{(s(t), x(t)) : t ≥ 0}` that a path visits.
@[nolint docBlame]
def stateOrbit {n : ℕ} (s : ℝ → ℝ) (x : Fin n → ℝ → ℝ) : Set (ℝ × (Fin n → ℝ)) :=
  state s x '' Ici 0

-- The decanting times of a nutrient path `s`: the times `t > 0` with `s(t⁻) = s̄`.
@[nolint docBlame]
def decantTimes (s : ℝ → ℝ) (sBar : ℝ) : Set ℝ :=
  {t | 0 < t ∧ Tendsto s (𝓝[<] t) (𝓝 sBar)}

-- `(s, x)` solves the model on `t ≥ 0`, the value at a decanting time being the value just after
-- the event: `s(t) ≠ s̄` for `t ≥ 0`; the equations hold at every `t ≥ 0` from the right; and at
-- every `t > 0` they also hold from the left, or a decanting event occurs at `t`:
-- `s(t⁻) = s̄`, `s(t) = s̄⁺` and `xⱼ(t) = (1 - r) xⱼ(t⁻)`, the left limits existing.
@[nolint docBlame]
def IsSolution {n : ℕ} (f : Fin n → ℝ → ℝ) (d : Fin n → ℝ) (r sIn sBar : ℝ)
    (s : ℝ → ℝ) (x : Fin n → ℝ → ℝ) : Prop :=
  (∀ t ∈ Ici (0 : ℝ), s t ≠ sBar) ∧
    (∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt s (-∑ j, x j t * f j (s t)) (Ici t) t ∧
        ∀ j, HasDerivWithinAt (x j) (x j t * (f j (s t) - d j)) (Ici t) t) ∧
    ∀ t ∈ Ioi (0 : ℝ),
      (HasDerivWithinAt s (-∑ j, x j t * f j (s t)) (Iic t) t ∧
          ∀ j, HasDerivWithinAt (x j) (x j t * (f j (s t) - d j)) (Iic t) t) ∨
        (Tendsto s (𝓝[<] t) (𝓝 sBar) ∧ s t = postDecant r sIn sBar ∧
          ∀ j, ∃ L, Tendsto (x j) (𝓝[<] t) (𝓝 L) ∧ x j t = (1 - r) * L)

-- A solution that is periodic with period `T > 0` on `t ≥ 0`.
@[nolint docBlame]
def IsPeriodicSolution {n : ℕ} (f : Fin n → ℝ → ℝ) (d : Fin n → ℝ) (r sIn sBar : ℝ)
    (s : ℝ → ℝ) (x : Fin n → ℝ → ℝ) (T : ℝ) : Prop :=
  IsSolution f d r sIn sBar s x ∧ 0 < T ∧
    ∀ t ∈ Ici (0 : ℝ), s (t + T) = s t ∧ ∀ j, x j (t + T) = x j t

-- The state at time `t` of a solution whose state at time `0` is `p`: of one chosen solution when
-- several exist, and `p` itself when none does.
@[nolint docBlame]
noncomputable def flow {n : ℕ} (f : Fin n → ℝ → ℝ) (d : Fin n → ℝ) (r sIn sBar : ℝ) (t : ℝ)
    (p : ℝ × (Fin n → ℝ)) : ℝ × (Fin n → ℝ) := by
  classical
  exact if h : ∃ q : (ℝ → ℝ) × (Fin n → ℝ → ℝ),
      IsSolution f d r sIn sBar q.1 q.2 ∧ state q.1 q.2 0 = p then
    state h.choose.1 h.choose.2 t
  else p

end Domains.Biology.Dynamics.SelfCyclingFermentor
