/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Feedback and maturation in the continuously structured clonal model

Indices are zero-based: `0` is the stem compartment and `m+2` is the mature
compartment. Trait zero denotes healthy cells; this is an endpoint of a
continuous trait density, not an extra point mass at positive ε.

Source: Lorenzi, Marciniak-Czochra and Stiehl, <https://arxiv.org/abs/1907.02842v1>, §§2–3.1.
-/

@[expose] public section

open Set MeasureTheory Filter
open scoped Topology NNReal

namespace Domains.Biology.Demography.MaturationSelection

/-- The closed trait interval, including the healthy endpoint at zero.

Source: Lorenzi et al., <https://arxiv.org/abs/1907.02842v1>, §2. -/
def traits : Set ℝ := Icc 0 1

/-- The rates for `m+3` stages with `m+2` dividing stages. On a closed real
interval the continuous `W¹,∞` representatives are Lipschitz. Values outside
the specified stages or interval are ambient extensions, not rates of cells.

Source: Lorenzi et al., <https://arxiv.org/abs/1907.02842v1>, assumptions (2)–(4). -/
structure Parameters (m : ℕ) where
  K : ℝ
  death : ℝ
  K_pos : 0 < K
  death_pos : 0 < death
  renewal : ℕ → ℝ → ℝ
  division : ℕ → ℝ → ℝ
  renewal_lipschitz : ∀ i < m + 2, ∃ L : ℝ≥0, LipschitzOnWith L (renewal i) traits
  division_lipschitz : ∀ i < m + 2, ∃ L : ℝ≥0, LipschitzOnWith L (division i) traits
  renewal_range : ∀ i < m + 2, ∀ x ∈ traits, renewal i x ∈ Ioo (1 / 2) 1
  division_range : ∀ i < m + 2, ∀ x ∈ traits, division i x ∈ Ioo 0 1
  stem_highest : ∀ i < m + 2, 0 < i → ∀ x ∈ traits, renewal i x < renewal 0 x

/-- The common feedback signal. The biological domain is `K>0`, `ρ≥0`, so
its denominator cannot vanish.

Source: Lorenzi et al., <https://arxiv.org/abs/1907.02842v1>, §2, Eq. (5). -/
noncomputable def signal (K ρ : ℝ) : ℝ := 1 / (1 + K * ρ)

/-- Net growth of a dividing compartment: retained daughters minus the parent.

Source: Lorenzi et al., <https://arxiv.org/abs/1907.02842v1>, coefficient `P` in Eq. (7). -/
noncomputable def selfNet (a p s : ℝ) : ℝ := (2 * a * s - 1) * p

/-- Flux to the next stage: two daughters times the differentiating fraction.

Source: Lorenzi et al., <https://arxiv.org/abs/1907.02842v1>, coefficient `Q` in Eq. (7). -/
noncomputable def matureFlux (a p s : ℝ) : ℝ := 2 * (1 - a * s) * p

/-- The traitwise right-hand side of Eq. (7), before division by `ε`. The
mature compartment receives flux from its predecessor and has no division.
Outside the stage range the value is zero by convention.

Source: Lorenzi et al., <https://arxiv.org/abs/1907.02842v1>, Eq. (7) and Appendix A. -/
noncomputable def drift {m : ℕ} (q : Parameters m) (s x : ℝ) (u : ℕ → ℝ) (i : ℕ) : ℝ :=
  if i = 0 then selfNet (q.renewal 0 x) (q.division 0 x) s * u 0
  else if i < m + 2 then
    matureFlux (q.renewal (i - 1) x) (q.division (i - 1) x) s * u (i - 1) +
      selfNet (q.renewal i x) (q.division i x) s * u i
  else if i = m + 2 then
    matureFlux (q.renewal (i - 1) x) (q.division (i - 1) x) s * u (i - 1) - q.death * u i
  else 0

/-- Total mass of a density in the trait interval.

Source: Lorenzi et al., <https://arxiv.org/abs/1907.02842v1>, Eq. (1). -/
noncomputable def traitMass (u : ℝ → ℝ) : ℝ := ∫ x in traits, u x

/-- Continuous strictly positive initial density on each compartment. On the
compact trait interval positivity also gives a strictly positive minimum.

Source: Lorenzi et al., <https://arxiv.org/abs/1907.02842v1>, assumption (6). -/
def InitialData (m : ℕ) (u : ℕ → ℝ → ℝ) : Prop :=
  ∀ i ≤ m + 2, ContinuousOn (u i) traits ∧ ∀ x ∈ traits, 0 < u i x

/-- A classical trajectory of the scaled nonlocal system on the given time
interval. Time derivatives at its endpoints are relative to the interval.

Source: Lorenzi et al., <https://arxiv.org/abs/1907.02842v1>, Eq. (7). -/
structure Solves {m : ℕ} (q : Parameters m) (T eps : ℝ)
    (u₀ : ℕ → ℝ → ℝ) (u : ℕ → ℝ → ℝ → ℝ) : Prop where
  continuous : ∀ i ≤ m + 2,
    ContinuousOn (fun z : ℝ × ℝ => u i z.1 z.2) (Icc 0 T ×ˢ traits)
  nonneg : ∀ i ≤ m + 2, ∀ t ∈ Icc 0 T, ∀ x ∈ traits, 0 ≤ u i t x
  initial : ∀ i ≤ m + 2, ∀ x ∈ traits, u i 0 x = u₀ i x
  equation : ∀ i ≤ m + 2, ∀ t ∈ Icc 0 T, ∀ x ∈ traits,
    HasDerivWithinAt (fun b => u i b x)
      (drift q (signal q.K (traitMass (u (m + 2) t))) x (fun j => u j t x) i / eps)
      (Icc 0 T) t

/-- The time integral of the common feedback along a given mature-mass history.

Source: Lorenzi et al., <https://arxiv.org/abs/1907.02842v1>, Eqs. (7)–(8). -/
noncomputable def clock (K : ℝ) (ρ : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, signal K (ρ s)

/-- The accumulated net growth at elapsed time `t` and accumulated feedback `J`.
This is the unscaled exponent `R`, not `R/ε` or the actual density.

Source: Lorenzi et al., <https://arxiv.org/abs/1907.02842v1>, Eq. (8). -/
noncomputable def growthScore (a p t J : ℝ) : ℝ := p * (2 * a * J - t)

/-- The exact integrating-factor form of the stem profile. Dividing the score
by `ε` affects only the exponential, not the initial density.

Source: Lorenzi et al., <https://arxiv.org/abs/1907.02842v1>, Eq. (8), proof of Theorem 1. -/
noncomputable def stemProfile (initial a p t J eps : ℝ) : ℝ :=
  initial * Real.exp (growthScore a p t J / eps)

/-- Integration of the net rate along a signal history gives the factored score.

Derived here by pulling the trait-specific constants outside the time integral.

Source: Lorenzi et al., <https://arxiv.org/abs/1907.02842v1>, Eq. (8). -/
theorem accumulated_net (K : ℝ) (ρ : ℝ → ℝ) (a p t : ℝ)
    (hi : IntervalIntegrable (fun s => signal K (ρ s)) volume 0 t) :
    (∫ s in (0 : ℝ)..t, selfNet a p (signal K (ρ s))) = growthScore a p t (clock K ρ t) := by
  have eqRate (s : ℝ) : selfNet a p (signal K (ρ s)) =
      p * ((2 * a) * signal K (ρ s) - 1) := by
    unfold selfNet
    ring
  simp_rw [eqRate, intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_sub (hi.const_mul _) (intervalIntegrable_const)]
  simp [clock, growthScore, intervalIntegral.integral_const, intervalIntegral.integral_const_mul]

/-- For a positive history scale, the stem profile is positive, independently
of the signs of its accumulated net growth.

Derived here from positivity of the exponential.

Source: Lorenzi et al., <https://arxiv.org/abs/1907.02842v1>, proof of Theorem 1. -/
theorem stemProfile_pos {initial a p t J eps : ℝ} (h : 0 < initial) :
    0 < stemProfile initial a p t J eps := mul_pos h (Real.exp_pos _)

/-- Along a differentiable feedback primitive, the explicit stem profile
satisfies the scaled stem equation.

Derived here by the chain rule on the unscaled score divided by `ε`.

Source: Lorenzi et al., <https://arxiv.org/abs/1907.02842v1>, Eqs. (7)–(8). -/
theorem stemProfile_hasDerivAt (initial a p eps t s : ℝ) (J : ℝ → ℝ)
    (hJ : HasDerivAt J s t) :
    HasDerivAt (fun b => stemProfile initial a p b (J b) eps)
      (selfNet a p s * stemProfile initial a p t (J t) eps / eps) t := by
  have h := (((((hJ.const_mul (2 * a)).fun_sub (hasDerivAt_id' t)).const_mul p).div_const
    eps).exp).const_mul initial
  convert h using 1
  · rfl
  · simp only [selfNet, stemProfile, growthScore]
    ring

end Domains.Biology.Demography.MaturationSelection
