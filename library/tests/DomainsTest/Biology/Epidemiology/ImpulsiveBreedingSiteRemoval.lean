/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Epidemiology.ImpulsiveBreedingSiteRemoval
import Mathlib.Tactic.NormNum

/-!
# Tests for the mosquito model under impulsive breeding-site removal

For the parameters of the repository page's example ($\nu_L = \mu_v = 1$, $\mu_L = 1/100$,
$rb = 101/10$, a removed fraction $1/2$, period $1$ and regrowth rate $10$), the basic offspring
number is $10$, so the trivial equilibrium is linearly unstable although the source's extinction
bound, about $35.7$, exceeds $10$. The periodic carrying capacity starts each period at
$(1 - \gamma/(1 - (1 - \gamma)e^{-r_K\tau}))K_{\max}$; the zero solution with a constant carrying
capacity stays in the invariant box; and the persistence threshold for the removed fraction $1/4$ is
below that for $1/2$.
-/

open Set Domains.Biology.Epidemiology.ImpulsiveBreedingSiteRemoval

namespace DomainsTest.Biology.Epidemiology.ImpulsiveBreedingSiteRemoval

/-- The mosquito parameters of the repository page's example, with $r = 1/2$ and $b = 101/5$. -/
noncomputable def exampleParams : Params :=
  ⟨1 / 2, 101 / 5, 1, 1 / 100, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- The control parameters of the repository page's example. -/
noncomputable def exampleControl : Control := ⟨10, 1, 1, by norm_num, by norm_num, by norm_num⟩

/-- The removed fraction $1/2$. -/
noncomputable def half : Ioo (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩

-- In the example, the offspring number is `10` and the source's bound lies in `(35.7, 35.8)`.
example :
    let C := exampleControl.rK * half / (1 - Real.exp (-exampleControl.rK * exampleControl.τ))
    let B := (1 + exampleParams.μv / exampleParams.νL * C) *
      (1 + 1 / (exampleParams.νL + exampleParams.μL) * C)
    offspringNumber exampleParams = 10 ∧ 1 < offspringNumber exampleParams ∧
      357 / 10 < B ∧ B < 358 / 10 := by
  intro C B
  obtain ⟨h1, h2, h3⟩ := (source_extinction_bound exampleParams exampleControl half).2 rfl rfl rfl
    (by norm_num [exampleParams]) rfl rfl rfl
  exact ⟨h1, by rw [h1]; norm_num, h2, h3⟩

-- So the trivial equilibrium of the example is linearly unstable.
example : ∃ z ∈ spectrum ℂ ((!![-(exampleParams.νL + exampleParams.μL),
    exampleParams.r * exampleParams.b; exampleParams.νL, -exampleParams.μv] :
      Matrix (Fin 2) (Fin 2) ℝ).map (algebraMap ℝ ℂ)), 0 < z.re := by
  have h := ((source_extinction_bound exampleParams exampleControl half).2 rfl rfl rfl
    (by norm_num [exampleParams]) rfl rfl rfl).1
  exact (linearization_at_zero exampleParams 1).2.2 (by rw [h]; norm_num)

-- The periodic carrying capacity at time `0` is the value just after a removal.
example (c : Control) (γ : Ioo (0 : ℝ) 1) :
    periodicCapacity c γ 0 = (1 - γ / (1 - (1 - γ) * Real.exp (-c.rK * c.τ))) * c.Kmax := by
  rw [(periodic_carrying_capacity c γ).2.2.1 0 0 ⟨by simp, by simpa using c.τ_pos⟩]
  simp

-- The zero solution with a constant carrying capacity `1` stays in the invariant box.
example (p : Params) : ∀ t : ℝ, 0 ≤ t →
    0 ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ 1 ∧ 0 ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ p.νL / p.μv * 1 := by
  have h : IsSolution p (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0) :=
    ⟨fun _ _ => one_pos, continuousOn_const, continuousOn_const,
      fun t _ => by simpa using hasDerivWithinAt_const t (Ici t) (0 : ℝ),
      fun t _ => by simpa using hasDerivWithinAt_const t (Ici t) (0 : ℝ)⟩
  have hA : (0 : ℝ) ≤ p.νL / p.μv * 1 := by
    have := p.νL_pos
    have := p.μv_pos
    positivity
  exact fun t ht => by
    simpa using invariant_of_constant_capacity p h le_rfl zero_le_one le_rfl hA t ht

-- The persistence threshold for the removed fraction `1/4` is below that for `1/2`.
example (p : Params) (c : Control) :
    (1 + p.μv / p.νL * (c.rK * (1 / 4) / (1 - Real.exp (-c.rK * c.τ)) / (1 - 1 / 4))) *
        (1 + 1 / (p.νL + p.μL) * (c.rK * (1 / 4) / (1 - Real.exp (-c.rK * c.τ)) / (1 - 1 / 4))) <
      (1 + p.μv / p.νL * (c.rK * (1 / 2) / (1 - Real.exp (-c.rK * c.τ)) / (1 - 1 / 2))) *
        (1 + 1 / (p.νL + p.μL) * (c.rK * (1 / 2) / (1 - Real.exp (-c.rK * c.τ)) / (1 - 1 / 2))) :=
  (persistenceThreshold_strictMonoOn p c).2 ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    (by norm_num)

end DomainsTest.Biology.Epidemiology.ImpulsiveBreedingSiteRemoval
