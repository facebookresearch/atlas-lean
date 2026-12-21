/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Dynamics.MassConservationFreeEnergyDissipation

/-!
# Tests for the Keller–Segel mass and free-energy theorem

The conclusions give mass and energy identities at one-third of the lifespan
and energy comparisons between the initial time and two interior times.
-/

open MeasureTheory
open WantedExt.Biology.MassConservationFreeEnergyDissipationWanted
open WantedExt.Biology.TwoDimensionalPatlakKellerSegelWanted
open scoped ContDiff

example
    (χ : ℝ) (hχ : 0 < χ)
    (u₀ : Plane → ℝ) (hM : 0 < mass u₀)
    (T : ℝ) (hT : 0 < T)
    (u v : Plane → ℝ → ℝ)
    (hsol : IsPKSSolution χ u₀ T u v)
    (hsmooth_u : ContDiffOn ℝ ∞ (fun z : Plane × ℝ => u z.1 z.2)
      (Set.univ ×ˢ Set.Ico 0 T))
    (hsmooth_v : ContDiffOn ℝ ∞ (fun z : Plane × ℝ => v z.1 z.2)
      (Set.univ ×ˢ Set.Ico 0 T))
    (hpos : ∀ t ∈ Set.Ico 0 T, ∀ x, 0 < u x t)
    (hdecay : ∀ t ∈ Set.Ico 0 T, ∃ w : SchwartzMap Plane ℝ,
      ∀ x, w x = u x t)
    (hfinite : ∀ t ∈ Set.Ico 0 T,
      Integrable (fun x => u x t * Real.log (u x t)) volume ∧
      Integrable (fun z : Plane × Plane =>
        u z.1 t * Real.log ‖z.1 - z.2‖ * u z.2 t) (volume.prod volume))
    (hdiss : ∀ t ∈ Set.Ioo 0 T,
      Integrable (fun x => u x t * ‖grad (chemicalPotential χ u v t) x‖ ^ 2) volume)
    (hflux : ∀ t ∈ Set.Ioo 0 T,
      Integrable (fun x => u x t • grad (chemicalPotential χ u v t) x) volume ∧
      Integrable (fun x => (chemicalPotential χ u v t x * u x t) •
        grad (chemicalPotential χ u v t) x) volume)
    (hdom : ∀ t ∈ Set.Ioo 0 T, ∃ ε : ℝ, 0 < ε ∧
      ∃ b : Plane → ℝ, ∃ c : Plane × Plane → ℝ,
        Integrable b volume ∧ Integrable c (volume.prod volume) ∧
        ∀ s ∈ Set.Ioo 0 T, |s - t| < ε →
          (∀ x, |timeDeriv u x s| +
            |(Real.log (u x s) + 1) * timeDeriv u x s| ≤ b x) ∧
          (∀ x y, |timeDeriv u x s * Real.log ‖x - y‖ * u y s| +
            |u x s * Real.log ‖x - y‖ * timeDeriv u y s| ≤ c (x, y)))
    (henergy_trace : Filter.Tendsto (fun t => freeEnergy χ (fun x => u x t))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (freeEnergy χ u₀))) :
    HasDerivAt (fun s => mass (fun x => u x s)) 0 (T / 3) ∧
    mass (fun x => u x (T / 3)) = mass u₀ ∧
    (∀ x, timeDeriv u x (T / 3) =
      divergence (fun y => u y (T / 3) • grad (chemicalPotential χ u v (T / 3)) y) x) ∧
    freeEnergy χ (fun x => u x (T / 3)) =
      (∫ x, u x (T / 3) * Real.log (u x (T / 3)) ∂volume) -
        χ / 2 * ∫ x, u x (T / 3) * v x (T / 3) ∂volume ∧
    HasDerivAt (fun s => freeEnergy χ (fun x => u x s))
      (-dissipation χ u v (T / 3)) (T / 3) ∧
    0 ≤ dissipation χ u v (T / 3) ∧
    freeEnergy χ (fun x => u x (2 * T / 3)) ≤
      freeEnergy χ (fun x => u x (T / 3)) ∧
    freeEnergy χ (fun x => u x (T / 3)) ≤ freeEnergy χ (fun x => u x 0) ∧
    freeEnergy χ (fun x => u x (2 * T / 3)) ≤ freeEnergy χ u₀ := by
  obtain ⟨hinterior, hanti, hupper⟩ :=
    mass_conservation_and_free_energy_dissipation χ hχ u₀ hM T hT u v hsol hsmooth_u
      hsmooth_v hpos hdecay hfinite hdiss hflux hdom henergy_trace
  have h₁ : T / 3 ∈ Set.Ioo 0 T := ⟨by linarith, by linarith⟩
  have h₂ : 2 * T / 3 ∈ Set.Ico 0 T := ⟨by linarith, by linarith⟩
  have h₀ : 0 ∈ Set.Ico 0 T := ⟨le_rfl, hT⟩
  obtain ⟨hm, heq, hdiv, hf, hd, hn⟩ := hinterior _ h₁
  exact ⟨hm, heq, hdiv, hf, hd, neg_nonpos.mp hn,
    hanti (Set.Ioo_subset_Ico_self h₁) h₂ (by linarith),
    hanti h₀ (Set.Ioo_subset_Ico_self h₁) h₁.1.le, hupper _ h₂⟩
