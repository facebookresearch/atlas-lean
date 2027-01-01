/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.MultiphaseTumourEnergy
import Mathlib.Analysis.Calculus.Deriv.MeanValue

open MeasureTheory
open Domains.Biology.CancerGenomics.MultiphaseCahnHilliardDarcy
open WantedExt.Biology.MultiphaseTumourEnergyWanted

-- On a convex time set with both sources and the flux divergence zero pointwise,
-- strictly positive integrated dissipation gives strict energy decay.
example {L M d : ℕ} (P : Model L M d) (R : TensorMobilities L M d) (X : State L M d)
    {I : Set ℝ} {Ω : Set (Fin d → ℝ)} (hI : IsOpen I) (hIc : Convex ℝ I)
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hX : IsTensorSmoothSolution P R X I Ω)
    (hφ : ∀ t ∈ I, ∀ x ∈ Ω, ∀ i, 0 ≤ X.φ t x i)
    (hU : ∀ t ∈ I, ∀ x ∈ Ω, P.U (X.φ t x) (X.σ t x) = 0)
    (hS : ∀ t ∈ I, ∀ x ∈ Ω, P.S (X.φ t x) (X.σ t x) = 0)
    (hflux : ∀ t ∈ I, ∀ x ∈ Ω, spatialDiv (tensorEnergyFlux P R X t) x = 0)
    (hD : ∀ t ∈ I, 0 < ∫ x in Ω, tensorDissipation P R X t x) :
    StrictAntiOn (freeEnergy P X Ω) I := by
  have hd (t : ℝ) (ht : t ∈ I) :
      HasDerivAt (freeEnergy P X Ω) (-(∫ x in Ω, tensorDissipation P R X t x)) t := by
    rw [← integral_neg]
    convert (hasDerivAt_freeEnergy_and_antitoneOn P R X hI hΩ hΩb hX hφ).1 t ht using 1
    apply setIntegral_congr_fun hΩ.measurableSet
    intro x hx
    simp [sourcePower, volumeChangePower, hU t ht x hx, hS t ht x hx, hflux t ht x hx]
  refine strictAntiOn_of_deriv_neg hIc (fun t ht => (hd t ht).continuousAt.continuousWithinAt) ?_
  intro t ht
  rw [(hd t (interior_subset ht)).deriv]
  exact neg_neg_of_pos (hD t (interior_subset ht))

-- Source-free, zero-boundary-flux solutions with nonnegative mobility contractions do not gain
-- free energy between two times in a convex time set.
example {L M d : ℕ} (P : Model L M d) (R : TensorMobilities L M d) (X : State L M d)
    {I : Set ℝ} {Ω : Set (Fin d → ℝ)} (hI : IsOpen I) (hIc : Convex ℝ I)
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hX : IsTensorSmoothSolution P R X I Ω)
    (hφ : ∀ t ∈ I, ∀ x ∈ Ω, ∀ i, 0 ≤ X.φ t x i)
    (hC : ∀ u s (T : Fin L → Fin d → ℝ), (∀ k, ∑ i, T i k = 0) →
      0 ≤ ∑ i, ∑ k, ∑ j, ∑ n, R.C u s i k j n * T j n * T i k)
    (hD : ∀ u s (Q : Fin M → Fin d → ℝ),
      0 ≤ ∑ m, ∑ k, ∑ l, ∑ n, R.D u s m k l n * Q l n * Q m k)
    (hU : ∀ t ∈ I, ∀ x ∈ Ω, P.U (X.φ t x) (X.σ t x) = 0)
    (hS : ∀ t ∈ I, ∀ x ∈ Ω, P.S (X.φ t x) (X.σ t x) = 0)
    (hflux : ∀ t ∈ I, ∫ x in Ω, spatialDiv (tensorEnergyFlux P R X t) x = 0)
    {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) (hab : a ≤ b) :
    freeEnergy P X Ω b ≤ freeEnergy P X Ω a :=
  (hasDerivAt_freeEnergy_and_antitoneOn P R X hI hΩ hΩb hX hφ).2 hIc hC hD hU hS hflux
    ha hb hab
