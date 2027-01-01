/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.PopulationGenetics.AncestralInitiationGraph

/-! # Checks for the ancestral initiation graph -/

namespace DomainsTest.Biology.PopulationGenetics.AncestralInitiationGraph

open WantedExt.Biology.AncestralInitiationGraphWanted

open MeasureTheory ProbabilityTheory Convexity
open scoped ENNReal

private theorem twoSiteOrder : OutwardOrder (0 : Fin 2) (Equiv.refl _) := by
  refine ⟨rfl, fun i j _ hj => ?_⟩
  simpa [tail] using hj

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (s : ℝ) (hs : 0 < s) (ν : StdSimplex ℝ (Haplotype 2)) (ω : ℕ → ℝ → Haplotype 2 → ℝ)
    (W : List Bool → Fin 2 → Ω → ℝ≥0∞)
    (hind : iIndepFun (fun p : List Bool × Fin 2 => W p.1 p.2) P)

include hs hind

/-- For two sites the expected delivered weight can be expressed entirely in the pure-selection
flow, even when the crossover clock has positive rate. -/
private theorem twoSiteMean (r : ℝ) (hr : 0 ≤ r)
    (hω : ∀ k, k < 2 → IsSolution 0 s (activeRates 0 (Equiv.refl _) (fun _ => r) k) ν (ω k))
    (hW : ∀ a i, HasLaw (W a i) (clockLaw (if i = 0 then 0 else r)) P)
    (t : ℝ) (ht : 0 ≤ t) (x : Haplotype 2) :
    (∫ z, gamma 0 s t ν.weights (fun a i => W a i z) x ∂P) =
      Real.exp (-(r * t)) * selectionFlow 0 s t ν.weights x +
        marginal (head 0 1) (selectionFlow 0 s t ν.weights) x *
          ∫ v in (0 : ℝ)..t, r * Real.exp (-(r * v)) *
            marginal (tail 0 1) (selectionFlow 0 s v ν.weights) x := by
  obtain ⟨hmean, hbase, hstep⟩ := solution_eq_mean_deliveredLaw 2 0 s hs (fun _ => r)
    (fun _ _ => hr) ν _ twoSiteOrder ω hω Ω P W hW hind
  rw [← (hmean t ht).2.2.2 x]
  have h := hstep (1 : Fin 2) (by decide) t ht x
  change ω 1 t x = Real.exp (-(r * t)) * ω 0 t x + marginal (head 0 1) (ω 0 t) x *
    ∫ v in (0 : ℝ)..t, r * Real.exp (-(r * v)) * marginal (tail 0 1) (ω 0 v) x at h
  rw [h, hbase t ht]
  congr 2
  apply intervalIntegral.integral_congr
  intro v hv
  dsimp only
  rw [hbase v ((Set.uIcc_of_le ht ▸ hv).1)]

/-- When the crossover rate vanishes, the two-site mean reduces to pure selection. -/
example (hω : ∀ k, k < 2 → IsSolution 0 s (activeRates 0 (Equiv.refl _) (fun _ => 0) k) ν (ω k))
    (hW : ∀ a i, HasLaw (W a i) (clockLaw 0) P) (t : ℝ) (ht : 0 ≤ t) (x : Haplotype 2) :
    (∫ z, gamma 0 s t ν.weights (fun a i => W a i z) x ∂P) = selectionFlow 0 s t ν.weights x := by
  simpa using twoSiteMean P s hs ν ω W hind 0 le_rfl hω (fun a i => by simpa using hW a i) t ht x

/-- With a unit crossover rate, the four expected haplotype weights sum to one at time one. -/
example (hω : ∀ k, k < 2 → IsSolution 0 s (activeRates 0 (Equiv.refl _) (fun _ => 1) k) ν (ω k))
    (hW : ∀ a i, HasLaw (W a i) (clockLaw (if i = 0 then 0 else 1)) P) :
    (∑ x : Haplotype 2, ∫ z, gamma 0 s 1 ν.weights (fun a i => W a i z) x ∂P) = 1 := by
  have h := (solution_eq_mean_deliveredLaw 2 0 s hs (fun _ => 1) (fun _ _ => zero_le_one)
    ν _ twoSiteOrder ω hω Ω P W hW hind).1 1 zero_le_one
  rw [← integral_finsetSum _ (fun x _ => h.2.1 x)]
  calc
    _ = ∫ _ : Ω, (1 : ℝ) ∂P := integral_congr_ae (h.2.2.1.mono fun z hz => hz.2)
    _ = 1 := by simp

end DomainsTest.Biology.PopulationGenetics.AncestralInitiationGraph
