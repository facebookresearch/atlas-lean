/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.EarthScience.ObservationFootprint
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

/-!
# Checks for observation footprints
-/

open MeasureTheory WantedExt.EarthScience.ObservationFootprint WantedExt.EarthScience.SpatialSupport

-- Concentrations 2 and 6 in volumes 1 and 3 give 5, not the unweighted mean 4.
example :
    let Z : Fin 2 → Unit → ℝ := fun j _ => ![2, 6] j
    let v : Fin 2 → ℝ := ![1, 3]
    let a := fun j => v j / ∑ k, v k
    ∃ (h : IsObservationSupport Set.univ (id : Fin 2 → Fin 2) a) (o : Observation Set.univ Z),
      o.footprint = .finite id a h ∧ o.value () = 5 := by
  intro Z v a
  obtain ⟨h, hval⟩ := (spatialSupport Set.univ Z).2.2.2 2 id v (fun _ => Set.mem_univ _)
    (by norm_num [v, Fin.forall_fin_two]) (by norm_num [v, Fin.sum_univ_two])
  refine ⟨h, ⟨0, "mg/L", .finite id a h, fun _ => 5, ?_⟩, rfl, rfl⟩
  change (fun _ : Unit => (5 : ℝ)) = supportedValue id a Z
  rw [hval]
  funext
  norm_num [Fin.sum_univ_two, Z, v]

-- An integrable field gives the normalised integral, with no quadrature grid.
example {S : Type*} [MeasureSpace S] (p : S) (B : Set S) (h₀ : 0 < volume B)
    (hfin : volume B < ⊤) (Z : S → ℝ) (hZ : IntegrableOn Z B) :
    ∃ o : Observation Set.univ (fun s (_ : Unit) => Z s),
      o.footprint = .block B (Set.subset_univ B) h₀ hfin ∧
      o.value () = (volume.real B)⁻¹ * ∫ s in B, Z s := by
  refine ⟨⟨p, "mg/L", .block B (Set.subset_univ B) h₀ hfin, fun _ => ⨍ s in B, Z s,
    fun _ => ⟨hZ, rfl⟩⟩, rfl, ?_⟩
  exact setAverage_eq volume Z B

example {Z : ℝ × ℝ → Unit → ℝ} (i j : Observation Set.univ Z)
    (hi : i.location = (1, 2)) (hj : j.location = (4, 0)) : i.lag j = (3, -2) := by
  ext <;> norm_num [Observation.lag, hi, hj]
