/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.Chemistry.HoneycombTightBinding
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for the honeycomb nearest-neighbour tight-binding model

At nearest-neighbour distance `1` and hopping energy `2`, the tests check both sublattices,
the norm bound and self-adjointness, and adjacent, nonadjacent and diagonal compression entries
of `WantedExt.Physics.honeycomb_tightBinding`.
-/

@[expose] public section

namespace PhyslibExtTest.Chemistry.HoneycombTightBinding

open WantedExt.Physics
open PhyslibExt.Chemistry.VariationalPerturbationHuckel
open scoped lp InnerProductSpace

private noncomputable def sampleSite : Fin 3 → honeycombSites 1 :=
  ![⟨(0, 0), Or.inl ⟨0, 0, by simp⟩⟩,
    ⟨(-1, 0), Or.inr ⟨(0, 0), ⟨0, 0, by simp⟩, by simp [honeycombBond]⟩⟩,
    ⟨(3, 0), Or.inl ⟨1, 1, by ext <;> simp [Prod.smul_mk, smul_eq_mul]; ring⟩⟩]

private lemma sampleSite_injective : Function.Injective sampleSite := by
  intro i j h
  have hh := congrArg (fun v : honeycombSites 1 => (v : ℝ × ℝ).1) h
  fin_cases i <;> fin_cases j <;> first | rfl | norm_num [sampleSite] at hh

private noncomputable def sampleEmbedding : Fin 3 ↪ honeycombSites 1 :=
  ⟨sampleSite, sampleSite_injective⟩

private lemma adjacent : (honeycombGraph 1).Adj (sampleSite 0) (sampleSite 1) := by
  change sampleSite 0 ≠ sampleSite 1 ∧ _
  refine ⟨sampleSite_injective.ne (by decide), Or.inl ⟨?_, 2, ?_⟩⟩
  · exact ⟨0, 0, by simp [sampleSite]⟩
  · norm_num [sampleSite, honeycombBond]

private lemma nonadjacent : ¬(honeycombGraph 1).Adj (sampleSite 0) (sampleSite 2) := by
  rintro ⟨_, ⟨_, j, hj⟩ | ⟨_, j, hj⟩⟩
  · have h := congrArg Prod.fst hj
    fin_cases j <;> norm_num [sampleSite, honeycombBond] at h
  · have h := congrArg Prod.fst hj
    fin_cases j <;> norm_num [sampleSite, honeycombBond] at h

example : ((honeycombGraph 1).neighborSet (sampleSite 0)).ncard = 3 :=
  (honeycomb_tightBinding (by norm_num : (0 : ℝ) < 1) 2).1 (sampleSite 0)

example : ((honeycombGraph 1).neighborSet (sampleSite 1)).ncard = 3 :=
  (honeycomb_tightBinding (by norm_num : (0 : ℝ) < 1) 2).1 (sampleSite 1)

example : ∃ H : ℓ²(honeycombSites 1, ℂ) →L[ℂ] ℓ²(honeycombSites 1, ℂ),
    ‖H‖ ≤ 6 ∧ IsSelfAdjoint H ∧
    ⟪lp.single 2 (sampleSite 0) (1 : ℂ), H (lp.single 2 (sampleSite 1) 1)⟫_ℂ = -2 ∧
    ⟪lp.single 2 (sampleSite 0) (1 : ℂ), H (lp.single 2 (sampleSite 2) 1)⟫_ℂ = 0 ∧
    ⟪lp.single 2 (sampleSite 0) (1 : ℂ), H (lp.single 2 (sampleSite 0) 1)⟫_ℂ = 0 := by
  classical
  obtain ⟨_, H, _, hnorm, hself, hmatrix⟩ :=
    honeycomb_tightBinding (by norm_num : (0 : ℝ) < 1) 2
  refine ⟨H, by norm_num at hnorm; exact hnorm, hself, ?_, ?_, ?_⟩
  · simpa [huckelMatrix, SimpleGraph.adjMatrix, sampleEmbedding, adjacent] using
      hmatrix 3 sampleEmbedding 0 1
  · simpa [huckelMatrix, SimpleGraph.adjMatrix, sampleEmbedding, nonadjacent] using
      hmatrix 3 sampleEmbedding 0 2
  · simpa [huckelMatrix, SimpleGraph.adjMatrix, sampleEmbedding] using
      hmatrix 3 sampleEmbedding 0 0

end PhyslibExtTest.Chemistry.HoneycombTightBinding
