/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Omics.DomainSpecificSpatialTopography
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Tests for domain-specific spatial topography -/

namespace Domains.Biology.Omics.DomainSpecificSpatialTopography

example {tissue : Set (ℝ × ℝ)} {G : ℕ} (h : tissue.Nonempty) : IsEmpty (Model tissue 0 G) := by
  obtain ⟨x, hx⟩ := h
  exact ⟨fun m => Fin.elim0 (m.oneHot x hx).exists.choose⟩

-- The cover condition is imposed on the tissue, not on every point in the plane.
example : ∃ m : Model ({(0, 0)} : Set (ℝ × ℝ)) 1 1, (1, 0) ∉ m.region 0 := by
  refine ⟨{ region := fun _ => {(0, 0)}
            oneHot := fun _ hx => ⟨0, hx, fun _ _ => Subsingleton.elim _ _⟩
            depth := fun _ _ => 0
            depth_contDiff := fun _ => contDiff_const
            slope := fun _ _ => 0
            intercept := fun _ _ => 0 }, ?_⟩
  norm_num

private abbrev Plane := (Set.univ : Set (ℝ × ℝ))

-- Two adjacent half-planes use different coordinate axes. The second gene has slope −1 and
-- intercept 7 + shift, and uses precisely the first gene's assignment.
private noncomputable def halfPlanes (shift : ℝ) : Model Plane 2 2 where
  region p := {x | (if x.1 < 0 then (0 : Fin 2) else 1) = p}
  oneHot x _ := ⟨_, rfl, fun _ h => h.symm⟩
  depth p := if p = 0 then Prod.fst else Prod.snd
  depth_contDiff p := by
    by_cases h : p = 0 <;> simp [h, contDiff_fst, contDiff_snd]
  slope _ g := if g = 0 then 2 else -1
  intercept _ g := (if g = 0 then 3 else 7) + shift

private def leftSpot : Plane := ⟨(-1, 4), Set.mem_univ _⟩
private def boundarySpot : Plane := ⟨(0, 4), Set.mem_univ _⟩

private theorem left_values (shift : ℝ) (g : Fin 2) :
    (halfPlanes shift).expression g leftSpot =
      (if g = 0 then 1 else 8) + shift := by
  rw [(halfPlanes shift).expression_of_mem g leftSpot 0 (by
    change (if (-1 : ℝ) < 0 then (0 : Fin 2) else 1) = 0
    norm_num)]
  by_cases h : g = 0 <;> simp [Model.piece, halfPlanes, leftSpot, h] <;> ring

private theorem boundary_values (shift : ℝ) (g : Fin 2) :
    (halfPlanes shift).expression g boundarySpot =
      (if g = 0 then 11 else 3) + shift := by
  rw [(halfPlanes shift).expression_of_mem g boundarySpot 1 (by
    change (if (0 : ℝ) < 0 then (0 : Fin 2) else 1) = 1
    norm_num)]
  by_cases h : g = 0 <;> simp [Model.piece, halfPlanes, boundarySpot, h] <;> ring

-- Repeated location indices remain two observations; neither product is an average.
example (m : Model Plane 2 2) (law : ℝ → PMF ℕ) (x : Plane) (k : ℕ) :
    (Observations.mk (fun _ : Fin 2 => x) (fun _ (_ : Fin 2) => k)).likelihood (fun _ => law) m =
      ((law (m.expression 0 x) k).toReal * (law (m.expression 1 x) k).toReal) ^ 2 := by
  simp [Observations.likelihood, Fin.prod_univ_two]
  ring

-- The two rows have the same expression at the same location. Each row's law places all
-- its mass on its own count; using the first law twice would instead give likelihood zero.
example (m : Model Plane 2 2) (x : Plane) :
    let a : Observations Plane 2 2 := ⟨fun _ => x, fun i _ => i.val⟩
    a.likelihood (fun i _ => PMF.pure i.val) m = 1 ∧
      a.likelihood (fun _ _ => PMF.pure 0) m = 0 := by
  norm_num [Observations.likelihood, Fin.prod_univ_two, PMF.pure_apply]

example {tissue : Set (ℝ × ℝ)} {P G : ℕ} (a : Observations tissue 0 G)
    (m : Model tissue P G) (law : Fin 0 → ℝ → PMF ℕ) :
    a.likelihood law m = 1 ∧ a.logLikelihood law m = 0 ∧ IsMaximumLikelihood a law m := by
  simp [Observations.likelihood, Observations.logLikelihood, IsMaximumLikelihood, isMaxOn_univ_iff]

example {tissue : Set (ℝ × ℝ)} {P N : ℕ} (a : Observations tissue N 0)
    (m : Model tissue P 0) (law : Fin N → ℝ → PMF ℕ) :
    a.likelihood law m = 1 ∧ a.logLikelihood law m = 0 := by
  simp [Observations.likelihood, Observations.logLikelihood]

-- The count masses for the same observation change only when expression crosses the threshold
-- between z < 10 and z ≥ 10, in either direction.
private noncomputable def thresholdLaw (_ : Fin 2) (z : ℝ) : PMF ℕ :=
  PMF.pure (if 10 ≤ z then 1 else 0)

private def sample : Observations Plane 2 2 where
  spot i := if i = 0 then leftSpot else boundarySpot
  count i g := if i = 1 ∧ g = 0 then 1 else 0

private theorem fits_sample : sample.likelihood thresholdLaw (halfPlanes 0) = 1 := by
  norm_num [Observations.likelihood, sample, Fin.prod_univ_two, thresholdLaw,
    left_values, boundary_values, PMF.pure_apply]

-- Exactly one of the four observations becomes impossible after changing just the intercepts.
private theorem misses_sample : sample.likelihood thresholdLaw (halfPlanes (-2)) = 0 := by
  norm_num [Observations.likelihood, sample, Fin.prod_univ_two, thresholdLaw,
    left_values, boundary_values, PMF.pure_apply]

example : sample.logLikelihood thresholdLaw (halfPlanes (-2)) = ⊥ ∧
    sample.logLikelihood thresholdLaw (halfPlanes 0) = 0 := by
  simp [Observations.logLikelihood_eq_log, misses_sample, fits_sample]

example : ¬ IsMaximumLikelihood sample thresholdLaw (halfPlanes (-2)) := by
  intro h
  have hc := (isMaxOn_univ_iff.mp h) (halfPlanes 0)
  rw [misses_sample, fits_sample] at hc
  exact (not_le_of_gt zero_lt_one) hc

example : IsMaximumLikelihood sample thresholdLaw (halfPlanes 0) := by
  apply isMaxOn_univ_iff.mpr
  intro other
  rw [fits_sample]
  exact (sample.likelihood_mem_unitInterval thresholdLaw other).2

-- Positive mass need not be one: four entries of mass one half give a negative finite log.
private noncomputable def fairCount : PMF ℕ :=
  PMF.ofFinset (fun k => if k ∈ ({0, 1} : Finset ℕ) then ENNReal.ofReal (1 / 2) else 0)
    {0, 1} (by norm_num [← ENNReal.ofReal_add]) (fun _ hk => ite_eq_right hk)

example (m : Model Plane 2 2) :
    sample.likelihood (fun _ _ => fairCount) m = 1 / 16 ∧
      sample.logLikelihood (fun _ _ => fairCount) m = (Real.log (1 / 16) : EReal) := by
  have hL : sample.likelihood (fun _ _ => fairCount) m = 1 / 16 := by
    norm_num [Observations.likelihood, sample, Fin.prod_univ_two, fairCount, PMF.ofFinset_apply]
  exact ⟨hL, by rw [sample.logLikelihood_eq_log, hL, ENNReal.log_ofReal_of_pos (by norm_num)]⟩

end Domains.Biology.Omics.DomainSpecificSpatialTopography
