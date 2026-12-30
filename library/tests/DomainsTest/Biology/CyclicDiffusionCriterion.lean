/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.CyclicDiffusionCriterion
import Mathlib.Tactic.NormNum

/-!
# Tests for the cyclic diffusion criterion

The point masses below test the rate calculations, not stationarity. Unit diffusion and
identity environmental covariance make the correction half a unit. Changing one cyclic
rate crosses both strict signs and the equality case.
-/

noncomputable section

namespace DomainsTest.Biology.CyclicDiffusionCriterion

open WantedExt.Biology.StochasticRockPaperScissorsWanted
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

private def laws (i : Fin 3) : ProbabilityMeasure State :=
  ⟨Measure.dirac (Pi.single i 1), inferInstance⟩

private def rates (a : ℝ) : KolmogorovData where
  f i x := 1 / 2 + (![a * (x 1 : ℝ) - x 2, (x 2 : ℝ) - x 0, (x 0 : ℝ) - x 1] : Ambient) i
  g _ _ := 1
  Γ := 1

private theorem signed (a : ℝ) : dichotomyProd (rates a) laws = a - 1 := by
  have he (i j : Fin 3) : invasionRate (rates a) (laws i) j =
      correctedGrowth (rates a) j (Pi.single i 1) := integral_dirac _ _
  simp only [dichotomyProd, he]
  norm_num [correctedGrowth, rates,
    WantedExt.Biology.StochasticRockPaperScissorsWanted.covariance]
  ring

example : 0 < dichotomyProd (rates 2) laws := by rw [signed]; norm_num
example : dichotomyProd (rates 1) laws = 0 := by rw [signed]; norm_num
example : dichotomyProd (rates (1 / 2)) laws < 0 := by rw [signed]; norm_num

-- An absent coordinate raised to power zero does not make the product vanish.
example : product ![0, 1, 0] ![0, 2, 0] = 2 := by
  norm_num [product, Fin.prod_univ_three]

private def decay : Trajectory :=
  ⟨fun t _ => (Real.exp (-(t : ℝ))).toNNReal, by fun_prop⟩

example : rareSpeciesRate decay = -1 := by
  unfold rareSpeciesRate
  refine (limsup_congr (v := fun _ => (-1 : EReal)) ?_).trans (limsup_const _)
  filter_upwards [eventually_gt_atTop 0] with t ht
  simp [decay, Real.coe_toNNReal _ (Real.exp_pos _).le, neg_div,
    div_self (NNReal.coe_pos.mpr ht).ne']

variable (d : KolmogorovData) (P : Kernel State Trajectory) (μ : Fin 3 → ProbabilityMeasure State)
    (hd : StandingAssumptions d) (hp : IsKolmogorovDiffusion d P)
    (ha : IsRockPaperScissorsTypeA d P μ)

include hd hp ha in
example (hs : 0 < dichotomyProd d μ) (x y : State) (hx : x ∈ interiorStates)
    (hy : y ∈ interiorStates) : ∃ π : ProbabilityMeasure State,
    (∀ᵐ ω ∂P x, Tendsto (occupationMeasure ω) atTop (𝓝 π)) ∧
    Tendsto (fun t => etvDist (transition P t y) (π : Measure State)) atTop (𝓝 0) := by
  obtain ⟨π, _, _, _, h⟩ := (persistence_criterion d P μ hd hp ha).1 hs
  exact ⟨π, (h x hx).1, (h y hy).2⟩

include hd hp ha in
example (hs : dichotomyProd d μ < 0) {x : State} (hx : x ∈ interiorStates) :
    ∀ᵐ ω ∂P x, rareSpeciesRate ω < 0 ∧
      ∀ ν, MapClusterPt ν atTop (occupationMeasure ω) → InAxisConvexHull μ ν := by
  filter_upwards [(persistence_criterion d P μ hd hp ha).2 hs x hx] with ω h using h.symm

end DomainsTest.Biology.CyclicDiffusionCriterion
