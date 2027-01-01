/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Biophysics.DynamicalComplexBalance
import Domains.Biology.Biophysics.ProductFormStationary
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.NormNum

/-! # Tests for dynamical and restricted complex balance -/

namespace DomainsTest.Biology.Biophysics.DynamicalComplexBalance

open MathlibExt.Biology.Dynamics
open ComplexBalanced DynamicalComplexBalance StochasticCRNConditioned StochasticCRNErgodicity
open StochasticCRNNonExplosion SystemsBiology WantedExt.Biology.ProductFormStationaryWanted

/-- Pure immigration of one molecule per jump. -/
private def immigration : ReactionNetwork Unit Unit := ⟨fun _ _ => 0, fun _ _ => 1⟩

example : IsSimpleAndCovered immigration := by
  refine ⟨fun _ h => ?_, fun _ _ _ => Subsingleton.elim .., fun s => ?_⟩
  · exact Nat.zero_ne_one (congrFun h ())
  · exact ⟨immigration.prod (), Or.inr ⟨(), rfl⟩, Nat.zero_lt_one⟩

-- The parameter can change even though DR holds: neither complex is tested.
example : IsMassActionTrajectory immigration 1 (fun t _ => t + 1) ∧
    HasRestrictedComplexBalance immigration 1 (fun t _ => t + 1) := by
  refine ⟨⟨fun _ ht _ => add_nonneg ht zero_le_one, fun t _ => ?_⟩, ?_⟩
  · apply HasDerivAt.hasDerivWithinAt
    refine hasDerivAt_pi.mpr fun i => ?_
    simpa [ReactionNetwork.massActionField, immigration] using (hasDerivAt_id' t).add_const 1
  · rintro t ht z (⟨r, rfl⟩ | ⟨r, rfl⟩) hz <;> simp [immigration] at hz

/-- One molecule becomes two, so the product complex must now balance. -/
private def split : ReactionNetwork Unit Unit := ⟨fun _ _ => 1, fun _ _ => 2⟩

-- Checking only at time zero would miss the obstruction at time one.
example : ¬ HasRestrictedComplexBalance split 1 (fun t _ => t) := by
  intro h
  have he := h 1 zero_le_one (split.prod ()) (Or.inr ⟨(), rfl⟩) (by simp [split])
  have hne : (fun _ : Unit => (1 : ℕ)) ≠ (fun _ => 2) := fun h =>
    absurd (congrFun h ()) (by decide)
  simp [split, hne, ReactionNetwork.rate] at he

-- The diagonal correction gives 2, not 3, times the source monomial.
example : poissonDiffusion split 1 (fun _ => 3) () () = 6 := by
  norm_num [poissonDiffusion, split, ReactionNetwork.rate]

-- Removing one of each of two distinct species contributes a negative mixed entry.
example : poissonDiffusion (⟨fun _ _ => 1, fun _ _ => 0⟩ : ReactionNetwork Bool Unit)
    1 (fun _ => 1) false true = -1 := by
  norm_num [poissonDiffusion, ReactionNetwork.rate]

variable {S ρ : Type*} [Fintype S] [Fintype ρ] {N : ReactionNetwork S ρ} {κ : ρ → ℝ}

-- Full complex balance gives both the constant-path DR equalities and the old
-- stationary-measure predicate for the same weights and falling-factorial intensities.
example {c : S → ℝ} (hc : ∀ s, 0 ≤ c s) (h : N.IsComplexBalanced κ c) :
    HasRestrictedComplexBalance N κ (fun _ => c) ∧
      IsStationaryMeasure N (N.propensity κ) (poissonWeight c) := by
  refine ⟨fun _ _ z _ _ => h z, poissonWeight_nonneg hc, fun x => ?_⟩
  exact (poissonWeight_mul_sum_propensity N h x).trans
    (Finset.sum_congr (Finset.filter_congr_decidable _ (fun r => N.prod r ≤ x) _).symm
      (fun _ _ => rfl))

-- If a jump time after the observation exists almost surely, the survival guard
-- gives exactly the ordinary one-time law of the jump path.
example (M : StochasticCRN S ρ) (μ : PMF (S → ℕ)) (t : ℝ) (x : S → ℕ)
    (h : ∀ᵐ w ∂μ.toMeasure.prod M.inputMeasure, ∃ n, t < M.jumpTime w.1 w.2 n) :
    transientMass M μ t x =
      (μ.toMeasure.prod M.inputMeasure).real {w | M.path w.1 w.2 t = x} := by
  apply congrArg ENNReal.toReal
  apply MeasureTheory.measure_congr
  exact h.mono fun _ hw => and_iff_right hw

-- Marginals exhaust the probability mass, even though the path is killed at explosion.
example {M : StochasticCRN S ρ} {c₀ : S → ℝ} {hc₀ : ∀ s, 0 ≤ c₀ s} {c : ℝ → S → ℝ}
    (h : HasPoissonMarginals M hc₀ c) {t : ℝ} (ht : 0 ≤ t) :
    HasSum (transientMass M (poissonPMF hc₀) t) 1 := by
  obtain ⟨hn, he⟩ := h.2 t ht
  rw [funext he]
  exact hasSum_poissonWeight hn

end DomainsTest.Biology.Biophysics.DynamicalComplexBalance
