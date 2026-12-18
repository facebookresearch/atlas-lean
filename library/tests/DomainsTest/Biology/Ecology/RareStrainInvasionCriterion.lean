/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Ecology.RareStrainInvasionCriterion
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-! # Tests for the rare-strain invasion criterion

A single coordinate and no chemicals leave a zero-dimensional resident system. Its equilibrium
satisfies the hypotheses without any stability assumptions. Test both strict implications and
what the theorem still supplies at equality.
-/

namespace DomainsTest.Biology.Ecology.RareStrainInvasionCriterion

open Filter Topology Set
open scoped Manifold
open Domains.Biology.Ecology.ConsumerResourceInvasion
open WantedExt.Biology.RareStrainInvasionWanted

-- Every curve in the empty coordinate space is constant.
private lemma empty_stable {J : Type*} [Fintype J] [IsEmpty J] (f : (J → ℝ) → J → ℝ)
    {A : Set (J → ℝ)} (hp : (0 : J → ℝ) ∈ A) : IsLocallyAsymptoticallyStableOn f A 0 := by
  refine ⟨hp, Subsingleton.elim _ _, ?_, 1, zero_lt_one, ?_⟩
  · intro ε hε
    refine ⟨1, zero_lt_one, ?_⟩
    intro T _ u _ _ _ t _
    simpa [Subsingleton.elim (u t) 0] using hε
  · intro y _ _
    refine ⟨⟨fun _ => y, rfl, ?_⟩, ?_⟩
    · intro t _
      have hd : HasDerivAt (fun _ : ℝ => y) (f y) t := by
        rw [Subsingleton.elim (f y) 0]
        exact hasDerivAt_const t y
      exact hd.hasDerivWithinAt.hasFDerivWithinAt.hasMFDerivWithinAt
    · intro u _ _
      rw [Subsingleton.elim u (fun _ => 0)]
      exact tendsto_const_nhds

-- An eigenvector would have to be nonzero in a space with only the zero vector.
private lemma empty_hyperbolic {J : Type*} [Fintype J] [DecidableEq J] [IsEmpty J]
    (f : (J → ℝ) → J → ℝ) : IsHyperbolic f 0 := by
  intro μ hμ
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  exact False.elim (hv.2 (Subsingleton.elim v 0))

private abbrev scalarField (a : ℝ) : State 1 0 → State 1 0 :=
  consumerResourceField (fun _ _ => a) (fun _ => 1) (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)

-- Both stability hypotheses are witnessed on the same empty resident space for every scalar rate.
private lemma scalar_cases (a : ℝ) : scalarField a 0 = 0 ∧
    (1 < a → ¬ IsLyapunovStableOn (scalarField a) (admissibleStates 1 0) 0) ∧
    (a < 1 → IsLocallyAsymptoticallyStableOn (scalarField a) (admissibleStates 1 0) 0) := by
  let : IsEmpty {i : Fin 1 // i ≠ 0} := ⟨fun i => i.property (Subsingleton.elim _ _)⟩
  have hz : boundaryState (m := 0) (0 : Fin 1) 0 = 0 := by
    ext (i | i)
    · simp [boundaryState, Subsingleton.elim i 0]
    · exact i.elim0
  simpa only [hz] using rareStrain_invasion_criterion 1 0 0 (fun _ _ => a) (fun _ => 1)
    (fun i => Fin.elim0 i) (fun i => Fin.elim0 i) (fun _ => zero_lt_one) (fun _ => contDiff_const)
    (fun i => i.elim0) (fun i => i.elim0) 0
    (empty_stable _ (fun i => isEmptyElim i)) (empty_hyperbolic _)

-- Stability here is relative to the half-line, not to the two-sided real line.
example : ¬ IsLyapunovStableOn (scalarField 2) (admissibleStates 1 0) 0 :=
  (scalar_cases 2).2.1 (by norm_num)

example : IsLocallyAsymptoticallyStableOn (scalarField 0) (admissibleStates 1 0) 0 :=
  (scalar_cases 0).2.2 zero_lt_one

-- Neither strict hypothesis holds at equality; the equilibrium conclusion still applies.
example : scalarField 1 0 = 0 := (scalar_cases 1).1

end DomainsTest.Biology.Ecology.RareStrainInvasionCriterion
