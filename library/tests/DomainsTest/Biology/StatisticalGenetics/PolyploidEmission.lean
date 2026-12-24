/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.StatisticalGenetics.PolyploidEmission
import Mathlib.Tactic.NormNum
import Mathlib.Data.Fin.VecNotation

/-! # Tests for polyploid emissions -/

open WantedExt.Biology.PolyploidEmissionWanted

-- A double occurrence counts twice, and a balanced tetraploid gives fair reads.
example : alleleDosage 4 ![true, false, true, false] = 2 := by decide

example : readLikelihood 4 0 1 1 2 = 1 / 2 := by
  norm_num [readLikelihood, readProbability, Nat.choose]

-- Without reads the likelihood is flat, even at the endpoints of the error rates.
example (K : ℕ) (hK : 0 < K) (ε δ : ℝ) (hε : ε ∈ Set.Icc 0 1) (hδ : δ ∈ Set.Icc 0 1)
    (d : Fin (K + 1)) :
    (dosage_and_read_count_likelihoods.{0, 0, 0, 0, 0} K hK ε δ hε hδ).val d
      (readLikelihood K δ 0 0) = 1 := by
  have h : readLikelihood K δ 0 0 = fun _ => 1 := by
    funext y
    simp [readLikelihood]
  rw [h]
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hmissing⟩ :=
    (dosage_and_read_count_likelihoods.{0, 0, 0, 0, 0} K hK ε δ hε hδ).property.1 d
  exact hmissing

-- At total dosage error, the true dosage gets no mass; each alternative gets a quarter.
example : dosageError 4 1 2 2 = 0 ∧ dosageError 4 1 2 3 = 1 / 4 := by
  norm_num [dosageError]

-- With one hidden bit copied to both markers, the marginal gives no mass to disagreement.
example (p : PMF Bool) :
    ∃ P : PMF ((Fin 1 → Bool) × (Fin 1 → Fin 2 → Bool)), ∀ a b : Bool,
      (∑ s, (P (s, fun _ => ![a, b])).toReal) = if a = b then (p a).toReal else 0 := by
  obtain ⟨_, _, _, P, _, _, h⟩ := jointObservationLaw (N := 1) (T := 2)
    (fun _ => p) (fun _ s _ => PMF.pure s)
  refine ⟨P, fun a b => ?_⟩
  rw [h]
  cases a <;> cases b <;>
    simp [Fin.prod_univ_two, PMF.pure_apply]
