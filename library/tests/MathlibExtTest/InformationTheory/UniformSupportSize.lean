/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.UniformSupportSize
import MathlibExt.Probability.ProbabilityMassFunction.Uniform

open InformationTheory
open scoped ENNReal

-- A singleton support inside infinite alphabets: recovery need not work off the support.
example : IsRecoverableTriple (PMF.pure (7 : ℕ)) id (fun _ ↦ 0) (fun _ ↦ 0) := by
  refine ⟨?_, ?_, ?_, ⟨fun _ _ ↦ 7, ?_⟩, ⟨fun _ _ ↦ 0, fun _ _ ↦ rfl⟩,
    ⟨fun _ _ ↦ 0, fun _ _ ↦ rfl⟩⟩
  · simp only [prodJoint, PMF.pure_map, PMF.pure_bind]
  · simp only [prodJoint, PMF.pure_map, PMF.pure_bind]
  · simp only [prodJoint, PMF.pure_map, PMF.pure_bind]
  · simp

private theorem full_support (n : ℕ) [NeZero n] :
    (PMF.uniformFintype (Fin n)).support = Set.univ := by
  ext i
  simp [PMF.mem_support_iff]

-- The two variables may be identical, not just independent copies.
example (n : ℕ) [NeZero n] :
    HasTwoTripleExtension ((PMF.uniformFintype (Fin n)).map fun i ↦ (i, i)) := by
  let u := PMF.uniformFintype (Fin n)
  apply (uniformSupportSize_eq_iff_hasTwoTripleExtension _ (entropyBits_ne_top_of_finite _)
    (entropyBits_ne_top_of_finite _)).mp
  rw [PMF.map_comp, PMF.map_comp]
  change IsUniformOnFiniteSupport (u.map id) ∧ IsUniformOnFiniteSupport (u.map id) ∧ _
  rw [PMF.map_id]
  have h : IsUniformOnFiniteSupport u := by
    simp [IsUniformOnFiniteSupport, u, full_support, Nat.card_eq_fintype_card]
  exact ⟨h, h, rfl⟩

-- A fair bit and a constant have the same ambient alphabet but unequal support sizes.
example : ¬HasTwoTripleExtension ((PMF.uniformFintype (Fin 2)).map fun i ↦ (i, (0 : Fin 2))) := by
  intro h
  have he := ((uniformSupportSize_eq_iff_hasTwoTripleExtension _ (entropyBits_ne_top_of_finite _)
    (entropyBits_ne_top_of_finite _)).mpr h).2.2
  rw [PMF.map_comp, PMF.map_comp] at he
  let u := PMF.uniformFintype (Fin 2)
  change (u.map id).support.ncard = (u.map (Function.const _ (0 : Fin 2))).support.ncard at he
  rw [PMF.map_id, PMF.map_const, PMF.support_pure, Set.ncard_singleton, full_support,
    Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] at he
  exact absurd he (by decide)
