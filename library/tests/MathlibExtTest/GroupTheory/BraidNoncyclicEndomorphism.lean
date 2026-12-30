/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.BraidNoncyclicEndomorphism
import MathlibExt.GroupTheory.BraidEndomorphism.BinaryLinking

open MathlibExt.GroupTheory.BraidGroupShared (BraidGroup)
open MathlibExt.GroupTheory.BraidGroupEndomorphismsKourovka14Problem102Wanted
open CoxeterMatrix.ArtinGroup.Braid

-- Check the threshold and the contrapositive at six strands.
example (f : BraidGroup 5 →* BraidGroup 5) (h : ¬ Function.Injective f) : IsCyclic f.range := by
  by_contra hn
  exact braidNonInjectiveNoncyclicEndomorphism_refuted ⟨5, by decide, f, h, hn⟩

example (f : BraidGroup 6 →* BraidGroup 6) (h : ¬ IsCyclic f.range) : Function.Injective f := by
  by_contra hn
  exact braidNonInjectiveNoncyclicEndomorphism_refuted ⟨6, by decide, f, hn, h⟩

local notation "σ" => CoxeterMatrix.ArtinGroup.of (CoxeterMatrix.A 4)

-- Reduction of the first Burau block exchanges the first two coordinates.
example : (Int.castRingHom (ZMod 2)).mapMatrix (burau 4 (σ 0)) 0 1 = 1 := by
  rw [burau_mod_two, strand_of]
  decide

-- The second generator takes the first adjacent pair to a nonadjacent pair.
example : link (σ 1 * (σ 0) ^ 2 * (σ 1)⁻¹) 0 2 = 1 := by
  have hp : strand 4 ((σ 0) ^ 2) = 1 := by simp [sq]
  have h := link_conj (σ 1) hp 0 1
  rw [strand_of, link_sq] at h
  exact h.trans (by decide)

-- The pure square is invisible to strand permutations, but not to binary linking.
example : strand 4 ((σ 0) ^ 2) = 1 ∧ link ((σ 0) ^ 2) ≠ link (1 : BraidGroup 5) := by
  have hz : link (1 : BraidGroup 5) = 0 := by
    simpa using (link_mul (map_one (strand 4)) (map_one (strand 4))).symm
  refine ⟨by simp [sq], ?_⟩
  rw [link_sq, hz]
  intro he
  have h := congrArg (fun A : Matrix (Fin 5) (Fin 5) (ZMod 2) => A 0 1) he
  exact (by decide : edge (0 : Fin 5) 1 0 1 ≠ 0) h

-- In even dimension the nonzero shear changes a crossing coefficient but squares to one.
example (A : Matrix (Fin 6) (Fin 6) (ZMod 2)) :
    shear 1 (edge (0 : Fin 6) 1) 0 2 = 1 ∧ shear 1 (shear 1 A) = A := by
  exact ⟨by decide, shear_twice (by rw [Fintype.card_fin]; exact ⟨3, rfl⟩) _ _⟩
