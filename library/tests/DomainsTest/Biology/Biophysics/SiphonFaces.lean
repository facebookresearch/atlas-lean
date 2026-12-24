/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Biophysics.SiphonFaces
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

set_option autoImplicit false

/-!
# Checks for boundary steady states on siphon faces

For the reversible reaction `A ⇌ B` with unit rate constants: `{A, B}` is a siphon; `{A}` and the
empty set are not siphons; the positive point `(1, 1)` is a steady state; the zero set of the
boundary steady state `(0, 0)` is the siphon `{A, B}`; and `(1, 0)` is not a boundary steady
state. For the initial point `(1, 1)`: the face of the empty set is the whole stoichiometric
compatibility class, `(2, 0)` lies on the face of `{B}`, and the face of `{A, B}` is empty.
-/

open MathlibExt.Biology.Dynamics.ComplexBalanced
open WantedExt.Biology.Biophysics.SiphonPrimeDecompositionWanted
open Domains.Biology.Biophysics.SiphonFaces

namespace DomainsTest.Biology.Biophysics.SiphonFaces

-- The reversible reaction `A ⇌ B` on the species `A = 0`, `B = 1`: reaction `r` turns one molecule
-- of species `r` into one molecule of species `r + 1`, so reaction `0` is `A → B` and reaction `1`
-- is `B → A`.
private def reversibleAB : ReactionNetwork (Fin 2) (Fin 2) where
  src r := Pi.single r 1
  prod r := Pi.single (r + 1) 1

-- Unit rate constants.
local notation "unitRates" => fun _ : Fin 2 => (1 : ℝ)

/-- `{A, B}` is a siphon. -/
example : IsSiphon reversibleAB Finset.univ :=
  ⟨Finset.univ_nonempty, fun z _ r _ => by
    fin_cases r <;> simp [reversibleAB]⟩

/-- `{A}` is not a siphon. -/
example : ¬ IsSiphon reversibleAB {0} := by
  rintro ⟨-, h⟩
  obtain ⟨a, ha, hpos⟩ := h 0 (Finset.mem_singleton_self 0) 1 (by simp [reversibleAB])
  rw [Finset.mem_singleton] at ha
  subst ha
  simp [reversibleAB] at hpos

/-- The empty set is not a siphon. -/
example : ¬ IsSiphon reversibleAB ∅ := fun h => Finset.not_nonempty_empty h.1

/-- The positive point `(1, 1)` is a steady state. -/
example : reversibleAB.massActionField unitRates ![1, 1] = 0 := by
  funext s
  fin_cases s <;> simp [ReactionNetwork.massActionField, reversibleAB, Fin.sum_univ_two]

/-- The zero set of the boundary steady state `(0, 0)` is the siphon `{A, B}`. -/
example : IsSiphon reversibleAB (Finset.univ.filter fun s => (0 : Fin 2 → ℝ) s = 0) := by
  refine (boundary_steady_states_on_siphon_faces reversibleAB (k := unitRates)
    fun _ => one_pos).2.1 0
    (fun _ => le_rfl) ⟨0, rfl⟩ ?_
  funext s
  fin_cases s <;> simp [ReactionNetwork.massActionField, reversibleAB, Fin.sum_univ_two]

-- `A ⇌ B` is strongly connected, and both species occur.
private theorem reversibleAB_connected_occurs :
    IsStronglyConnected reversibleAB ∧ AllSpeciesOccur reversibleAB := by
  refine ⟨fun y hy y' hy' => ?_, fun s => ⟨s, by fin_cases s <;> simp [reversibleAB]⟩⟩
  -- The two complexes `A` and `B` react to each other.
  have hAB : reversibleAB.Reacts (Pi.single 0 1) (Pi.single 1 1) := ⟨0, rfl, rfl⟩
  have hBA : reversibleAB.Reacts (Pi.single 1 1) (Pi.single 0 1) := ⟨1, rfl, rfl⟩
  have hc : ∀ y ∈ reversibleAB.complexes, y = Pi.single 0 1 ∨ y = Pi.single 1 1 := by
    rintro y (⟨r, rfl⟩ | ⟨r, rfl⟩) <;> fin_cases r <;> decide
  rcases hc y hy with rfl | rfl <;> rcases hc y' hy' with rfl | rfl
  · exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.single hAB
  · exact Relation.ReflTransGen.single hBA
  · exact Relation.ReflTransGen.refl

/-- `(1, 0)` is not a boundary steady state. -/
example : ¬ ((∃ s, (![1, 0] : Fin 2 → ℝ) s = 0) ∧
    reversibleAB.massActionField unitRates ![1, 0] = 0) := by
  rw [(boundary_steady_states_on_siphon_faces reversibleAB (k := unitRates) fun _ => one_pos).2.2
    reversibleAB_connected_occurs.1 reversibleAB_connected_occurs.2 ![1, 0]
    fun s => by fin_cases s <;> simp]
  rintro ⟨-, h⟩
  obtain ⟨a, ha, hpos⟩ := h 1 (by simp) 0 (by simp [reversibleAB])
  fin_cases a <;> simp [reversibleAB] at ha hpos

/-! ### Faces of a stoichiometric compatibility class -/

/-- For the initial point `(1, 1)`, the face of the empty set is the whole stoichiometric
compatibility class. -/
example : compatibilityFace reversibleAB ![1, 1] ∅ =
    reversibleAB.stoichiometricCompatibilityClass ![1, 1] := by
  ext c
  simp [compatibilityFace]

/-- For the initial point `(1, 1)`, `(2, 0)` lies on the face of `{B}`. -/
example : ![2, 0] ∈ compatibilityFace reversibleAB ![1, 1] {1} := by
  -- `(2, 0)` differs from `(1, 1)` by the reaction vector of `B → A`.
  refine ⟨⟨fun s => by fin_cases s <;> norm_num, Submodule.subset_span ⟨1, ?_⟩⟩, ?_⟩
  · have h11 : (1 + 1 : Fin 2) = 0 := rfl
    funext s
    fin_cases s <;> norm_num [reversibleAB, h11]
  · simp

/-- For the initial point `(1, 1)`, the face of the siphon `{A, B}` is empty. -/
example : compatibilityFace reversibleAB ![1, 1] Finset.univ = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun c hc => ?_
  have hc0 : c = 0 := funext fun s => hc.2 s (Finset.mem_univ s)
  -- The total concentration vanishes on the stoichiometric subspace.
  let total : (Fin 2 → ℝ) →ₗ[ℝ] ℝ :=
    LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0 + LinearMap.proj 1
  have hle : reversibleAB.stoichiometricSubspace ≤ LinearMap.ker total :=
    Submodule.span_le.mpr fun v ⟨r, hr⟩ => by
      subst hr
      fin_cases r <;> simp [total, reversibleAB]
  have h := hle hc.1.2
  rw [hc0, LinearMap.mem_ker] at h
  norm_num [total] at h

end DomainsTest.Biology.Biophysics.SiphonFaces
