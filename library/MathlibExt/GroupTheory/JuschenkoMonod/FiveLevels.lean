/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.JuschenkoMonod.ClopenTower
public import Mathlib.GroupTheory.Perm.Support
import Mathlib.Tactic.FinCases

/-! # Overlapping three-cycles on five tower levels

The commutator of the right cycle with the inverse of the left cycle acts on the three
middle levels. Conjugating by the product of the left and right cycles moves this middle
cycle up; conjugating by the inverse of that product moves it down.
-/

public section

namespace MathlibExt.GroupTheory.JuschenkoMonod

/-- The product of swaps `(i j)(j k)`, rotating `i → j → k → i` for distinct indices. -/
@[expose] def cycleThree {I : Type*} [DecidableEq I] (i j k : I) : Equiv.Perm I :=
  Equiv.swap i j * Equiv.swap j k

private abbrev L := cycleThree (0 : Fin 5) 1 2
private abbrev M := cycleThree (1 : Fin 5) 2 3
private abbrev R := cycleThree (2 : Fin 5) 3 4

private theorem middle_word : R * L⁻¹ * R⁻¹ * L = M := by
  ext i
  fin_cases i <;> decide

private theorem upper_word : (L * R) * M * (L * R)⁻¹ = R := by
  ext i
  fin_cases i <;> decide

private theorem lower_word : (R⁻¹ * L⁻¹) * M * (R⁻¹ * L⁻¹)⁻¹ = L := by
  ext i
  fin_cases i <;> decide

/-- In any action of `S₅`, the two end three-cycles give the middle cycle by a commutator,
and their product and its inverse conjugate the middle cycle to the right and left cycles,
respectively. Products act right to left. -/
theorem five_level_identities {G : Type*} [Group G] (ρ : Equiv.Perm (Fin 5) →* G) :
    let A := ρ (cycleThree 0 1 2)
    let B := ρ (cycleThree 2 3 4)
    let C := ρ (cycleThree 1 2 3)
    B * A⁻¹ * B⁻¹ * A = C ∧ (A * B) * C * (A * B)⁻¹ = B ∧
      (B⁻¹ * A⁻¹) * C * (B⁻¹ * A⁻¹)⁻¹ = A := by
  exact ⟨by simpa only [map_mul, map_inv] using congrArg ρ middle_word,
    by simpa only [map_mul, map_inv] using congrArg ρ upper_word,
    by simpa only [map_mul, map_inv] using congrArg ρ lower_word⟩

/-- A permutation representation on a clopen tower with a nonempty base is faithful. -/
theorem ClopenTower.permHom_injective {X I : Type*} [TopologicalSpace X] [Finite I]
    {T : X ≃ₜ X} (t : ClopenTower T I) (hU : t.base.Nonempty) : Function.Injective t.permHom := by
  obtain ⟨x, hx⟩ := hU
  intro σ τ he
  ext i
  by_contra hn
  have h := congrArg (fun g : fullGroup T => g.val ((T ^ t.time i) x)) he
  simp only [t.permHom_level _ _ hx] at h
  exact Set.disjoint_left.mp (t.separated hn) (Set.mem_image_of_mem _ hx)
    (h ▸ Set.mem_image_of_mem _ hx)

end MathlibExt.GroupTheory.JuschenkoMonod
