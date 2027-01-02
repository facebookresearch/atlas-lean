/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Computability.Decidability.InfinitePictureTilingSystems
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod

/-!
# Tests for tiling systems on infinite pictures

* An explicit ω-picture over `Unit`.
* With the set of all states, the one-state tiling system over `Unit` with every tile
  A-recognizes and Büchi-recognizes every ω-picture over `Unit`, and the language of all
  ω-pictures over `Unit` is A-recognizable and Büchi-recognizable.
* With the family whose one member is the set of all states, that system Muller-recognizes the
  explicit ω-picture.
* For every set of states, the tiling system over `Unit` with no tiles E-recognizes no ω-picture,
  and the empty language of ω-pictures over `Unit` is E-recognizable.
* For every tiling system and set of states, the A-recognized language is contained in the
  Büchi-recognized one.
* A two-state system over `Unit` whose runs on the explicit ω-picture take the state `true` at
  `(1, 0)`, and one of whose runs takes the state `false` at `(0, 1)`: it pins the orientation of
  the tiles.
* Over `Unit`, the labels of ω-pictures are continuous for the product of the discrete topologies.
-/

namespace CSLibExtTest.Computability.Decidability.InfinitePictureTilingSystems

open Cslib.Decidability TilingSystem

/-- The ω-picture over `Unit` with the letter `()` at every position off the border. -/
private def unitPicture : OmegaPicture Unit where
  label v := if v.1 = 0 ∨ v.2 = 0 then none else some ()
  label_border i := ⟨by simp, by simp⟩
  label_ne_none i j hi hj := by
    show (if i = 0 ∨ j = 0 then none else some ()) ≠ none
    have h : ¬(i = 0 ∨ j = 0) := by omega
    simp [h]

/-- The tiling system over `Unit` with one state and every tile. -/
private def fullSystem : TilingSystem Unit Unit where
  finite_state := inferInstance
  tiles := Set.univ
  finite_tiles := Set.finite_univ

/-- The tiling system over `Unit` with one state and no tiles. -/
private def emptySystem : TilingSystem Unit Unit where
  finite_state := inferInstance
  tiles := ∅
  finite_tiles := Set.finite_empty

/-- On every ω-picture over `Unit`, the constant labelling is a run of the full system. -/
private theorem fullSystem_isRun (p : OmegaPicture Unit) : fullSystem.IsRun p fun _ => () :=
  isRun_iff.mpr fun _ _ => Set.mem_univ _

/-- With the set of all states, the full one-state system A-recognizes every ω-picture. -/
private theorem fullSystem_aLanguage : fullSystem.aLanguage Set.univ = Set.univ :=
  Set.eq_univ_of_forall fun p =>
    mem_aLanguage_iff.mpr ⟨_, fullSystem_isRun p, fun _ => Set.mem_univ _⟩

/-- For every set of states, the system with no tiles E-recognizes no ω-picture. -/
private theorem emptySystem_eLanguage (F : Set Unit) : emptySystem.eLanguage F = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ h => by
    obtain ⟨_, hρ, _⟩ := mem_eLanguage_iff.mp h
    exact isRun_iff.mp hρ 0 0

/-- For every tiling system `A` and set `F` of states, the language A-recognized by `A` and `F` is
contained in the language they Büchi-recognize. -/
private theorem aLanguage_subset_buchiLanguage {α Q : Type*} (A : TilingSystem α Q) (F : Set Q) :
    A.aLanguage F ⊆ A.buchiLanguage F := by
  intro p hp
  obtain ⟨ρ, hρ, hF⟩ := mem_aLanguage_iff.mp hp
  refine mem_buchiLanguage_iff.mpr ⟨ρ, hρ, ?_⟩
  have h : {v | ρ v ∈ F} = Set.univ := Set.eq_univ_of_forall hF
  rw [h]
  exact Set.infinite_univ

/-- With the set of all states, the full one-state system Büchi-recognizes every ω-picture. -/
private theorem fullSystem_buchiLanguage : fullSystem.buchiLanguage Set.univ = Set.univ :=
  Set.eq_univ_of_univ_subset (fullSystem_aLanguage ▸ aLanguage_subset_buchiLanguage _ _)

/-- With the set of all states, the full system Büchi-recognizes the ω-picture `unitPicture`. -/
example : unitPicture ∈ fullSystem.buchiLanguage Set.univ :=
  fullSystem_buchiLanguage ▸ Set.mem_univ _

/-- The language of all ω-pictures over `Unit` is A-recognizable. -/
example : IsARecognizable (Set.univ : Set (OmegaPicture Unit)) :=
  isARecognizable_iff.mpr ⟨Unit, fullSystem, Set.univ, fullSystem_aLanguage⟩

/-- The language of all ω-pictures over `Unit` is Büchi-recognizable. -/
example : IsBuchiRecognizable (Set.univ : Set (OmegaPicture Unit)) :=
  isBuchiRecognizable_iff.mpr ⟨Unit, fullSystem, Set.univ, fullSystem_buchiLanguage⟩

/-- The empty language of ω-pictures over `Unit` is E-recognizable. -/
example : IsERecognizable (∅ : Set (OmegaPicture Unit)) :=
  isERecognizable_iff.mpr ⟨Unit, emptySystem, Set.univ, emptySystem_eLanguage _⟩

/-- With the family whose one member is the set of all states, the full system Muller-recognizes the
ω-picture `unitPicture`. -/
example : unitPicture ∈ fullSystem.mullerLanguage {Set.univ} := by
  refine mem_mullerLanguage_iff.mpr ⟨_, fullSystem_isRun unitPicture, ?_⟩
  have h : {q : Unit | ((fun _ : ℕ × ℕ => ()) ⁻¹' {q}).Infinite} = Set.univ :=
    Set.eq_univ_of_forall fun _ => by simpa using Set.infinite_univ
  rw [h]
  exact Set.mem_singleton _

/-- The tiling system over `Unit` with states `Bool` that has every tile except those with the
border letter at both bottom corners, letters at both top corners and the state `false` at the
bottom-left corner. -/
private def bottomRowTrue : TilingSystem Unit Bool where
  finite_state := inferInstance
  tiles := {t | ¬(t.1.1 = none ∧ t.2.1.1 = none ∧ t.2.2.1.1 = some () ∧ t.2.2.2.1 = some () ∧
    t.1.2 = false)}
  finite_tiles := Set.toFinite _

-- The block at `(1, 0)` has the border letter at its bottom corners and letters at its top
-- corners.
/-- Every run of `bottomRowTrue` on `unitPicture` takes the state `true` at `(1, 0)`. -/
example (ρ : ℕ × ℕ → Bool) (h : bottomRowTrue.IsRun unitPicture ρ) : ρ (1, 0) = true := by
  simpa [bottomRowTrue, unitPicture] using isRun_iff.mp h 1 0

-- On the left column the border letters sit at the left corners of the blocks, not at their
-- bottom corners.
/-- Some run of `bottomRowTrue` on `unitPicture` takes the state `false` at `(0, 1)`. -/
example : ∃ ρ, bottomRowTrue.IsRun unitPicture ρ ∧ ρ (0, 1) = false := by
  refine ⟨fun v => decide (v ≠ (0, 1)), isRun_iff.mpr fun i j => ?_, by decide⟩
  simp only [bottomRowTrue, Set.mem_ofPred_eq]
  rintro ⟨-, h2, -, -, h5⟩
  have hij : i = 0 ∧ j = 1 := by simpa using h5
  obtain ⟨rfl, rfl⟩ := hij
  simp [unitPicture] at h2

/-- The labels of ω-pictures over `Unit` depend continuously on the picture, for the product of the
discrete topologies on `Option Unit`. -/
example : @Continuous _ _ _ (@Pi.topologicalSpace (ℕ × ℕ) (fun _ => Option Unit) fun _ => ⊥)
    (OmegaPicture.label (α := Unit)) :=
  continuous_induced_dom

end CSLibExtTest.Computability.Decidability.InfinitePictureTilingSystems
