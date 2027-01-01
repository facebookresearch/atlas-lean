/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Computability.Automata.Transducers.InputPreserving
import Mathlib.Data.Fin.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic

/-! # Tests for antimorphic permutations and input-preserving transducers -/

namespace Cslib.Automata

private abbrev Word := FreeMonoid (Fin 2)
private abbrev Label := Word × Word

/-! ### Morphic and antimorphic permutations -/

-- The morphic extension of the permutation `0 ↔ 1` maps `001` to `110`.
example : morphicExtension (Equiv.swap (0 : Fin 2) 1) (FreeMonoid.ofList [0, 0, 1]) =
    FreeMonoid.ofList [1, 1, 0] :=
  rfl

-- The antimorphic extension of the same swap maps `001` to `011`, the reversal of `110`.
example : antimorphicExtension (Equiv.swap (0 : Fin 2) 1) (FreeMonoid.ofList [0, 0, 1]) =
    FreeMonoid.ofList [0, 1, 1] :=
  rfl

-- Watson–Crick complementation: with `A, C, G, T` encoded as `0, 1, 2, 3` and the involution
-- `A ↔ T`, `C ↔ G`, the antimorphic extension maps `ACG` to `CGT`.
example : antimorphicExtension ⇑(Equiv.swap (0 : Fin 4) 3 * Equiv.swap (1 : Fin 4) 2)
    (FreeMonoid.ofList [0, 1, 2]) = FreeMonoid.ofList [1, 2, 3] :=
  rfl

-- The morphic extension satisfies `θ(uv) = θ(u)θ(v)`.
example {α : Type*} (θ : α → α) (u v : FreeMonoid α) :
    morphicExtension θ (u * v) = morphicExtension θ u * morphicExtension θ v := by
  simp [morphicExtension]

-- The antimorphic extension satisfies `θ(uv) = θ(v)θ(u)`.
example {α : Type*} (θ : α → α) (u v : FreeMonoid α) :
    antimorphicExtension θ (u * v) = antimorphicExtension θ v * antimorphicExtension θ u := by
  simp [antimorphicExtension, star_mul]

-- The antimorphic extension of the identity is the mirror image.
example {α : Type*} (w : FreeMonoid α) :
    antimorphicExtension id w = FreeMonoid.ofList (FreeMonoid.toList w).reverse := by
  simp [antimorphicExtension]
  rfl

/-! ### A transducer with no final state -/

private def silentAut : NA.FinAcc (Fin 1) Label where
  Tr _ _ _ := False
  start := {0}
  accept := ∅

private def silent : WordTransducer (Fin 1) (Fin 2) (Fin 2) where
  automaton := silentAut
  unique_start := ⟨0, rfl, fun _ h ↦ h⟩
  finite_edges := Set.finite_empty.subset fun _ h ↦ h.elim

private theorem silent_realized (x : Word) : silent.realized x = ∅ := by
  ext y
  simp only [Set.mem_empty_iff_false, iff_false]
  rw [WordTransducer.mem_realized_iff]
  rintro ⟨_, _, _, ht, _⟩
  exact ht

-- A transducer that realizes nothing is `θ`-input-altering for every `θ` ...
example (θ : Word → Word) : silent.IsInputAltering θ := by
  intro w _
  simp [silent_realized]

-- ... and not input-preserving, since a nonempty word has no output.
example : ¬ silent.IsInputPreserving (morphicExtension id) := by
  intro h
  have := h (FreeMonoid.of 0) (by simp)
  simp [silent_realized] at this

-- Every language has the properties that it describes.
example (L : Set Word) : L ∈ silent.alteringProperty := by
  simp [WordTransducer.alteringProperty, silent_realized]

example (L : Set Word) : L ∈ silent.preservingProperty := by
  simp [WordTransducer.preservingProperty, silent_realized]

/-! ### The copying transducer -/

private def copyAut : NA.FinAcc (Fin 1) Label where
  Tr _ l _ := ∃ a, l = (FreeMonoid.of a, FreeMonoid.of a)
  start := {0}
  accept := {0}

private def copy : WordTransducer (Fin 1) (Fin 2) (Fin 2) where
  automaton := copyAut
  unique_start := ⟨0, rfl, fun _ h ↦ h⟩
  finite_edges := by
    refine (Set.finite_range fun p : Fin 1 × Fin 2 × Fin 1 ↦
      (p.1, ((FreeMonoid.of p.2.1, FreeMonoid.of p.2.1) : Label), p.2.2)).subset ?_
    rintro ⟨s, l, t⟩ ⟨a, rfl⟩
    exact ⟨(s, a, t), rfl⟩

private theorem copy_path (xs : List (Fin 2)) :
    copyAut.MTr 0 (xs.map fun a ↦ ((FreeMonoid.of a, FreeMonoid.of a) : Label)) 0 ∧
      (xs.map fun a ↦ ((FreeMonoid.of a, FreeMonoid.of a) : Label)).prod =
        (FreeMonoid.ofList xs, FreeMonoid.ofList xs) := by
  induction xs with
  | nil => exact ⟨LTS.MTr.refl, rfl⟩
  | cons a xs ih =>
    refine ⟨LTS.MTr.stepL ⟨a, rfl⟩ ih.1, ?_⟩
    rw [List.map_cons, List.prod_cons, ih.2]
    rfl

-- The copying transducer is input-preserving for the identity on words, the morphic extension
-- of the identity permutation.
example : copy.IsInputPreserving (morphicExtension id) := by
  intro w _
  rw [WordTransducer.mem_realized_iff]
  obtain ⟨hp, hprod⟩ := copy_path (FreeMonoid.toList w)
  refine ⟨0, rfl, 0, rfl, _, hp, ?_⟩
  simpa [morphicExtension] using hprod

-- On inputs from `{0}` the copying transducer outputs `0`, so the language `{0}` does not have
-- the property `t(L) ∩ L = ∅` described by the copying transducer.
example : ({FreeMonoid.of 0} : Set Word) ∉ copy.alteringProperty := by
  intro h
  simp only [WordTransducer.alteringProperty, Set.mem_ofPred_eq] at h
  have hmem : FreeMonoid.of (0 : Fin 2) ∈ copy.realized (FreeMonoid.of 0) := by
    rw [WordTransducer.mem_realized_iff]
    obtain ⟨hp, hprod⟩ := copy_path ([0] : List (Fin 2))
    exact ⟨0, rfl, 0, rfl, _, hp, hprod⟩
  have : FreeMonoid.of (0 : Fin 2) ∈
      (⋃ u ∈ ({FreeMonoid.of 0} : Set Word), copy.realized u) ∩ {FreeMonoid.of 0} :=
    ⟨Set.mem_biUnion rfl hmem, rfl⟩
  rw [h] at this
  exact this

/-! ### A transducer relating every pair of words -/

private def anyAut : NA.FinAcc (Fin 1) Label where
  Tr _ l _ := (∃ a, l = (FreeMonoid.of a, 1)) ∨ ∃ b, l = (1, FreeMonoid.of b)
  start := {0}
  accept := {0}

private def any : WordTransducer (Fin 1) (Fin 2) (Fin 2) where
  automaton := anyAut
  unique_start := ⟨0, rfl, fun _ h ↦ h⟩
  finite_edges := by
    refine (Set.finite_range fun p : Fin 1 × Bool × Fin 2 × Fin 1 ↦
      (p.1, (if p.2.1 then (FreeMonoid.of p.2.2.1, 1) else (1, FreeMonoid.of p.2.2.1) : Label),
        p.2.2.2)).subset ?_
    rintro ⟨s, l, t⟩ (⟨a, rfl⟩ | ⟨b, rfl⟩)
    · exact ⟨(s, true, a, t), rfl⟩
    · exact ⟨(s, false, b, t), rfl⟩

private theorem any_mem : FreeMonoid.of (0 : Fin 2) ∈ any.realized (FreeMonoid.of 1) := by
  rw [WordTransducer.mem_realized_iff]
  refine ⟨0, rfl, 0, rfl, [(FreeMonoid.of 1, 1), (1, FreeMonoid.of 0)], ?_, rfl⟩
  exact LTS.MTr.stepL (s2 := 0) (Or.inl ⟨1, rfl⟩)
    (LTS.MTr.stepL (s2 := 0) (Or.inr ⟨0, rfl⟩) LTS.MTr.refl)

-- This transducer maps `1` to `0`, so the language `{0, 1}` does not have the property it
-- describes as an input-preserving transducer ...
example : ({FreeMonoid.of 0, FreeMonoid.of 1} : Set Word) ∉ any.preservingProperty := by
  intro h
  refine h (FreeMonoid.of 0) (by simp) (Set.mem_biUnion (x := FreeMonoid.of 1) ?_ any_mem)
  simp [FreeMonoid.of_injective.eq_iff]

-- ... while a language with a single word has it, since `L \ {w}` is then empty.
example : ({FreeMonoid.of 0} : Set Word) ∈ any.preservingProperty := by
  intro w hw
  rw [Set.mem_singleton_iff] at hw
  subst hw
  simp

end Cslib.Automata
