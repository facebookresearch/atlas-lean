/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.LocallyFiniteVarietyLattice.UniformEvaluationWords
public import MathlibExt.GroupTheory.LocallyFiniteVarietyLattice.FiniteProductLaw
public import MathlibExt.GroupTheory.NilpotentClassFourVarietyLatticeKourovka3Problem53Defs

/-!
# Law subgroups from restrictions on binary coordinates

Extend the coordinates by zero and impose an additive condition on
the resulting sequence under every evaluation. This gives a fully
invariant subgroup containing the common laws of the test groups.
The construction preserves intersections and is monotone. The words
for each coordinate realize single entries with a common multiplier.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.LocallyFiniteVarietyLattice

open MathlibExt.GroupTheory.NilpotentClassFourVarietyLatticeKourovka3Problem53Wanted
  (IsFullyInvariant)
open MathlibExt.GroupTheory.GroupVarietyShared (IsLocallyFiniteVariety)

variable {n : ℕ}

/-- Sequences of binary values, indexed from zero. -/
abbrev Signals := ℕ → K

/-- The readout of an array, extended by zero outside its block count. -/
noncomputable def readout (n : ℕ) : Arrays n →+ Signals where
  toFun a j := if h : j < n then readAt ⟨j, h⟩ a else 0
  map_zero' := by funext j; split <;> simp
  map_add' a b := by funext j; rw [Pi.add_apply]; split <;> simp

/-- A single entry in position `i` with value `c`. -/
def entry (i : ℕ) (c : K) : Signals := fun j => if i = j then c else 0

/-- Under every assignment the word is an array with readout `s`
depending on the assignment. -/
def Realizes (w : Word) (s : ∀ m, (Word →* TestGroup m) → Signals) : Prop :=
  ∀ (m : ℕ) (ρ : Word →* TestGroup m), ∃ a : Arrays m, ρ w = Extension.embed a ∧
    readout m a = s m ρ

/-- Products of words realizing two families of sequences realize their sum. -/
theorem Realizes.mul {x y : Word} {s t : ∀ m, (Word →* TestGroup m) → Signals}
    (hx : Realizes x s) (hy : Realizes y t) : Realizes (x * y) (s + t) := by
  intro m ρ
  obtain ⟨a, ha, he⟩ := hx m ρ
  obtain ⟨b, hb, hf⟩ := hy m ρ
  exact ⟨a + b, by rw [map_mul, ha, hb, Extension.embed_add], by rw [map_add, he, hf]; rfl⟩

/-- Each index below `n` has a word realizing the corresponding single
entry with the common multiplier for source block count `n`. -/
theorem realizes_entry (i : ℕ) (hi : i < n) :
    ∃ w, Realizes w (fun _ ρ => entry i (weight n ρ)) := by
  obtain ⟨w, hw⟩ := coordinate_word (⟨i, hi⟩ : Fin n)
  refine ⟨w, fun m ρ => ?_⟩
  obtain ⟨a, ha, h⟩ := hw m ρ
  refine ⟨a, ha, ?_⟩
  funext j
  change (if hj : j < m then readAt ⟨j, hj⟩ a else 0) = _
  split
  · rw [h]; rfl
  · next hj =>
      by_cases hij : i = j
      · have hne : m ≠ n := by omega
        simp [entry, weight_zero hne ρ]
      · simp [entry, hij]

/-- Words evaluating into the array subgroup with readout in `E` under
every assignment and at every block count. -/
def laws (E : AddSubgroup Signals) : Subgroup Word where
  carrier := {w | ∀ (m : ℕ) (ρ : Word →* TestGroup m), ∃ a : Arrays m,
    ρ w = Extension.embed a ∧ readout m a ∈ E}
  one_mem' := fun m ρ => ⟨0, by rw [map_one, Extension.embed_zero], by simp⟩
  mul_mem' := by
    intro x y hx hy m ρ
    obtain ⟨a, ha, he⟩ := hx m ρ
    obtain ⟨b, hb, hf⟩ := hy m ρ
    exact ⟨a + b, by rw [map_mul, ha, hb, Extension.embed_add],
      by rw [map_add]; exact E.add_mem he hf⟩
  inv_mem' := by
    intro x hx m ρ
    obtain ⟨a, ha, he⟩ := hx m ρ
    refine ⟨a, ?_, he⟩
    rw [map_inv, ha]
    exact inv_eq_of_mul_eq_one_left (by rw [← Extension.embed_add, ZModModule.add_self,
      Extension.embed_zero])

/-- For a realizing word the universal law restriction is equivalent
to membership of each of its prescribed sequences in the subgroup. -/
theorem Realizes.mem_iff {w : Word} {s : ∀ m, (Word →* TestGroup m) → Signals}
    (h : Realizes w s) (E : AddSubgroup Signals) :
    w ∈ laws E ↔ ∀ m ρ, s m ρ ∈ E := by
  constructor
  · intro hw m ρ
    obtain ⟨a, ha, he⟩ := h m ρ
    obtain ⟨b, hb, hf⟩ := hw m ρ
    rwa [← he, Extension.embed_injective (ha.symm.trans hb)]
  · intro hs m ρ
    obtain ⟨a, ha, he⟩ := h m ρ
    exact ⟨a, ha, he.symm ▸ hs m ρ⟩

/-- Precomposition with endomorphisms preserves all the restrictions. -/
theorem laws_invariant (E : AddSubgroup Signals) : IsFullyInvariant (laws E) := by
  intro φ _ hw
  obtain ⟨w, hx, rfl⟩ := Subgroup.mem_map.mp hw
  exact fun m ρ => hx m (ρ.comp φ)

/-- All the restrictions define locally finite varieties by
`locally_finite_of_common`, since the zero readout belongs to `E`. -/
theorem laws_finite (E : AddSubgroup Signals) : IsLocallyFiniteVariety (laws E) := by
  refine locally_finite_of_common _ fun w hw m ρ => ?_
  exact ⟨0, by rw [hw, Extension.embed_zero], by simp⟩

/-- Allowing more readouts can only enlarge the law subgroup. -/
theorem laws_mono : Monotone laws := by
  intro E F h w hw m ρ
  obtain ⟨a, ha, he⟩ := hw m ρ
  exact ⟨a, ha, h he⟩

/-- Intersecting the restrictions intersects their law subgroups,
since an evaluation determines its array uniquely. -/
theorem laws_inf (E F : AddSubgroup Signals) : laws E ⊓ laws F = laws (E ⊓ F) := by
  refine le_antisymm ?_ (le_inf (laws_mono inf_le_left) (laws_mono inf_le_right))
  intro w hw m ρ
  obtain ⟨a, ha, he⟩ := hw.1 m ρ
  obtain ⟨b, hb, hf⟩ := hw.2 m ρ
  have eq := Extension.embed_injective (ha.symm.trans hb)
  exact ⟨a, ha, he, by rw [eq]; exact hf⟩

end MathlibExt.GroupTheory.LocallyFiniteVarietyLattice
