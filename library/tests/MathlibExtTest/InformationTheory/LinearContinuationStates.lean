/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.LinearContinuationStates
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic

/-! # Two pairs of repeated bits, adjacent or interleaved

Source: S. P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.5, Problem 5.4(3)–(4), p. 161; the two coordinate orders and the exact trim and total widths are examples for the trellis results derived here.
-/

open Finset InformationTheory.LinearTrellis
private abbrev W := Fin 4 → ZMod 2
private abbrev valid (w : W) := w 0 = w 1 ∧ w 2 = w 3
private def pairs : Submodule (ZMod 2) W where
  carrier := {x | valid x}
  zero_mem' := ⟨rfl, rfl⟩
  add_mem' := fun ha hb ↦ ⟨congrArg₂ (· + ·) ha.1 hb.1, congrArg₂ (· + ·) ha.2 hb.2⟩
  smul_mem' := fun r _ ha ↦ ⟨congrArg (r * ·) ha.1, congrArg (r * ·) ha.2⟩
private def row (S : Finset (Fin 4)) (x : W) :=
  univ.filter fun y ↦ mask S y = (0 : W) ∧ valid (mask S x + y)
private lemma bridge (S : Finset (Fin 4)) (x : W) : ↑(row S x) = suffixes pairs S x := by
  ext; simp [row, suffixes, pairs]
private def counts (S : Finset (Fin 4)) :=
  (((univ.filter valid).image (row S)).card, (univ.image (row S)).card)
private lemma measured (S : Finset (Fin 4)) : counts S =
    (Nat.card (state pairs S).range, (Set.range (suffixes pairs S)).ncard) := by
  let f (z : Finset W) : Set W := z
  have lift (U : Finset W) : (U.image (row S)).card = (suffixes pairs S '' (U : Set W)).ncard := by
    rw [← Set.ncard_coe_finset,
      ← Set.ncard_image_of_injective _ (show Function.Injective f from coe_injective),
      coe_image, Set.image_image]; simp only [f, bridge]
  have full := lift univ
  rw [coe_univ, Set.image_univ] at full
  have trimmed := lift (univ.filter valid)
  have eq : suffixes pairs S '' (↑(univ.filter valid) : Set W) =
      Set.range fun c : pairs ↦ suffixes pairs S c.val := by
    ext t; constructor
    · rintro ⟨c, hc, rfl⟩; exact ⟨⟨c, (mem_filter.mp hc).2⟩, rfl⟩
    · rintro ⟨c, rfl⟩; exact ⟨c.val, mem_filter.mpr ⟨mem_univ _, c.property⟩, rfl⟩
  rw [eq, classes] at trimmed; exact congrArg₂ Prod.mk trimmed full

-- Left entry: number of live states. Right entry: number reached by all prefixes.
-- Once both bits of the first pair are read, they can be forgotten if they agree.
-- Reading one bit of each pair instead requires remembering both; there is no dead prefix.
private lemma middle : counts {0, 1} = (1, 2) ∧ counts {0, 2} = (4, 4) := by decide
example : Nat.card (state pairs {0, 1}).range = 1 ∧ Nat.card (state pairs {0, 2}).range = 4 := by
  simpa only [measured] using And.intro (congrArg Prod.fst middle.1) (congrArg Prod.fst middle.2)
example : (Set.range (suffixes pairs {0, 1})).ncard = 2 ∧
    (Set.range (suffixes pairs {0, 2})).ncard = 4 := by
  simpa only [measured] using And.intro (congrArg Prod.snd middle.1) (congrArg Prod.snd middle.2)

-- Complete trim/total profiles have live peaks two versus four, not just different middle layers.
example : ([∅, {0}, {0, 1}, {0, 1, 2}, univ].map counts) =
    [(1, 1), (2, 2), (1, 2), (2, 3), (1, 2)] ∧
    ([∅, {0}, {0, 2}, {0, 1, 2}, univ].map counts) =
    [(1, 1), (2, 2), (4, 4), (2, 3), (1, 2)] := by decide

/-! ## The exported machine on small codes -/

section machine

variable {K J : Type*} [Field K] [Fintype K] [DecidableEq K] [Fintype J] [DecidableEq J]

-- Suffix sets and layer counts by enumeration, for any code with decidable membership.
private def grow (C : Submodule K (J → K)) [DecidablePred (· ∈ C)] (S : Finset J)
    (x : J → K) : Finset (J → K) :=
  univ.filter fun y ↦ mask S y = 0 ∧ mask S x + y ∈ C
private lemma grow_eq (C : Submodule K (J → K)) [DecidablePred (· ∈ C)] (S : Finset J)
    (x : J → K) : ↑(grow C S x) = suffixes C S x := by
  ext; simp [grow, suffixes]
private def gcounts (C : Submodule K (J → K)) [DecidablePred (· ∈ C)] (S : Finset J) :=
  (((univ.filter (· ∈ C)).image (grow C S)).card, (univ.image (grow C S)).card)
private lemma gmeasured (C : Submodule K (J → K)) [DecidablePred (· ∈ C)] (S : Finset J) :
    gcounts C S = (Nat.card (state C S).range, (Set.range (suffixes C S)).ncard) := by
  let f (z : Finset (J → K)) : Set (J → K) := z
  have lift (U : Finset (J → K)) :
      (U.image (grow C S)).card = (suffixes C S '' (U : Set (J → K))).ncard := by
    rw [← Set.ncard_coe_finset,
      ← Set.ncard_image_of_injective _ (show Function.Injective f from coe_injective),
      coe_image, Set.image_image]; simp only [f, grow_eq]
  have full := lift univ
  rw [coe_univ, Set.image_univ] at full
  have trimmed := lift (univ.filter (· ∈ C))
  have eq : suffixes C S '' (↑(univ.filter (· ∈ C)) : Set (J → K)) =
      Set.range fun c : C ↦ suffixes C S c.val := by
    ext t; constructor
    · rintro ⟨c, hc, rfl⟩; exact ⟨⟨c, (mem_filter.mp hc).2⟩, rfl⟩
    · rintro ⟨c, rfl⟩; exact ⟨c.val, mem_filter.mpr ⟨mem_univ _, c.property⟩, rfl⟩
  rw [eq, classes] at trimmed; exact congrArg₂ Prod.mk trimmed full

end machine

-- The ternary code `x₀ + x₁ = 0`.
private def sumZero : Submodule (ZMod 3) (Fin 2 → ZMod 3) where
  carrier := {x | x 0 + x 1 = 0}
  zero_mem' := by simp
  add_mem' := fun {a b} ha hb ↦ by
    change a 0 + b 0 + (a 1 + b 1) = 0
    change a 0 + a 1 = 0 at ha; change b 0 + b 1 = 0 at hb
    linear_combination ha + hb
  smul_mem' := fun r x hx ↦ by
    change r * x 0 + r * x 1 = 0; change x 0 + x 1 = 0 at hx
    linear_combination r * hx
private instance : DecidablePred (· ∈ sumZero) := fun x ↦ decidable_of_iff (x 0 + x 1 = 0) Iff.rfl

-- After reading `1`, the only legal continuation is `2`; the cut has three live states and
-- no dead prefix.
example : suffixes sumZero {0} (Pi.single 0 1) = {Pi.single 1 2} := by
  rw [← grow_eq, show grow sumZero {0} (Pi.single 0 1) = {Pi.single 1 2} by decide]; simp
example : Nat.card (state sumZero {0}).range = 3 ∧
    (Set.range (suffixes sumZero {0})).ncard = 3 := by
  simpa using (gmeasured sumZero {0}).symm.trans (by decide : gcounts sumZero {0} = (3, 3))
example : record sumZero {0} (Pi.single 0 1) ≠ record sumZero {0} (Pi.single 0 2) := by
  rw [Ne, canonical, ← grow_eq, ← grow_eq, coe_inj]; decide

-- A full run accepts `(1, 2)` and rejects `(1, 1)`.
private lemma schedule : ([0, 1] : List (Fin 2)).toFinset = univ := by decide
example : ([0, 1] : List (Fin 2)).foldr (fun j (z : Finset (Fin 2) × Option _) ↦
    (insert j z.1, step sumZero z.1 j (![1, 2] j) z.2)) (∅, some 0) = (univ, some 0) := by
  rw [run sumZero _ _ (by decide), schedule, (transitions sumZero _).2.2]
  split_ifs with h
  · rfl
  · exact absurd h (by decide)
example : ([0, 1] : List (Fin 2)).foldr (fun j (z : Finset (Fin 2) × Option _) ↦
    (insert j z.1, step sumZero z.1 j (![1, 1] j) z.2)) (∅, some 0) = (univ, none) := by
  rw [run sumZero _ _ (by decide), schedule, (transitions sumZero _).2.2]
  split_ifs with h
  · exact absurd h (by decide)
  · rfl

-- In the zero code, two prefixes with different syndromes are both dead: both are recorded as
-- `none`, and `step` keeps `none`.
private abbrev V := Fin 2 → ZMod 2
private instance : DecidablePred (· ∈ (⊥ : Submodule (ZMod 2) V)) :=
  fun x ↦ decidable_of_iff (x = 0) (Submodule.mem_bot _).symm
example : (⊥ : Submodule (ZMod 2) V).mkQ ![1, 0] ≠ (⊥ : Submodule (ZMod 2) V).mkQ ![0, 1] ∧
    record (⊥ : Submodule (ZMod 2) V) univ ![1, 0] = none ∧
    record (⊥ : Submodule (ZMod 2) V) univ ![0, 1] = none ∧
    ∀ (S : Finset (Fin 2)) j v, step (⊥ : Submodule (ZMod 2) V) S j v none = none := by
  refine ⟨?_, ?_, ?_, fun _ _ _ ↦ rfl⟩
  · rw [Ne, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq, Submodule.mem_bot]
    decide
  all_goals
    rw [(transitions _ _).2.2]
    split_ifs with h
    · exact absurd h (by decide)
    · rfl

-- In the full code every cut has one state and no dead prefix.
private instance : DecidablePred (· ∈ (⊤ : Submodule (ZMod 2) V)) :=
  fun _ ↦ isTrue Submodule.mem_top
example : ([∅, {0}, {1}, univ] : List (Finset (Fin 2))).map
    (gcounts (⊤ : Submodule (ZMod 2) V)) = [(1, 1), (1, 1), (1, 1), (1, 1)] := by
  decide
