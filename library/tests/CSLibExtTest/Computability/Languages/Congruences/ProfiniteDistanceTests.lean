/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Languages.Congruences.ProfiniteDistance
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.NormNum

/-! # Client tests for separating monoids and the profinite distance -/

@[expose] public section

namespace Cslib.Language.ProfiniteDistanceTests

/-- No monoid separates a word from itself. -/
example (A M : Type) [Monoid M] (u : FreeMonoid A) : ¬ Separates A M u u :=
  fun ⟨_, _, h⟩ => h rfl

/-- A word and itself have no separating size. -/
theorem separatingCards_self (A : Type) (u : FreeMonoid A) : separatingCards A u u = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ ⟨_, _, _, h⟩ => h rfl

/-- The profinite distance of a word to itself is zero. -/
example (A : Type) (u : FreeMonoid A) : profiniteDist A u u = 0 := by
  simp [profiniteDist, separatingCards_self]

/-- The two-element multiplicative monoid `{0, 1}` on `Fin 2` separates the empty word from a
single letter: send every letter to `0`. -/
theorem two_mem_separatingCards (A : Type) (a : A) :
    2 ∈ separatingCards A 1 (FreeMonoid.of a) := by
  refine ⟨inferInstance, FreeMonoid.lift fun _ => (0 : Fin 2), ?_, ?_⟩
  · intro y
    fin_cases y
    · exact ⟨FreeMonoid.of a, by simp⟩
    · exact ⟨1, by simp⟩
  · simp

/-- No monoid on `Fin 0` or `Fin 1` separates the empty word from a single letter. -/
theorem two_le_of_mem_separatingCards (A : Type) (a : A) {n : ℕ}
    (hn : n ∈ separatingCards A 1 (FreeMonoid.of a)) : 2 ≤ n := by
  obtain ⟨_, φ, _, hne⟩ := hn
  by_contra h
  interval_cases n
  · exact (1 : Fin 0).elim0
  · exact hne (Subsingleton.elim _ _)

/-- The empty word and a single letter are at profinite distance `1 / 4`: the least separating
monoid has two elements. -/
example (A : Type) (a : A) : profiniteDist A 1 (FreeMonoid.of a) = 1 / 4 := by
  have h2 := two_mem_separatingCards A a
  have hne : separatingCards A 1 (FreeMonoid.of a) ≠ ∅ := Set.nonempty_iff_ne_empty.mp ⟨2, h2⟩
  have hinf : sInf (separatingCards A 1 (FreeMonoid.of a)) = 2 :=
    le_antisymm (Nat.sInf_le h2)
      (le_csInf ⟨2, h2⟩ fun _ hn => two_le_of_mem_separatingCards A a hn)
  simp only [profiniteDist, hne, ↓reduceIte, hinf]
  norm_num

end Cslib.Language.ProfiniteDistanceTests
