/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Poset.LinearExtensionCount
public import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# Examples for counting linear extensions

The strictly monotone surjections onto all ranks are the linear extensions; there is none onto
more ranks than elements; the minimal elements of a chain; and the hook-length formula on the chain
`Fin 3` (one linear extension) and on an antichain of three sets (`3! = 6` linear extensions).
-/

open Finset FinPoset
open scoped Nat

/-- Onto as many ranks as elements, the strictly monotone surjections are the linear
extensions. -/
example : strictSurjections (Fin 3) (Fintype.card (Fin 3)) = linearExtensions (Fin 3) :=
  strictSurjections_card_eq_linearExtensions _

/-- There is no surjection from three elements onto four ranks. -/
example : #(strictSurjections (Fin 3) 4) = 0 :=
  card_strictSurjections_eq_zero _ (by simp)

/-- The empty poset has one linear extension. -/
example : #(linearExtensions (Fin 0)) = 1 := card_linearExtensions_of_isEmpty _

/-- The chain `Fin 3` has one minimal element, its bottom. -/
example : minimalElements (univ : Finset (Fin 3)) = {0} := by
  ext x
  fin_cases x <;> simp [mem_minimalElements] <;> decide

/-- The hook-length formula on the chain `0 < 1 < 2`: the hooks are `1, 2, 3`, so there is one
linear extension. -/
example : #(linearExtensions (univ : Finset (Fin 3))) = 1 := by
  have h := card_linearExtensions_mul_prod (univ : Finset (Fin 3)) (by decide)
  have hprod : ∏ x ∈ (univ : Finset (Fin 3)), #((univ : Finset (Fin 3)).filter (· ≤ x)) = 6 := by
    decide
  rw [hprod, card_univ, Fintype.card_fin] at h
  simp [Nat.factorial] at h
  omega

/-- The antichain of three singletons ordered by inclusion. -/
private def singletons : Finset (Finset (Fin 3)) := {{0}, {1}, {2}}

/-- The hook-length formula on an antichain: every hook is `1`, so all `3! = 6` orderings are
linear extensions. -/
example : #(linearExtensions (singletons : Finset (Finset (Fin 3)))) = 6 := by
  have h := card_linearExtensions_mul_prod singletons (by decide)
  have hprod : ∏ x ∈ singletons, #(singletons.filter (· ≤ x)) = 1 := by decide
  have hcard : #singletons = 3 := by decide
  rw [hprod, hcard] at h
  simpa [Nat.factorial] using h

/-- Peeling a minimal element: the linear extensions of the chain `Fin 3` start at its
bottom. -/
example : #(linearExtensions (univ : Finset (Fin 3))) =
    #(linearExtensions ((univ : Finset (Fin 3)).erase 0 : Finset (Fin 3))) := by
  rw [card_linearExtensions_eq_sum_minimal _ univ_nonempty]
  have : minimalElements (univ : Finset (Fin 3)) = {0} := by
    ext x
    fin_cases x <;> simp [mem_minimalElements] <;> decide
  rw [this, sum_singleton]

/-- A sum over the nonempty subsets of `{0, 1, 2}` that sees only singletons. -/
example : ∑ E ∈ (range 3).powerset with E.Nonempty, (if #E = 1 then 1 else 0) = 3 := by
  rw [sum_powerset_nonempty_eq_sum_singleton _ _ fun E _ hE => by
    simp only [show #E ≠ 1 by omega, ↓reduceIte]]
  simp
