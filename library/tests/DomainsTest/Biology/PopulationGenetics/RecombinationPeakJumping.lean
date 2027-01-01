/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.PopulationGenetics.RecombinationPeakJumping
import Mathlib.Tactic.NormNum

/-!
# Tests for the rare-recombination bound on the proportion of the fittest genotype

A single-locus, two-allele instance satisfying every hypothesis of `proportion_optimal_le_next`,
in which the proportion of the fittest genotype rises strictly. The fittest genotype is the
constant-`false` one, with fitness `3`; the other genotype has fitness `1`, which is the bound
`w'`, so the threshold is `(3 - 1) / (3 + 1) = 1 / 2`, and the recombination rate is `r = 1 / 3`.

The population has four individuals, of which only individual `0` is fittest. Selection with
`c = 1` gives six individuals: three fittest (`0`, `1`, `2`) and three others (`3`, `4`, `5`).
Individuals `2` and `3` form the single recombining pair, one third of each genotype class, and
both offspring carry the allele of individual `3`. The proportion of the fittest genotype rises
from `1 / 4` to `2 / 6 = 1 / 3`.
-/

namespace DomainsTest.Biology.RecombinationPeakJumping

open Domains.Biology.PopulationGenetics.RecombinationPeakJumping (proportion_optimal_le_next)

/-- Genotypes before selection: only individual `0` is fittest. -/
private def popEx (i : Fin 4) : Fin 1 → Bool := fun _ => decide (1 ≤ i.val)

/-- Genotypes after selection: individuals `0`, `1` and `2` are fittest. -/
private def selEx (i : Fin 6) : Fin 1 → Bool := fun _ => decide (3 ≤ i.val)

/-- Genotypes after recombination: individual `2` now carries the allele of individual `3`. -/
private def nextEx (i : Fin 6) : Fin 1 → Bool := fun _ => decide (2 ≤ i.val)

/-- Individuals `2` and `3` recombine. -/
private def partEx (i : Fin 6) : Prop := i = 2 ∨ i = 3

private instance instDecidablePredPartEx : DecidablePred partEx :=
  fun i => inferInstanceAs (Decidable (i = 2 ∨ i = 3))

/-- The fittest genotype is the constant-`false` one. -/
private def gmaxEx : Fin 1 → Bool := fun _ => false

/-- Fitness `3` for the fittest genotype and `1` for the other one. -/
private def wEx (g : Fin 1 → Bool) : ℝ := if g 0 then 1 else 3

/-- The single recombining pair, `(0, false) ↦ 2` and `(0, true) ↦ 3`. -/
private def pairingEx : Fin 1 × Bool ≃ {i : Fin 6 // partEx i} where
  toFun x := ⟨if x.2 then 3 else 2, by unfold partEx; split <;> decide⟩
  invFun y := (0, decide (y.val = 3))
  left_inv x := by
    obtain ⟨p, b⟩ := x
    obtain rfl : p = 0 := Subsingleton.elim _ _
    cases b <;> decide
  right_inv y := by
    obtain ⟨v, hv⟩ := y
    rcases hv with rfl | rfl <;> decide

/-- A single-locus genotype is the constant function with its allele at locus `0`. -/
private theorem genotype_eq_const (g : Fin 1 → Bool) : g = fun _ => g 0 :=
  funext fun l => by rw [Subsingleton.elim l 0]

private theorem card_pop_false : Nat.card {i : Fin 4 // popEx i = fun _ => false} = 1 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; decide

private theorem card_pop_true : Nat.card {i : Fin 4 // popEx i = fun _ => true} = 3 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; decide

private theorem card_sel_false : Nat.card {i : Fin 6 // selEx i = fun _ => false} = 3 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; decide

private theorem card_sel_true : Nat.card {i : Fin 6 // selEx i = fun _ => true} = 3 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; decide

private theorem card_part_false :
    Nat.card {i : Fin 6 // partEx i ∧ selEx i = fun _ => false} = 1 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; decide

private theorem card_part_true :
    Nat.card {i : Fin 6 // partEx i ∧ selEx i = fun _ => true} = 1 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; decide

private theorem card_next_false : Nat.card {i : Fin 6 // nextEx i = fun _ => false} = 2 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; decide

private theorem hwEx : ∀ g, 0 < wEx g := by
  intro g
  unfold wEx
  split <;> norm_num

private theorem hw'Ex : ∀ g, g ≠ gmaxEx → wEx g ≤ 1 := by
  intro g hg
  rw [genotype_eq_const g] at hg ⊢
  generalize g 0 = b at hg ⊢
  cases b
  · exact absurd rfl hg
  · simp [wEx]

private theorem hrEx : (1 / 3 : ℝ) < (wEx gmaxEx - 1) / (wEx gmaxEx + 1) := by
  norm_num [wEx, gmaxEx]

/-- Selection with `c = 1` multiplies each genotype class by its fitness. -/
private theorem hselEx : ∀ g : Fin 1 → Bool,
    (Nat.card {i : Fin 6 // selEx i = g} : ℝ) =
      1 * wEx g * (Nat.card {i : Fin 4 // popEx i = g} : ℝ) := by
  intro g
  rw [genotype_eq_const g]
  generalize g 0 = b
  cases b
  · rw [card_sel_false, card_pop_false]; norm_num [wEx]
  · rw [card_sel_true, card_pop_true]; norm_num [wEx]

/-- Exactly one third of each genotype class recombines. -/
private theorem hpartEx : ∀ g : Fin 1 → Bool,
    (Nat.card {i : Fin 6 // partEx i ∧ selEx i = g} : ℝ) =
      (1 / 3 : ℝ) * (Nat.card {i : Fin 6 // selEx i = g} : ℝ) := by
  intro g
  rw [genotype_eq_const g]
  generalize g 0 = b
  cases b
  · rw [card_part_false, card_sel_false]; norm_num
  · rw [card_part_true, card_sel_true]; norm_num

private theorem hinheritEx : ∀ (p : Fin 1) (b : Bool) (l : Fin 1),
    nextEx (pairingEx (p, b)).val l = selEx (pairingEx (p, false)).val l ∨
      nextEx (pairingEx (p, b)).val l = selEx (pairingEx (p, true)).val l := by
  decide

private theorem hunchangedEx : ∀ i : Fin 6, ¬partEx i → nextEx i = selEx i := by
  decide

/-- In this instance the proportion of the fittest genotype rises strictly. -/
theorem proportion_rises :
    (Nat.card {i : Fin 4 // popEx i = gmaxEx} : ℝ) / (4 : ℕ) <
      (Nat.card {i : Fin 6 // nextEx i = gmaxEx} : ℝ) / (6 : ℕ) :=
  (proportion_optimal_le_next 1 4 6 1 wEx hwEx gmaxEx 1 hw'Ex (1 / 3) (by norm_num)
    (by norm_num) hrEx popEx ⟨0, by decide⟩ 1 one_pos selEx hselEx nextEx partEx hpartEx
    pairingEx hinheritEx hunchangedEx).2 ⟨1, by decide⟩

/-- The two proportions are `1 / 4` and `1 / 3`. -/
theorem proportions_eq :
    (Nat.card {i : Fin 4 // popEx i = gmaxEx} : ℝ) / (4 : ℕ) = 1 / 4 ∧
      (Nat.card {i : Fin 6 // nextEx i = gmaxEx} : ℝ) / (6 : ℕ) = 1 / 3 := by
  refine ⟨?_, ?_⟩
  · rw [show gmaxEx = fun _ => false from rfl, card_pop_false]; norm_num
  · rw [show gmaxEx = fun _ => false from rfl, card_next_false]; norm_num

end DomainsTest.Biology.RecombinationPeakJumping
