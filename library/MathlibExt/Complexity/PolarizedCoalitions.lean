/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeBLR
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

namespace MathlibExt.Complexity

open Finset
open scoped BigOperators

open Classical in
/-- **Coordinate compression does not help a coalition force an answer.**
Split a finite Boolean input space into a distinguished bit, a finite alphabet of fixed
coordinates and a finite alphabet of adjustable coordinates. Sort the two output bits
in each distinguished-bit fiber, placing the larger at true. Compression preserves the
number of accepted inputs. For either desired output, if the distinguished bit is fixed,
the count of outside assignments admitting a completion to that output cannot increase.
If that bit is adjustable, the outside assignments admitting a completion are unchanged
individually. All assignments in these counts have equal weight.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 edition, Exercise 2.52, p. 65, defines coordinate polarization; Exercise 9.28(a), p.
275, asks for nonincrease of coalitional influence under monotonization. The one-coordinate
comparison for the two given finite fiber alphabets is proved here. -/
theorem polarized_coalitions {A B : Type*} [Fintype A] [Fintype B] (f : Bool → A → B → Bool) :
    let g := fun i a b => if i then f false a b || f true a b else f false a b && f true a b
    let count := fun h : Bool → A → B → Bool => ∑ i, ∑ a, (univ.filter fun b => h i a b=true).card
    let fixed := fun (h : Bool → A → B → Bool) (s : Bool) =>
      ∑ a, (univ.filter fun i : Bool => ∃ b,h i a b=s).card
    count g=count f ∧ ∀ s : Bool, fixed g s ≤ fixed f s ∧
      ∀ a, (∃ i b, g i a b=s) ↔ ∃ i b, f i a b=s := by
  classical
  intro g count fixed
  have both a b s : (∃ i,g i a b=s) ↔ ∃ i,f i a b=s := by
    simp only [Bool.exists_bool]; cases s <;> cases l : f false a b <;> cases r : f true a b <;>
      simp [g,l,r]
  constructor
  · dsimp only [count]; simp only [card_filter]; rw [sum_comm]; conv_rhs => rw [sum_comm]
    apply sum_congr rfl; intro a _; rw [sum_comm]; conv_rhs => rw [sum_comm]
    apply sum_congr rfl; intro b _; rw [Fintype.sum_bool,Fintype.sum_bool]
    cases l : f false a b <;> cases r : f true a b <;> simp [g,l,r]
  intro s
  have any a : (∃ i b, g i a b=s) ↔ ∃ i b, f i a b=s := by
    constructor <;> rintro ⟨i,b,h⟩
    · obtain ⟨j,jh⟩ := (both a b s).mp ⟨i,h⟩; exact ⟨j,b,jh⟩
    · obtain ⟨j,jh⟩ := (both a b s).mpr ⟨i,h⟩; exact ⟨j,b,jh⟩
  refine ⟨sum_le_sum (fun a _ => ?_),any⟩
  have last : (∃ b, g (!s) a b=s) → (∃ b, f false a b=s) ∧ ∃ b, f true a b=s := by
    rintro ⟨b,h⟩; cases s <;> cases l : f false a b <;> cases r : f true a b <;>
      simp [g,l,r] at h <;> exact ⟨⟨b,l⟩,⟨b,r⟩⟩
  simp only [card_filter,Fintype.sum_bool]
  cases s <;> split_ifs at * <;> first | omega | grind [Bool.exists_bool]

end MathlibExt.Complexity
