/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Languages.IntervalDomain
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.Int.ConditionallyCompleteOrder
import Mathlib.Order.WithBotTop

/-!
# Tests for the interval abstract domain

* Concrete integer intervals, their concretizations, a join and two meets.
* The abstraction of a finite set, of the empty set and of an open real interval.
* The Galois-insertion law `α (γ I) = I` from `intervalAbstractDomain`, two steps of the strict
  integer chains, and the complete lattice of real intervals.
* A box over two variables and a point in its concretization, which is `intervalAbstractDomain`'s
  box concretization.
-/

open Cslib.AbstractInterpretation Cslib.AbstractInterpretation.IntervalLattice

namespace IntervalDomainTest

-- The integer interval `[a, b]` for `a ≤ b`.
private def icc (a b : ℤ) (h : a ≤ b) : ExtInterval ℤ := ⟨a, b, WithBotTop.coe_le_coe.2 h⟩

-- `γ [1, 3]` contains `2` and not `4`.
example : (2 : ℤ) ∈ concretization (icc 1 3 (by norm_num) : IntervalLattice ℤ) :=
  ⟨WithBot.coe_le_coe.2 (by norm_num), WithTop.coe_le_coe.2 (by norm_num)⟩

example : (4 : ℤ) ∉ concretization (icc 1 3 (by norm_num) : IntervalLattice ℤ) :=
  fun h => absurd (WithTop.coe_le_coe.1 h.2) (by norm_num)

-- `[1, 3] ⊔ [5, 7] = [1, 7]`.
example : (icc 1 3 (by norm_num) : IntervalLattice ℤ) ⊔ icc 5 7 (by norm_num) =
    icc 1 7 (by norm_num) :=
  coe_sup_coe (min_eq_left (WithBot.coe_le_coe.2 (by norm_num))).symm
    (max_eq_right (WithTop.coe_le_coe.2 (by norm_num))).symm

-- `[1, 5] ⊓ [3, 7] = [3, 5]`.
example : (icc 1 5 (by norm_num) : IntervalLattice ℤ) ⊓ icc 3 7 (by norm_num) =
    icc 3 5 (by norm_num) :=
  coe_inf_coe (max_eq_right (WithBot.coe_le_coe.2 (by norm_num))).symm
    (min_eq_left (WithTop.coe_le_coe.2 (by norm_num))).symm

-- `[1, 3] ⊓ [5, 7] = ⊥`, as `max 1 5 = 5` exceeds `min 3 7 = 3`.
example : (icc 1 3 (by norm_num) : IntervalLattice ℤ) ⊓ icc 5 7 (by norm_num) = ⊥ := by
  apply coe_inf_coe_eq_bot
  change ¬(max ((1 : ℤ) : WithBot ℤ) ((5 : ℤ) : WithBot ℤ)).map ((↑) : ℤ → WithTop ℤ) ≤
    ((min ((3 : ℤ) : WithTop ℤ) ((7 : ℤ) : WithTop ℤ) : WithTop ℤ) : WithBot (WithTop ℤ))
  rw [max_eq_right (WithBot.coe_le_coe.2 (by norm_num)),
    min_eq_left (WithTop.coe_le_coe.2 (by norm_num))]
  exact fun h => absurd (WithTop.coe_le_coe.1 (WithBot.coe_le_coe.1 h)) (by norm_num)

-- The abstraction of the empty set is `⊥`.
example : abstraction (∅ : Set ℤ) = ⊥ := abstraction_empty

-- The abstraction of `{2, 5}` is `[2, 5]`.
example : abstraction ({2, 5} : Set ℤ) = icc 2 5 (by norm_num) := by
  have hne : ({2, 5} : Set ℤ).Nonempty := ⟨2, Set.mem_insert _ _⟩
  have hlo : BddBelow ({2, 5} : Set ℤ) := ⟨2, by rintro x (rfl | rfl) <;> norm_num⟩
  have hhi : BddAbove ({2, 5} : Set ℤ) := ⟨5, by rintro x (rfl | rfl) <;> norm_num⟩
  rw [abstraction, dite_eq_left hne]
  congr 1
  ext
  · change lowerBound {2, 5} = ((2 : ℤ) : WithBot ℤ)
    rw [lowerBound, ← WithBot.coe_sInf' hlo, csInf_pair]
    norm_num
  · change upperBound {2, 5} = ((5 : ℤ) : WithTop ℤ)
    rw [upperBound, ← WithTop.coe_sSup' hhi, csSup_pair]
    norm_num

-- The abstraction of the open real interval `(0, 1)` is the closed interval `[0, 1]`.
example : abstraction (Set.Ioo (0 : ℝ) 1) =
    ((⟨(0 : ℝ), (1 : ℝ), WithBotTop.coe_le_coe.2 zero_le_one⟩ : ExtInterval ℝ) :
      IntervalLattice ℝ) := by
  have hne : (Set.Ioo (0 : ℝ) 1).Nonempty := Set.nonempty_Ioo.2 zero_lt_one
  rw [abstraction, dite_eq_left hne]
  congr 1
  ext
  · change lowerBound (Set.Ioo (0 : ℝ) 1) = ((0 : ℝ) : WithBot ℝ)
    rw [lowerBound, ← WithBot.coe_sInf' bddBelow_Ioo, csInf_Ioo zero_lt_one]
  · change upperBound (Set.Ioo (0 : ℝ) 1) = ((1 : ℝ) : WithTop ℝ)
    rw [upperBound, ← WithTop.coe_sSup' bddAbove_Ioo, csSup_Ioo zero_lt_one]

-- The Galois-insertion law `α (γ I) = I`, from the Galois insertion of `intervalAbstractDomain`.
example (I : IntervalLattice ℤ) : abstraction (concretization I) = I :=
  (intervalAbstractDomain ℤ Bool).2.1.l_u_eq I

-- The bundle's complete-lattice structure is the instance.
example : (intervalAbstractDomain ℤ Bool).1 = instCompleteLattice := rfl

-- The integer intervals `[0, 1] ⊏ [0, 2]` and `[2, +∞] ⊏ [1, +∞]` are strictly ordered.
example : abstraction (Set.Icc (0 : ℤ) 1) < abstraction (Set.Icc 0 2) := by
  simpa using strictMono_abstraction_Icc (show (1 : ℕ) < 2 by decide)

example : abstraction (Set.Ici (2 : ℤ)) < abstraction (Set.Ici 1) := by
  simpa using strictAnti_abstraction_Ici (show (1 : ℕ) < 2 by decide)

-- The real intervals form a complete lattice.
noncomputable example : CompleteLattice (IntervalLattice ℝ) := inferInstance

-- The top element is `[−∞, +∞]`, whose concretization is every integer.
example (t : ℤ) : t ∈ concretization (⊤ : IntervalLattice ℤ) := ⟨bot_le, le_top⟩

-- A box over two variables, `x ∈ [1, 3]` and `y ∈ [5, 7]`, contains the state `x = 2, y = 6`.
example : (fun b : Bool => if b then (2 : ℤ) else 6) ∈
    (intervalAbstractDomain ℤ Bool).2.2
      ((fun b : Bool => if b then icc 1 3 (by norm_num) else icc 5 7 (by norm_num) :
        Bool → ExtInterval ℤ) : IntervalBox Bool ℤ) := by
  intro b
  cases b
  · exact ⟨WithBot.coe_le_coe.2 (by norm_num), WithTop.coe_le_coe.2 (by norm_num)⟩
  · exact ⟨WithBot.coe_le_coe.2 (by norm_num), WithTop.coe_le_coe.2 (by norm_num)⟩

end IntervalDomainTest
