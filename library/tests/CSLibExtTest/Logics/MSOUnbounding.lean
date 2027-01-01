/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.MSOUnbounding

/-!
# Tests for the unbounding quantifier in full monadic second-order logic

Checks of `CSLibExt.Logics.MSOUnbounding` with an ordinary import, through its public
characterizations and the exposed definitions of satisfaction and truth:

* in `(ℕ, <)` the sentence `U X ⊤` holds, with either range of set quantifiers, since the initial
  segments `{0, …, k - 1}` are finite witnesses of every size;
* in a one-point order `U X ⊤` fails, since no set of points has two elements;
* the MSO sentence `∀ x ∃ y, x < y` holds in `(ℕ, <)`, so it lies in S1S and its MSO+U reading
  holds there;
* the falsity sentence is not in WS1S, by `ws1s_iff`, since its MSO+U reading fails in `(ℕ, <)`.
-/

open Cslib.Logic

namespace MSOUnboundingTest

open MonadicOrder (Model SetQuantification)

/-- The MSO+U sentence `U X ⊤`, where `⊤` is `⊥ → ⊥`. -/
private def unboundedTrue : MSOUnbounding.Sentence Empty := .unbounding (.imp .bot .bot)

example (mode : SetQuantification) : unboundedTrue.holds (Model.pure ℕ) mode := by
  unfold MSOUnbounding.Formula.holds
  rw [unboundedTrue, MSOUnbounding.Formula.realize_unbounding]
  intro k
  refine ⟨(Finset.range k : Set ℕ), Finset.finite_toSet _, ?_, ?_⟩
  · rw [Set.ncard_coe_finset, Finset.card_range]
  · simp [MSOUnbounding.Formula.realize]

example (mode : SetQuantification) : ¬ unboundedTrue.holds (Model.pure Unit) mode := by
  unfold MSOUnbounding.Formula.holds
  rw [unboundedTrue, MSOUnbounding.Formula.realize_unbounding]
  intro h
  obtain ⟨S, -, hS, -⟩ := h 2
  have hle : S.ncard ≤ 1 := by
    calc S.ncard ≤ (Set.univ : Set Unit).ncard := Set.ncard_le_ncard (Set.subset_univ S)
      _ = 1 := by rw [Set.ncard_univ, Nat.card_unique]
  omega

/-- The MSO sentence `∀ x ∃ y, x < y`: there is no largest point. -/
private def noMax : MonadicOrder.Sentence Empty := .all (.ex (.lt 1 0))

private theorem noMax_holds : noMax.holds (Model.pure ℕ) .full := by
  simp only [noMax, MonadicOrder.Formula.holds, MonadicOrder.Formula.realize,
    MonadicOrder.Formula.realize_ex]
  intro a
  exact ⟨a + 1, by simp⟩

example : noMax ∈ (MSOOverWordsWanted.msoOverWords (A := Bool)).s1s := by
  rw [(MSOOverWordsWanted.msoOverWords (A := Bool)).s1s_eq]
  exact noMax_holds

example : (MSOUnbounding.Formula.ofFormula noMax).holds (Model.pure ℕ) .full :=
  ((MSOUnbounding.msoUnbounding.{0, 0} (A := Bool)).s1s_iff noMax).1
    (by rw [(MSOOverWordsWanted.msoOverWords (A := Bool)).s1s_eq]; exact noMax_holds)

example : (MSOUnbounding.msoUnbounding.{0, 0} (A := Empty)).holds
    (MSOUnbounding.Formula.ofFormula noMax) (Model.pure ℕ) .full :=
  ((MSOUnbounding.msoUnbounding (A := Empty)).holds_iff _ _ _).2
    ((MSOUnbounding.Formula.holds_ofFormula _ _ noMax).2 noMax_holds)

example :
    (.bot : MonadicOrder.Sentence Empty) ∉ (MSOOverWordsWanted.msoOverWords (A := Bool)).ws1s := by
  rw [(MSOUnbounding.msoUnbounding.{0, 0} (A := Bool)).ws1s_iff,
    MSOUnbounding.Formula.holds_ofFormula]
  simp only [MonadicOrder.Formula.holds, MonadicOrder.Formula.realize, not_false_eq_true]

end MSOUnboundingTest
