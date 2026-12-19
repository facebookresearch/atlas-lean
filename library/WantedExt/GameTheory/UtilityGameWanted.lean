/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.GameTheory.UtilityGame
public import CSLibExt.GameTheory.UtilityGamePredicates

@[expose] public section

namespace Cslib.GameTheory.UtilityGameWanted

open Finset MathlibExt.GameTheory

set_option linter.deprecated false

/-- A pure profile selects one element of each player's finite strategy set. -/
@[deprecated Cslib.GameTheory.UtilityGame.Profile +typeChanged (since := "2026-12-11")]
abbrev Profile {ι A : Type*} (S : ι → Finset A) :=
  ∀ i, {a : A // a ∈ S i}

/-- The finite set of selected elements, counting repeated selections once. -/
@[deprecated Cslib.GameTheory.UtilityGame.chosen +typeChanged (since := "2026-12-11")]
def chosen {ι A : Type*} [Fintype ι] [DecidableEq A]
    (S : ι → Finset A) (s : Profile S) : Finset A :=
  univ.image fun i => (s i).val

/-- The elements selected by players other than `i`, retaining any shared selection. -/
@[deprecated Cslib.GameTheory.UtilityGame.chosenWithout +typeChanged (since := "2026-12-11")]
def chosenWithout {ι A : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq A]
    (S : ι → Finset A) (s : Profile S) (i : ι) : Finset A :=
  (univ.erase i).image fun j => (s j).val

/-- A player's marginal contribution to social value. -/
@[deprecated Cslib.GameTheory.UtilityGame.marginalValue +typeChanged (since := "2026-12-11")]
def marginalValue {ι A : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq A]
    (S : ι → Finset A) (V : Finset A → ℝ) (s : Profile S) (i : ι) : ℝ :=
  V (chosen S s) - V (chosenWithout S s i)

abbrev Predicates {ι A : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq A]
    (S : ι → Finset A) (G : StrategicGame ι (fun i => {a : A // a ∈ S i}))
    (V : Finset A → ℝ) := (UtilityGame.mk S G V).Predicates

export Cslib.GameTheory (utilityGamePredicates)

end Cslib.GameTheory.UtilityGameWanted
