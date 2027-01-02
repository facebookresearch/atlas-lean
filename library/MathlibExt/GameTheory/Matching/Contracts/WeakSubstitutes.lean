/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GameTheory.Matching.Contracts.Choice

/-!
# Unilateral and bilateral substitutes for matching with contracts

Two weakenings of the substitutes condition on one hospital's choice function over contracts,
each asking that a rejected contract stay rejected when the menu grows, when the rejected
doctor is absent from `Y`. For bilateral substitutes the added doctor must be absent too.

Contracts are the elements of `X`, each naming a doctor through `d : X → D`, and the hospital
chooses by a `ChoiceFn X`. Substitutes is `ChoiceFn.Substitutes` of
`MathlibExt.GameTheory.Matching.Contracts`, which asks the same of every menu.

Substitutes implies unilateral substitutes implies bilateral substitutes
(`ChoiceFn.unilateralSubstitutes_of_substitutes`,
`ChoiceFn.bilateralSubstitutes_of_unilateralSubstitutes`). Neither implication reverses, and
the two hospitals of the source's Examples 1 and 3 separate them: each chooses by a strict
ranking of sets holding at most one contract per doctor, as the source's hospitals do.

## References

* J. W. Hatfield and F. Kojima, *Substitutes and stability for matching with contracts*,
  Journal of Economic Theory 145(5):1704–1723, 2010, Definitions 2 and 3 (pp. 1708–1709),
  Definition 5 (p. 1715) and Examples 1 and 3 (pp. 1709 and 1716),
  https://doi.org/10.1016/j.jet.2010.01.007.
* J. W. Hatfield and P. R. Milgrom, *Matching with contracts*, American Economic Review
  95(4):913–935, 2005, Section II, https://doi.org/10.1257/0002828054825466.
-/

@[expose] public section

namespace MathlibExt.GameTheory.Matching.Contracts

open Finset

namespace ChoiceFn

variable {X D : Type*} [DecidableEq X] [DecidableEq D]

/-- **Unilateral substitutes.** For every menu `Y` and contracts `x` and `z` such that the
doctor of `z` names no contract of `Y`, if `z` is not chosen from `Y ∪ {z}` then `z` is not
chosen from `Y ∪ {x, z}` either.

Source: J. W. Hatfield and F. Kojima, *Substitutes and stability for matching with contracts*,
Journal of Economic Theory 145(5):1704–1723, 2010, Definition 5, p. 1715,
https://doi.org/10.1016/j.jet.2010.01.007. -/
def UnilateralSubstitutes (C : ChoiceFn X) (d : X → D) : Prop :=
  ∀ (Y : Finset X) (x z : X), d z ∉ Y.image d →
    z ∉ C.choose (insert z Y) → z ∉ C.choose (insert x (insert z Y))

/-- **Bilateral substitutes.** For every menu `Y` and contracts `x` and `z` such that neither
the doctor of `z` nor the doctor of `x` names a contract of `Y`, if `z` is not chosen from
`Y ∪ {z}` then `z` is not chosen from `Y ∪ {x, z}` either.

Source: J. W. Hatfield and F. Kojima, *Substitutes and stability for matching with contracts*,
Journal of Economic Theory 145(5):1704–1723, 2010, Definition 3, p. 1709,
https://doi.org/10.1016/j.jet.2010.01.007. -/
def BilateralSubstitutes (C : ChoiceFn X) (d : X → D) : Prop :=
  ∀ (Y : Finset X) (x z : X), d x ∉ Y.image d → d z ∉ Y.image d →
    z ∉ C.choose (insert z Y) → z ∉ C.choose (insert x (insert z Y))

/-- **A hospital that holds at most one contract per doctor.** Of the contracts chosen from
any menu, no two name the same doctor.

Source: J. W. Hatfield and F. Kojima, *Substitutes and stability for matching with contracts*,
Journal of Economic Theory 145(5):1704–1723, 2010, Section 2, p. 1707, where the hospital's
choice is the best of the subsets of the menu that name each doctor at most once,
https://doi.org/10.1016/j.jet.2010.01.007. -/
def ChoosesFeasible (C : ChoiceFn X) (d : X → D) : Prop :=
  ∀ (S : Finset X), ∀ a ∈ C.choose S, ∀ b ∈ C.choose S, d a = d b → a = b

/-- Substitutes implies unilateral substitutes: substitutes asks the same of every menu, with
no condition on the doctors.

Source: J. W. Hatfield and F. Kojima, *Substitutes and stability for matching with contracts*,
Journal of Economic Theory 145(5):1704–1723, 2010, the remark after Definition 5, p. 1715,
that substitutes implies unilateral substitutes,
https://doi.org/10.1016/j.jet.2010.01.007. -/
theorem unilateralSubstitutes_of_substitutes {C : ChoiceFn X} (d : X → D)
    (h : C.Substitutes) : C.UnilateralSubstitutes d := by
  intro Y x z _ hz hmem
  exact hz (h _ _ (subset_insert _ _) (mem_inter.2 ⟨hmem, mem_insert_self _ _⟩))

/-- Unilateral substitutes implies bilateral substitutes: bilateral substitutes asks the same
of fewer menus.

Source: J. W. Hatfield and F. Kojima, *Substitutes and stability for matching with contracts*,
Journal of Economic Theory 145(5):1704–1723, 2010, the remark after Definition 5, p. 1715,
that unilateral substitutes implies bilateral substitutes,
https://doi.org/10.1016/j.jet.2010.01.007. -/
theorem bilateralSubstitutes_of_unilateralSubstitutes {C : ChoiceFn X} {d : X → D}
    (h : C.UnilateralSubstitutes d) : C.BilateralSubstitutes d :=
  fun Y x z _ hz => h Y x z hz

end ChoiceFn

/-! ### The hospitals of the source's Examples 1 and 3

Four contracts of two doctors: `0` and `1` name the first doctor, `2` and `3` the second. In
the source's notation `0` is `x` and `1` is `x′`, both of doctor `x_D`, while `2` is `z` and
`3` is `z̃` in Example 1 and `z′` in Example 3, both of doctor `z_D`. A hospital choosing by a
strict ranking of sets is `ChoiceFn.ofRanked`, which takes the first set of the ranking that
the menu contains.

Each hospital separates one of the implications. Example 1's satisfies bilateral substitutes
and not unilateral substitutes, so bilateral substitutes does not imply unilateral
substitutes; its witness is the specialist contract `3`, which it rejects from the menu
`{0, 3}` and chooses from `{0, 1, 3}`, the doctor of `3` naming no contract of `{0}` while
the doctor of the added `1` does. Example 3's satisfies unilateral substitutes and not
substitutes, so unilateral substitutes does not imply substitutes. Both hold at most one
contract per doctor, so both separations are among the hospitals the source considers. -/

/-- The doctor of each of the four contracts: the first doctor names `0` and `1`, the second
`2` and `3`.

Source: J. W. Hatfield and F. Kojima, *Substitutes and stability for matching with contracts*,
Journal of Economic Theory 145(5):1704–1723, 2010, Examples 1 and 3, pp. 1709 and 1716, whose
contracts `x, x′` name one doctor and `z, z̃` or `z, z′` the other,
https://doi.org/10.1016/j.jet.2010.01.007. -/
def exampleDoctor : Fin 4 → Fin 2 := fun i => if i.val < 2 then 0 else 1

/-- **Two specialists, or one generalist.** The hospital has one generalist position, which
the contracts `0` and `2` are for, or two specialist positions, which `1` and `3` are for, and
prefers two specialists to one generalist: its ranking is `{1, 3} ≻ {0} ≻ {2} ≻ {1} ≻ {3}`.

Source: J. W. Hatfield and F. Kojima, *Substitutes and stability for matching with contracts*,
Journal of Economic Theory 145(5):1704–1723, 2010, Example 1, p. 1709, the second preference
displayed there, https://doi.org/10.1016/j.jet.2010.01.007. -/
def specialistPairChoice : ChoiceFn (Fin 4) :=
  ChoiceFn.ofRanked [{1, 3}, {0}, {2}, {1}, {3}]

/-- **One doctor in each specialty.** The hospital has two positions in different specialties,
prefers one doctor in each, and ranks
`{1, 2} ≻ {0, 3} ≻ {0, 2} ≻ {1, 3} ≻ {1} ≻ {0} ≻ {3} ≻ {2}`.

Source: J. W. Hatfield and F. Kojima, *Substitutes and stability for matching with contracts*,
Journal of Economic Theory 145(5):1704–1723, 2010, Example 3, p. 1716,
https://doi.org/10.1016/j.jet.2010.01.007. -/
def crossSpecialtyChoice : ChoiceFn (Fin 4) :=
  ChoiceFn.ofRanked [{1, 2}, {0, 3}, {0, 2}, {1, 3}, {1}, {0}, {3}, {2}]

/-- The hospital of Example 1 holds at most one contract per doctor, as the source's hospitals
do, when the contracts `0` and `1` name one doctor and `2` and `3` the other (`exampleDoctor`).

Source: J. W. Hatfield and F. Kojima, *Substitutes and stability for matching with contracts*,
Journal of Economic Theory 145(5):1704–1723, 2010, Section 2, p. 1707, and Example 1, p. 1709;
that the ranking there meets the condition is derived here,
https://doi.org/10.1016/j.jet.2010.01.007. -/
theorem choosesFeasible_specialistPairChoice :
    specialistPairChoice.ChoosesFeasible exampleDoctor := by
  unfold ChoiceFn.ChoosesFeasible; decide

/-- The hospital of Example 3 holds at most one contract per doctor, as the source's hospitals
do, when the contracts `0` and `1` name one doctor and `2` and `3` the other (`exampleDoctor`).

Source: J. W. Hatfield and F. Kojima, *Substitutes and stability for matching with contracts*,
Journal of Economic Theory 145(5):1704–1723, 2010, Section 2, p. 1707, and Example 3, p. 1716;
that the ranking there meets the condition is derived here,
https://doi.org/10.1016/j.jet.2010.01.007. -/
theorem choosesFeasible_crossSpecialtyChoice :
    crossSpecialtyChoice.ChoosesFeasible exampleDoctor := by
  unfold ChoiceFn.ChoosesFeasible; decide

/-- The hospital that prefers two specialists to one generalist satisfies bilateral
substitutes, when the contracts `0` and `1` name one doctor and `2` and `3` the other
(`exampleDoctor`).

Source: J. W. Hatfield and F. Kojima, *Substitutes and stability for matching with contracts*,
Journal of Economic Theory 145(5):1704–1723, 2010, Example 1, p. 1709,
https://doi.org/10.1016/j.jet.2010.01.007. -/
theorem bilateralSubstitutes_specialistPairChoice :
    specialistPairChoice.BilateralSubstitutes exampleDoctor := by
  unfold ChoiceFn.BilateralSubstitutes; decide

/-- The hospital that prefers two specialists to one generalist does not satisfy unilateral
substitutes, when the contracts `0` and `1` name one doctor and `2` and `3` the other
(`exampleDoctor`).

Source: J. W. Hatfield and F. Kojima, *Substitutes and stability for matching with contracts*,
Journal of Economic Theory 145(5):1704–1723, 2010, Example 1, p. 1709, which gives these
preferences and says they satisfy bilateral substitutes and not substitutes; that they fail
unilateral substitutes is derived here, https://doi.org/10.1016/j.jet.2010.01.007. -/
theorem not_unilateralSubstitutes_specialistPairChoice :
    ¬ specialistPairChoice.UnilateralSubstitutes exampleDoctor := by
  unfold ChoiceFn.UnilateralSubstitutes; decide

/-- The hospital with one position in each of two specialties satisfies unilateral
substitutes, when the contracts `0` and `1` name one doctor and `2` and `3` the other
(`exampleDoctor`).

Source: J. W. Hatfield and F. Kojima, *Substitutes and stability for matching with contracts*,
Journal of Economic Theory 145(5):1704–1723, 2010, Example 3, p. 1716,
https://doi.org/10.1016/j.jet.2010.01.007. -/
theorem unilateralSubstitutes_crossSpecialtyChoice :
    crossSpecialtyChoice.UnilateralSubstitutes exampleDoctor := by
  unfold ChoiceFn.UnilateralSubstitutes; decide

/-- The hospital with one position in each of two specialties does not satisfy substitutes.

Source: J. W. Hatfield and F. Kojima, *Substitutes and stability for matching with contracts*,
Journal of Economic Theory 145(5):1704–1723, 2010, Example 3, p. 1716,
https://doi.org/10.1016/j.jet.2010.01.007. -/
theorem not_substitutes_crossSpecialtyChoice : ¬ crossSpecialtyChoice.Substitutes := by
  unfold ChoiceFn.Substitutes; decide

end MathlibExt.GameTheory.Matching.Contracts
