/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Foundations.Semantics.LTS.WSTS
import Cslib.Foundations.Semantics.LTS.Relation

/-!
# Coverability in the well-structured transition system of a Petri net
-/

public section

namespace Cslib.MarkedPlaceTransitionNet

open PlaceTransitionNet

/-- Let `N` be a weighted Petri net with finite sets of places and transitions, not both empty,
and an initial marking. Its markings, ordered placewise, form a well-quasi-order. The system
whose steps are firings with the transition label forgotten is strongly compatible: a firing
from a smaller marking can be matched from a larger one by the same transition, with a result
at least as large. A target is coverable from the initial marking in this system exactly when
some finite sequence of transitions, possibly empty, leads from it to a marking above or equal
to the target.

Source: A. Finkel and Ph. Schnoebelen, "Well-structured transition systems everywhere!",
*Theoretical Computer Science* 256(1–2):63–92, 2001, Section 6 (*The well-structure of Petri nets*):
the inclusion ordering on markings, Dickson's lemma, and Theorem 6.1, item 1, pp. 76–77.

Source: J. Esparza, *Petri Nets*, lecture notes, Technical University of Munich, version of
18 June 2019, Definitions 3.2.19 and 3.2.20 and the examples after Definition 3.2.19, pp. 64–65. -/
theorem wsts_coverability {P T : Type*} [Fintype P] [Fintype T] (N : MarkedPlaceTransitionNet P T) :
    WellQuasiOrdered ((· ≤ ·) : Marking P → Marking P → Prop) ∧
    WSTS.StronglyCompatible N.toWSTS.step ∧
    (∀ {M M' M₁ : Marking P} {t : T}, M ≤ M' → N.toLTS.Tr M t M₁ →
      ∃ M₁', N.toLTS.Tr M' t M₁' ∧ M₁ ≤ M₁') ∧
    ∀ target : Marking P, WSTS.CanCover N.toWSTS.step N.initial target ↔
      ∃ M, (∃ ts : List T, N.toLTS.MTr N.initial ts M) ∧ target ≤ M :=
  ⟨N.toWSTS.wqo, N.toLTS_unlabelledTr_stronglyCompatible,
    fun hle hfire => N.toLTS_Tr_mono hle hfire,
    fun _ => exists_congr fun _ => and_congr_left' N.toLTS.reflTransGen_unlabelledTr_iff⟩

end Cslib.MarkedPlaceTransitionNet
