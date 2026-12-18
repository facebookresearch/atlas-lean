/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import Mathlib.GroupTheory.Finiteness
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.GroupTheory.Torsion
import Batteries.Util.ProofWanted

/-!
# Local finiteness from centralizers in periodic groups

Kourovka Notebook Problem 21.96 asks whether a periodic group containing an involution must be
locally finite when every element of even order has a locally finite centralizer.
-/

namespace MathlibExt.GroupTheory.PeriodicCentralizerLocalFinitenessWanted

/-- Every finitely generated subgroup is finite. -/
def IsLocallyFiniteGroup (G : Type*) [Group G] : Prop :=
  ∀ H : Subgroup G, H.FG → Finite H

/-- The element has positive finite even order. Positivity excludes the `orderOf = 0` convention
for elements of infinite order. -/
def HasEvenOrder {G : Type*} [Group G] (g : G) : Prop :=
  0 < orderOf g ∧ Even (orderOf g)

/-- A periodic group containing an involution is locally finite if the centralizer of every
element of even order is locally finite. -/
def conjecture : Prop :=
  ∀ (G : Type) (groupG : Group G),
    letI := groupG
    IsMulTorsion G →
      (∃ t : G, orderOf t = 2) →
      (∀ g : G, HasEvenOrder g →
        IsLocallyFiniteGroup (Subgroup.centralizer ({g} : Set G))) →
      IsLocallyFiniteGroup G

/--
Claimed not to hold (unrefereed): No, not always (confirmed by V. D. Mazurov), new in v50. Kourovka Notebook v50
(2 Nov 2026), Problem 21.96 marked solved: see note; entry status dated 2026-10-20 cites the v48
(6 Oct) revision. This records only the registered targets as reported, unrefereed. Retained
companion definitions are not promoted to proved or wanted assertions; no external proof was
replayed or imported by this migration. Source: The Kourovka Notebook, 21st edition,
arXiv:1401.0300v50 (2 November 2026), https://arxiv.org/abs/1401.0300v50. Moved from
`OpenConjectures/GroupTheory/PeriodicCentralizerLocalFiniteness`.
-/
theorem_wanted conjecture_refuted : ¬ conjecture

end MathlibExt.GroupTheory.PeriodicCentralizerLocalFinitenessWanted
