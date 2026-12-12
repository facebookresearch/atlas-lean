/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Finset.Card

/-!
# Zero patterns of MDS generator matrices

Prescribed positions must vanish; no condition is imposed on the other entries.
See S. Lovett, *MDS matrices over small fields: a proof of the GM-MDS conjecture*, FOCS 2018, §1.
-/

@[expose] public section

namespace Cslib.CodingTheory.GMMDS

/-- **GM-MDS condition.** For every nonempty set of rows, the number of rows in the set plus
 the number of columns in which all those rows must vanish is at most `k`, the total number
 of rows. The sets prescribe required zeros; a realizing matrix may have additional zeros.

Source: S. Lovett, *MDS matrices over small fields: a proof of the GM-MDS conjecture*, §1,
condition (⋆), <https://arxiv.org/abs/1803.02523>. -/
def IsAdmissible {k n : ℕ} (Z : Fin k → Finset (Fin n)) : Prop :=
  ∀ I : Finset (Fin k), I.Nonempty →
    (Finset.univ.filter fun j ↦ ∀ i ∈ I, j ∈ Z i).card + I.card ≤ k

end Cslib.CodingTheory.GMMDS
