/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Biochemistry.AldoseStereoisomers

/-!
# Tests for stereoisomers of open-chain aldoses

The examples check the D convention at the centre farthest from the carbonyl group, the
enantiomer on a three- and a six-carbon aldose, membership of a D,L pair, and the general count
on seven carbons.
-/

public section

namespace DomainsTest.Biology.Biochemistry.AldoseStereoisomers

open Domains.Biology.Biochemistry.AldoseStereoisomers

/-- The aldotriose with configuration `R` at its only chirality centre. -/
private def triR : Stereoisomer 3 := fun _ => .R

-- The `R` aldotriose is the D sugar; its enantiomer is the L sugar.
example : IsD (by omega) triR := rfl
example : ¬ IsD (by omega) (enantiomer triR) := by decide
example : enantiomer triR = fun _ => .S := rfl

/-- An aldohexose with configurations `R, S, R, R` at carbons 2 to 5. -/
private def hexRSRR : Stereoisomer 6 := fun i => if i.val = 1 then .S else .R

/-- The same aldohexose with carbon 5, the farthest centre, changed to `S`. -/
private def hexRSRS : Stereoisomer 6 := fun i => if i.val = 1 ∨ i.val = 3 then .S else .R

-- The D configuration is read at carbon 5 alone, not at carbon 2.
example : IsD (by omega) hexRSRR := rfl
example : ¬ IsD (by omega) hexRSRS := by decide
-- Changing carbon 5 alone gives a diastereomer, not the enantiomer.
example : enantiomer hexRSRR ≠ hexRSRS := by decide
example : enantiomer hexRSRR = fun i => if i.val = 1 then .R else .S := by decide
example : ({hexRSRR, enantiomer hexRSRR} : Finset (Stereoisomer 6)) ∈ dlPairs 6 :=
  Finset.mem_image_of_mem _ (Finset.mem_univ _)
example : ({hexRSRR, hexRSRS} : Finset (Stereoisomer 6)) ∉ dlPairs 6 := by decide

-- The general count: an aldoheptose has five chirality centres and 32 stereoisomers.
example : Fintype.card (Stereoisomer 7) = 32 := card_stereoisomer 7

end DomainsTest.Biology.Biochemistry.AldoseStereoisomers
