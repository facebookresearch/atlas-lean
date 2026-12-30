/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.GroupTheory.GroupLawConsequenceDecidableKourovka3Problem4.Reduction

/-!
# Undecidable consequence for one finite list of group laws

Fix a counter program with undecidable halting predicate. Its law list stays fixed
while the input changes only the query word.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.GroupLawConsequenceDecidableKourovka3Problem4Wanted

/-!
Source: *The Kourovka Notebook*, 21st issue, Problem 3.4.
UnsolvedMath record UM-00700158 (`KOU-3.4`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

Consequence is meant for identities (laws), as in Kleiman's resolution: every group satisfying the
laws `fᵢ = 1` satisfies `f = 1` (by Birkhoff's theorem the same as derivability). Words are lists of
letters `(i, b)` (a `Primcodable` type) read through `FreeGroup.mk`; decidability is
`ComputablePred`.
-/

/-- Kourovka 3.4(b) (L. A. Bokut'): for all words `f₁, …, fₘ` there is an algorithm deciding, for
any word `f`, whether `f = 1` is a consequence of `f₁ = 1, …, fₘ = 1`. -/
def lawConsequenceDecidable : Prop :=
  ∀ fs : List (List (ℕ × Bool)), ComputablePred (IsLawConsequence fs)

/--
Resolved false: the Kourovka Archive answers 3.4, citing Kleiman (Soviet Math.
Dokl. 20 (1979)): some finite list of laws `f₁, …, fₘ` (a finitely based variety) has an undecidable
set of consequences.

Source: *The Kourovka Notebook*, 21st issue, Problem 3.4; resolution: Yu. G. Kleiman,
Soviet Math. Dokl. 20 (1979), 115-119.
-/
public theorem lawConsequenceDecidable_refuted : ¬ lawConsequenceDecidable := by
  intro h
  obtain ⟨P, hP⟩ := Machine.undecidable
  apply hP
  exact ComputablePred.computable_of_manyOneReducible
    ⟨LawModel.query P, (LawModel.query_primrec P).to_comp,
      fun n => (LawModel.consequence_iff P n).symm⟩ (h (LawModel.laws P))

end MathlibExt.GroupTheory.GroupLawConsequenceDecidableKourovka3Problem4Wanted
