/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.SocialChoice.GibbardSatterthwaite

/-! # Strategy-proofness and monotonicity on unrestricted strict rankings -/

@[expose] public section

namespace MathlibExt.GameTheory.SocialChoice.GibbardSatterthwaiteWanted

/-- **Strategy-proofness and monotonicity.** A resolute rule on all profiles of strict rankings
is strategy-proof exactly when, whenever one voter changes the outcome by changing their ballot,
the original ballot ranks the original winner higher and the new ballot ranks the new winner
higher. With finitely many voters these conditions are equivalent to Maskin monotonicity: the
winner stays the same whenever every voter preserves all of its comparisons against alternatives
that voter originally ranked below it. No restriction on the range of the rule is required.
This restates `isStrategyProof_iff_monotone`, with the finite-voter equivalence stated between
single-voter and Maskin monotonicity.

Source: A. R. Karlin and Y. Peres,
[*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of
December 13, 2016, §13.8, Definition 13.8.1 and Lemma 13.8.2 (not read; unverified), for winner
preservation in a special case; the full equivalences are proved here. -/
theorem strategyProof_iff_monotonicity {Alt Voter : Type*} (F : SocialChoiceFunction Alt Voter) :
    (IsStrategyProof F ↔ IsSingleVoterMonotone F) ∧
      (Finite Voter → (IsSingleVoterMonotone F ↔ IsMaskinMonotone F)) :=
  ⟨(isStrategyProof_iff_monotone F).1, fun h =>
    (isStrategyProof_iff_monotone F).1.symm.trans ((isStrategyProof_iff_monotone F).2 h)⟩

end MathlibExt.GameTheory.SocialChoice.GibbardSatterthwaiteWanted
