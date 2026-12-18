/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SocialChoice.GibbardSatterthwaite

open MathlibExt.GameTheory.SocialChoice.GibbardSatterthwaiteWanted

private def naturalBallot (_ : Unit) : StrictTotalOrder ℕ :=
  ⟨(· < ·), lt_irrefl, lt_trans, lt_or_gt_of_ne⟩

-- Lifting 1 and 3 puts 3 above 0, but preserves 1 above 3 and 0 above 2.
example : let r := raisePair naturalBallot 1 3 (); r.lt 1 3 ∧ r.lt 3 0 ∧ r.lt 0 2 := by
  dsimp [raisePair, raiseOrder, naturalBallot, StrictTotalOrder.lt]
  decide

-- Even for an infinite set of alternatives, the diagonal is weakly but not strictly ranked.
example {V : Type*} [Finite V] (F : SocialChoiceFunction ℕ V) (hs : IsStrategyProof F)
    (ho : IsOnto F) (p : Profile ℕ V) (a : ℕ) :
    F (raisePair p a a) = a ∧
      ¬ (inducedSocialWelfareFunction F hs ho p).lt a a := by
  exact ⟨(inducedSocialWelfareFunction_weak_iff F hs ho p a a).mp (Or.inl rfl),
    (inducedSocialWelfareFunction F hs ho p).irrefl a⟩

open Classical in
-- For distinct alternatives, the weak rule reduces to the strict pairwise choice.
example {A V : Type*} [Finite V] (F : SocialChoiceFunction A V) (hs : IsStrategyProof F)
    (ho : IsOnto F) (p : Profile A V) {a b : A} (hab : a ≠ b) :
    (inducedSocialWelfareFunction F hs ho p).lt a b ↔ F (raisePair p a b) = a := by
  simpa only [hab, false_or] using inducedSocialWelfareFunction_weak_iff F hs ho p a b
