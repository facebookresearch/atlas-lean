/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SocialChoice.ExtremalCandidate

open MathlibExt.GameTheory.SocialChoice ArrowWanted ExtremalCandidate

-- Even under disagreement about the ends of the order, the candidate cannot sit between two others.
example {A V : Type*} (F : SocialWelfareFunction A V) (hP : IsPareto F) (hI : IsIIA F)
    (P : Profile A V) (a b c : A) (ha : a ≠ b) (hc : c ≠ b) (he : ∀ i, Extremal (P i).lt b) :
    ¬ ((F P).lt a b ∧ (F P).lt b c) := by
  intro ⟨hab, hbc⟩
  rcases extremal_social_rank F hP hI P b he with top | bot
  · exact (F P).irrefl a ((F P).trans hab (top a ha))
  · exact (F P).irrefl b ((F P).trans hbc (bot c hc))
