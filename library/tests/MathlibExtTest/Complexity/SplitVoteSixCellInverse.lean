/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.SplitVoteSixCellInverse
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

-- Under the independent flip model, p = (1+h)/2 is the probability of a latent plus sign.
-- Condition on that sign to obtain the two unnormalized orientation weights.
example (p a b c : ℝ) :
    let Z := a+b+c+a*b+a*c+b*c
    let plus := p*a+(1-p)*b*c; let minus := (1-p)*a+p*b*c
    let split := plus+minus+(p*b+(1-p)*a*c)+((1-p)*b+p*a*c)+
      (p*c+(1-p)*a*b)+((1-p)*c+p*a*b)
    split=Z ∧ plus+minus=a+b*c ∧ plus-minus=(2*p-1)*(a-b*c) := by
  intro Z plus minus split; dsimp [Z,plus,minus,split]; exact ⟨by ring,by ring,by ring⟩

-- If each dissenter stratum is normalized separately, the reader odds and the
-- latent bias below are indistinguishable. The dissenter frequencies separate them.
example :
    let R := fun (h a b c : ℚ) => h*(a-b*c)/(a+b*c)
    let W := fun (a b c : ℚ) => (a+b*c)/(a+b+c+a*b+a*c+b*c)
    R (1/2) (1/4) (1/2) (1/2)=R (3/8) (1/9) (1/3) (1/3) ∧
      R (1/2) (1/2) (1/4) (1/2)=R (3/8) (1/3) (1/9) (1/3) ∧
      W (1/4) (1/2) (1/2)≠W (1/9) (1/3) (1/3) := by
  intro R W; norm_num [R,W]
