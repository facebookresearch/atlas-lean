/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.AsymmetricConfirmationMemory
import Mathlib.Tactic

-- Start two equally frequent classes at propensities 1/4 and 1/2.
-- Continue a positive with fresh probability 1/2, a negative with 2/3.
-- Difference the three actual survival bins separately in each cohort,
-- then check the two views of the same tilted mean and variance.
example :
    let cont := fun (w x y a : ℚ) (k : ℕ) => w*(1-a*(1-x))^k+(1-w)*(1-a*(1-y))^k
    let diff := fun (s : ℕ → ℚ) => (1-s 1,1-2*s 1+s 2,1-3*s 1+3*s 2-s 3)
    let pos := diff (cont (1/3) (1/4) (1/2) (1/2))
    let neg := diff (cont (3/5) (3/4) (1/2) (2/3))
    pos.1=(1/2)*(7/32)/(3/8) ∧ neg.1=(2/3)*(7/32)/(5/8) ∧
      pos.2.1/pos.1=(1/2)*(1-11/28) ∧ neg.2.1/neg.1=(2/3)*(11/28) ∧
      pos.2.2/pos.1-(pos.2.1/pos.1)^2=(1/2)^2*(3/196) ∧
        neg.2.2/neg.1-(neg.2.1/neg.1)^2=(2/3)^2*(3/196) := by norm_num
