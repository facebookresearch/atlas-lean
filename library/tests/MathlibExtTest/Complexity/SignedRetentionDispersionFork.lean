/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.SignedRetentionDispersionFork
import Mathlib.Tactic

-- Compare a mixture of (-1/4,1/2) with its reflected pair at a NONZERO
-- prescribed mean. Compute marginal products under shared and private
-- draws. The shared fractions differ. A larger target covariance can fit
-- only the first orientation, even at complete sharing in the second.
example :
    let lo := -(1/4 : ℚ); let hi := (1/2 : ℚ); let m := (1/8 : ℚ)
    let weight := fun (a b : ℚ) => (m-a)/(b-a)
    let E := fun a b (k : ℕ) => (1-weight a b)*a^k+weight a b*b^k
    let c := fun a b (r : ℚ) (k : ℕ) => r*E a b (2*k)+(1-r)*(E a b k)^2-(E a b k)^2
    (∀ k∈[1,2,3],c lo hi (5/18) k=c (-hi) (-lo) (1/2) k) ∧
      c (-hi) (-lo) 1 1<c lo hi (3/4) 1 ∧ E lo hi 1=E (-hi) (-lo) 1 := by
  norm_num [List.mem_cons]
