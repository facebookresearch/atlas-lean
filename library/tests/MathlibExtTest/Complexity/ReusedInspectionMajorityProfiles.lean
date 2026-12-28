/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ReusedInspectionMajorityProfiles
import Mathlib.Tactic

-- For two names, compute raw pass frequencies from fresh Bernoulli
-- tickets. In the second and third cohorts explicitly mix a shared
-- inspection with two independent approvals or a fresh majority.
example :
    let pass := fun (e q w : ℚ) => (e*q,e*(w*q+(1-w)*q^2),
      e*(w*q+(1-w)*(q^3+3*q^2*(1-q))))
    let A := pass 2 (1/3) (1/4); let B := pass 1 (2/3) (1/4)
    let C := pass 52 (261/767) (153/920); let D := pass 29 (36/59) (153/920)
    A.1*D.1=B.1*C.1 ∧ A.2.1*D.2.1=B.2.1*C.2.1 ∧ A.2.2*D.2.2=B.2.2*C.2.2 := by norm_num
