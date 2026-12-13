/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.TernaryDiscoveryClockBand
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

-- A single collision frequency can conceal different ternary sources even above
-- one half. Conditioning the discovery time on the initial label separates them.
example :
    let p := (![15/24,8/24,1/24] : Fin 3 → ℚ); let q := (![16/24,5/24,3/24] : Fin 3 → ℚ)
    let C := fun (w : Fin 3 → ℚ) => ∑ i,(w i)^2
    let T := fun (w : Fin 3 → ℚ) => ∑ i,w i*(1+(1-w i)⁻¹)
    (∑ i,p i)=1 ∧ (∑ i,q i)=1 ∧ C p=C q ∧ 1/2<C p ∧ T p≠T q := by
  intro p q C T; norm_num [p,q,C,T,Fin.sum_univ_three]
