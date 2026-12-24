/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.FourSquareClassesOfTheFifthEtaPower
meta import MathlibExt.NumberTheory.FourSquareClassesOfTheFifthEtaPower

#print axioms MetaMathlibExt.four_square_classes_of_the_fifth_eta_power_and_their_weight_four_coefficients

open MetaMathlibExt.BuzzardEta

-- `chi` at small arguments: $(12/5)=-1$, $(12/7)=-1$, $(12/11)=1$, $(12/1)=1$.
#guard chi 5 == -1 && chi 7 == -1 && chi 11 == 1 && chi 1 == 1

-- `hecke` on the indicator of zero at `p = 5`, `n = 0`: $1 + 0 + 5^3 = 126$.
#guard hecke (fun n => if n = 0 then 1 else 0) 5 0 == 126

-- `liftC` of the constant function one at `t = 1`, `n = 1`.
#guard liftC (fun _ => 1) 1 1 == 1

-- `liftC` at `t = 5`, `n = 5` on the indicator of `125`: only `d = 1` contributes.
#guard liftC (fun m => if m = 125 then 1 else 0) 5 5 == 1

/-- The main theorem at the first square class: $a_5$ is the first seed. -/
example : coefficient (classes 0) = seeds 0 :=
  MetaMathlibExt.four_square_classes_of_the_fifth_eta_power_and_their_weight_four_coefficients.2.1 0
