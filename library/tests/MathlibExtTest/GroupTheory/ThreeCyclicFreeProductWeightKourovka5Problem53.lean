/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.ThreeCyclicFreeProductWeightKourovka5Problem53

open MathlibExt.GroupTheory.ThreeCyclicFreeProductWeightKourovka5Problem53Wanted

-- Use the presentation directly, in an order with the even prime last.
example (g : PresentedGroup ({FreeGroup.of 0 ^ 3, FreeGroup.of 1 ^ 5, FreeGroup.of 2 ^ 2} :
    Set (FreeGroup (Fin 3)))) : Subgroup.normalClosure {g} ≠ ⊤ :=
  threeCyclicFreeProductNotNormallyMonogenic_holds 3 5 2 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) g
