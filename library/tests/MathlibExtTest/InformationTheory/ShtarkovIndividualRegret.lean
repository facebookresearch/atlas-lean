/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.ShtarkovIndividualRegret

open InformationTheory

-- Each binary model can put all its mass at a different point.
example := shtarkov_individual_regret (fun b : Bool => PMF.pure b)
