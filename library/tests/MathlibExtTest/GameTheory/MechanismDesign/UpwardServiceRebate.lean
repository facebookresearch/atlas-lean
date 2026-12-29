/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.UpwardServiceRebate
import Mathlib.Tactic

open MathlibExt.GameTheory.UpwardServiceRebate

example : profit (Equiv.refl (Fin 1)) 1 (fun _ => 0) (fun _ => 1)=0 := by norm_num [profit]
