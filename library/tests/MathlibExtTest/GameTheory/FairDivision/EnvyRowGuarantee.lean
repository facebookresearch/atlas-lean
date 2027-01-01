/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.FairDivision.EnvyRowGuarantee
import Mathlib.Tactic

open MathlibExt.GameTheory.EnvyRowGuarantee

example : Row (fun _ : Fin 2 => 1 / 8) (1 / 4) (fun _ => 3 / 8) := by norm_num [Row]
example : Row (fun _ : Fin 2 => 1) 0 (fun _ => 1 / 2) := by norm_num [Row]
