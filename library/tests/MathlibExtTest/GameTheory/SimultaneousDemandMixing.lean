/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SimultaneousDemandMixing
import Mathlib.Tactic

open MathlibExt.GameTheory.SimultaneousDemandMixing

example : Best 1 (fun _ => 1) (fun _ => 1) := by intro i h; interval_cases i; norm_num
