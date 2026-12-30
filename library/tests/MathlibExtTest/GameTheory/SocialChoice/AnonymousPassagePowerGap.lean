/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SocialChoice.AnonymousPassagePowerGap
import Mathlib.Tactic

open MathlibExt.GameTheory.AnonymousPassagePowerGap

example : passes {0, 1} (fun _ => 4) 8 2={{0, 1}} := by decide
