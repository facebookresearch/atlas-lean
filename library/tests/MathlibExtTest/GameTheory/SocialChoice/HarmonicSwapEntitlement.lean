/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SocialChoice.HarmonicSwapEntitlement
import Mathlib.Tactic

open MathlibExt.GameTheory.HarmonicSwapEntitlement

example : credit ({0, 1} : Finset ℕ) true = 1 / 3 := by norm_num [credit]
