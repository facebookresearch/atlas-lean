/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SocialChoice.PluralityLastPlace
import Mathlib.Tactic

open MathlibExt.GameTheory.PluralityLastPlace

-- For 100 voters and three candidates, 34 first-place votes can beat 33 and 33.
example : (100 + 2 * 2) / (2 + 1) = 34 ∧ 100 - (100 + 2 * 2) / (2 + 1) = 66 := by decide
example : (4 + 2 * 2) / (2 + 1) = 2 ∧ (1 + 2 * 3) / (3 + 1) = 1 := by decide
