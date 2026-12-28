/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SocialChoice.FixedWidthApprovalEqualization
import Mathlib.Tactic

open MathlibExt.GameTheory.FixedWidthApprovalEqualization

example : extra 1 ([{0, 1},{1, 2}] : List (Finset ℕ))=2 := by decide
