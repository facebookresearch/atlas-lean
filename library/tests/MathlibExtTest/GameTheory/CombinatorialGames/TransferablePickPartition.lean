/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.CombinatorialGames.TransferablePickPartition
import Mathlib.Tactic

open MathlibExt.GameTheory.TransferablePickPartition

example : margin [1, 2, 3]=0 ∧ margin [3, 1, 2]=2 := by decide
