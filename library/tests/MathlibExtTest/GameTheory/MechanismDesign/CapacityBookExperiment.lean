/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.CapacityBookExperiment
import Mathlib.Tactic

open MathlibExt.GameTheory.CapacityBookExperiment

example : book 1 0 0 0 3=5 := by norm_num [book]
