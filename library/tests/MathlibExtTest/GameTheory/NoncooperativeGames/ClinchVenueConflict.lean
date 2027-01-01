/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.NoncooperativeGames.ClinchVenueConflict
import Mathlib.Tactic

open MathlibExt.GameTheory.ClinchVenueConflict

example : count 28 5=3 ∧ count 28 2=0 ∧ count 7 3=3 := by decide
