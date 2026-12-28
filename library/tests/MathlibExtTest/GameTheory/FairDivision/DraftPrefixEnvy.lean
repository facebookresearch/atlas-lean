/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.FairDivision.DraftPrefixEnvy
import Mathlib.Tactic

open MathlibExt.GameTheory.DraftPrefixEnvy

-- In two rounds the rival choosing first can take the only approved item.
example : Sincere ({0} : Finset (Fin 2)) {0} := by unfold Sincere; decide
