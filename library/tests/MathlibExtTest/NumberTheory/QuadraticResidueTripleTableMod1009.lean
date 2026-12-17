/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.QuadraticResidueTripleTableMod1009

open MetaMathlibExt Finset

example [Fact (Nat.Prime 1009)] : ((range 1009).filter (fun a : ℕ ↦
    legendreSym 1009 a = 1 ∧ legendreSym 1009 (a + 1 : ℕ) = 1 ∧
    legendreSym 1009 (a + 2 : ℕ) = 1)).card = 128 := quadratic_residue_triple_table_mod_1009 0
