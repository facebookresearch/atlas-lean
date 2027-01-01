/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.MersenneNineteenLucasLehmerResidueTable

open MetaMathlibExt LucasLehmer

example : sMod 19 16 = 523263 ∧ sMod 19 17 = 0 :=
  ⟨mersenne_nineteen_lucas_lehmer_residue_table.1 14,
    mersenne_nineteen_lucas_lehmer_residue_table.1 15⟩
