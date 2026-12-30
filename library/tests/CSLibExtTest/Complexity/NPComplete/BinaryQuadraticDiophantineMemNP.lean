/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.BinaryQuadraticDiophantineMemNP

open MetaMathlibExt.Complexity.NPComplete.BinaryQuadraticDiophantine

example : binaryQuadraticDiophantineDec ∈ Cslib.Complexity.NP :=
  binaryQuadraticDiophantine_mem_NP

-- A denominator can share factors with the final modulus. The transition squares 2 and
-- divides by 2, preserving the point and the norm while halving the modulus.
example : Step 100 2 ⟨12, 2, 0, 4, 0, 0, 0⟩ ⟨6, 2, 0, 4, 2, 1, 0⟩ := by
  norm_num [Step, Row.rep, Row.factor, matches_iff, Zsqrtd.norm_def, value, sq]

-- Both residues of the numerator agree with twice the proposed representative modulo 3,
-- and the norm identity holds. But (1, 1) cannot be divided by 2 integrally.
example : Matches 3 (⟨1, 1⟩ : ℤ√(1 : ℤ)) ⟨4, 4⟩ ∧
    ¬ Step 100 1 ⟨6, 1, 0, 1, 0, 0, 0⟩ ⟨3, 2, 2, 0, 2, 1, 1⟩ := by
  norm_num [Step, Row.rep, Row.factor, matches_iff, Zsqrtd.norm_def, value, sq]

-- A negative leading coefficient and a nonnegative solution on an axis.
example : BinaryQuadraticDiophantineFeasible
    ((0, 1), (0, 0), (0, 0), (0, 0), (0, 0), (4, 0)) :=
  ⟨2, 0, by decide⟩
