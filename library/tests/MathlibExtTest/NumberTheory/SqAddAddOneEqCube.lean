/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SqAddAddOneEqCube

/-! # Tests for cubes of the form $u^2 \pm u + 1$ -/

open MetaMathlibExt

example : (∃ v : ℤ, (-19 : ℤ) ^ 2 + (-19) + 1 = v ^ 3) ∧
    ¬ ∃ v : ℤ, (-19 : ℤ) ^ 2 - (-19) + 1 = v ^ 3 := by
  rw [(sq_add_add_one_eq_cube_iff (-19)).1, (sq_add_add_one_eq_cube_iff (-19)).2]
  decide

example : (∃ v : ℤ, (1 : ℤ) ^ 2 - 1 + 1 = v ^ 3) ∧
    ¬ ∃ v : ℤ, (1 : ℤ) ^ 2 + 1 + 1 = v ^ 3 := by
  rw [(sq_add_add_one_eq_cube_iff 1).2, (sq_add_add_one_eq_cube_iff 1).1]
  decide

example (u : ℤ) (hp : ∃ v : ℤ, u ^ 2 + u + 1 = v ^ 3)
    (hm : ∃ v : ℤ, u ^ 2 - u + 1 = v ^ 3) : u = 0 := by
  rw [(sq_add_add_one_eq_cube_iff u).1] at hp
  rw [(sq_add_add_one_eq_cube_iff u).2] at hm
  omega
