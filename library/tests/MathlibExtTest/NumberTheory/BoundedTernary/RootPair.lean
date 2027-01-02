/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.BoundedTernary.RootPair

open MathlibExt.NumberTheory.BoundedTernary

-- The same value of n can have residue zero modulo one and a nonzero residue at 7.
example :
    let p : RootDatum 2 := ⟨1, 0, -2, by decide, by decide, ⟨1, 0, by decide⟩⟩
    let q : RootDatum 2 := ⟨7, 3, 1, by decide, by decide, ⟨1, -1, by decide⟩⟩
    p.root (Real.sqrt 2) ≠ q.root (Real.sqrt 2) ∧
      (p.a : ℝ) * q.a * (p.root (Real.sqrt 2) - q.root (Real.sqrt 2)) *
        (p.root (-Real.sqrt 2) - q.root (-Real.sqrt 2)) = 2 * (2 : ℝ) - p.pairing q := by
  intro p q
  refine ⟨p.root_ne q irrational_sqrt_two (by decide), ?_⟩
  simpa using p.root_product q (t := Real.sqrt 2) (by simp)
