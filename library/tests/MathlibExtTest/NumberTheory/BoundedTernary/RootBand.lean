/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.BoundedTernary.RootBand
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open MathlibExt.NumberTheory.BoundedTernary

example :
    let p : RootDatum 2 := ⟨1, 0, -2, by decide, by decide, ⟨1, 0, by decide⟩⟩
    let q : RootDatum 2 := ⟨7, 3, 1, by decide, by decide, ⟨1, -1, by decide⟩⟩
    (9 : ℝ) ≤ 4 * 2 * 8 ^ 3 * |p.root (Real.sqrt 2) - q.root (Real.sqrt 2)| := by
  intro p q
  have h0 := Real.sqrt_nonneg 2
  have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hp : p.InBand (Real.sqrt 2) 8 := by
    norm_num [RootDatum.InBand, p]
    constructor <;> nlinarith
  have hq : q.InBand (Real.sqrt 2) 8 := by
    norm_num [RootDatum.InBand, q]
    constructor <;> nlinarith
  have h := (hp.offset hq (by nlinarith) (by simp)
    irrational_sqrt_two (by norm_num) (by decide)).2
  norm_num [RootDatum.pairing, p, q] at h
  norm_num
  exact h
