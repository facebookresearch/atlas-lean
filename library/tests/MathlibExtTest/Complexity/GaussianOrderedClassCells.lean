/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.GaussianOrderedClassCells
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open MathlibExt.Probability Finset
open scoped BigOperators

open Real

example {n : ℕ} (u w : Fin n → ℝ) (hu : StrictMono u) (hw : ∀ i, 0 < w i)
    (v : ℝ) (hv : 0 < v) (i j : Fin n) (ji : j < i) (x y : ℝ) (xy : x<y) :
    let f := fun (l : Fin n) t => w l*exp (-((t-u l)^2)/(2*v))
    (∀ l,f l x≤f i x) → ¬∀ l,f l y≤f j y := by
  intro f a b
  exact ji.not_ge ((gaussian_ordered_class_cells u w hu hw v hv).2.2 i j x y xy a b)
