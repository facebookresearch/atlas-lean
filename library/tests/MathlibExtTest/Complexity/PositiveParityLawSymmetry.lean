/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.PositiveParityLawSymmetry
import Mathlib.Tactic

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} (B : Finset (Finset (Fin n))) (e : (∅ : Finset (Fin n))∈B)
    (w : Finset (Fin n) → ℝ) (pw : ∀ s∈B,0<w s) :
    let f := fun x : BoolCube n => ∑ S∈B,w S*cubeChi n S x
    ¬∀ t : ℝ,(univ.filter fun x => f x=t).card=(univ.filter fun x => f x= -t).card := by
  intro f h; obtain ⟨a,all⟩ := (positive_parity_law_symmetry B w pw).2.1.mp h
  have z := all ∅ e; norm_num [cubeChi] at z
