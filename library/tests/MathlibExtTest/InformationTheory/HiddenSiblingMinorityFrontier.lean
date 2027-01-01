/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.HiddenSiblingMinorityFrontier
import Mathlib.Tactic

open InformationTheory Set

-- On the threshold, coloring different dissent positions differently costs worst-case accuracy.
example (x y w : ℝ) (xi : x ∈ Icc (-1 : ℝ) 1) (yi : y ∈ Icc (-1 : ℝ) 1)
    (wi : w ∈ Icc (-1 : ℝ) 1) :
    let K := fun x y w : ℝ => 27/22-21/44*x+21/88*(y+w)
    min (K x y w) (min (K y w x) (K w x y))=27/22 ↔ x=y ∧ y=w := by
  intro K
  have h := (hidden_sibling_minority_frontier (1/4) (3/4) (6/11) (by norm_num)
    (by constructor <;> norm_num) (by norm_num)).2 1 (by constructor <;> norm_num) x xi y yi w wi
  norm_num [K,sub_eq_add_neg] at h ⊢; exact h
