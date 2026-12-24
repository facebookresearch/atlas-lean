/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.QuadraticExtensionIsotropyBinarySubform

open MetaMathlibExt

example {K ι : Type*} [Field K] [Fintype ι] (a : K) (ha : ¬ IsSquare a) (h2 : (2 : K) ≠ 0)
    (w : ι → K) (hn : ∀ i, w i ≠ 0) (h : ∀ x : ι → K, (∑ i, w i * x i ^ 2) = 0 → x = 0)
    (e : ∃ z : ι → QuadraticAlgebra K a 0, z ≠ 0 ∧
      (∑ i, algebraMap K (QuadraticAlgebra K a 0) (w i) * z i ^ 2) = 0) :
    ∃ x y : ι → K, LinearIndependent K ![x,y] := by
  obtain ⟨x,y,li,_⟩ := (quadratic_extension_isotropy_binary_subform a ha h2 w hn h).mp e
  exact ⟨x,y,li⟩
