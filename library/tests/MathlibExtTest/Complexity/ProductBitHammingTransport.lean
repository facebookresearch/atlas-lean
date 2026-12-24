/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ProductBitHammingTransport
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open MathlibExt.Probability Finset
open scoped BigOperators

open Set

example {I : Type*} [Fintype I] [DecidableEq I] (p : I → ℝ)
    (hp : ∀ i, p i ∈ Icc (0 : ℝ) 1) :
    let mass := fun x : I → Bool => ∏ i, if x i then p i else 1-p i
    ∃ J : (I → Bool) → (I → Bool) → ℝ, (∀ x, (∑ y,J x y)=mass x) ∧
      (∑ x,∑ y,J x y*(∑ i, if x i=y i then (0:ℝ) else 1))=0 := by
  intro mass
  obtain ⟨J,h,e⟩ := (product_bit_hamming_transport p p (fun _ => 1) hp hp (fun _ => zero_le_one)).1
  exact ⟨J,h.2.1,by simpa using e.symm⟩
