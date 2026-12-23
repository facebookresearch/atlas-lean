/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.MallowsRepresentationImage
import Mathlib.Tactic.NormNum

/-! # Tests for the image of the Mallows representation -/

open MetaMathlibExt MallowsLetter

-- At either rational cut, equality selects the child on its right.
example : mallowsRep (1 / 2) 0 = M ∧ mallowsRep (2 / 3) 0 = R := by
  norm_num [mallowsRep, mallowsInterval, mallowsChoose, mallowsInsert, natPairToReal]

-- A constant middle path, unlike a constant left or right path, has an irrational preimage.
example : ∃ α ∈ Set.Ioo (0 : ℝ) 1, Irrational α ∧ ∀ n, mallowsRep α n = M := by
  have h : (fun _ : ℕ => M) ∈ mallowsRep '' {α : ℝ | α ∈ Set.Ioo 0 1 ∧ Irrational α} := by
    rw [image_mallowsRep]
    constructor <;> rintro ⟨n, hn⟩ <;> cases hn n le_rfl
  obtain ⟨α, ⟨hα, hi⟩, hrep⟩ := h
  exact ⟨α, hα, hi, congrFun hrep⟩

-- A nonempty prefix before an extreme constant tail does not put the word in the image.
example (b : MallowsLetter) (hb : b = L ∨ b = R) :
    (fun n : ℕ => if n = 0 then M else b) ∉
      mallowsRep '' {α : ℝ | α ∈ Set.Ioo 0 1 ∧ Irrational α} := by
  rw [image_mallowsRep]
  intro h
  have tail (n : ℕ) (hn : 1 ≤ n) : (if n = 0 then M else b) = b :=
    ite_eq_right (by omega)
  rcases hb with rfl | rfl
  · exact h.1 ⟨1, tail⟩
  · exact h.2 ⟨1, tail⟩
