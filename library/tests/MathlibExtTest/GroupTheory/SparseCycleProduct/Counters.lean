/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.SparseCycleProduct.Counters

namespace MathlibExt.GroupTheory.SparseCycleProduct

private def first : Counter := ⟨(5, 0), 1, {14}⟩
private def second : Counter := ⟨(5, 0), 15, 0⟩

example : Transition 15 1 second first second := by
  have ha : Valid 15 first := ⟨by decide, by decide, by simp [first], by simp [first]⟩
  have hb : Valid 15 second := ⟨by decide, by decide, by simp [second], by simp [second]⟩
  exact State.progress ⟨hb, ha, hb, by simp [first, second],
    by simp [Short, first, second]⟩ (by decide)

private def fixed : Counter := ⟨(5, 0), 125, {1}⟩

example : Transition 126 3 fixed fixed fixed := by
  have h : Valid 126 fixed := ⟨by decide, by decide, by simp [fixed], by simp [fixed]⟩
  exact State.progress ⟨h, h, h, by simp [fixed], fun _ => by decide⟩ (by decide)

end MathlibExt.GroupTheory.SparseCycleProduct
