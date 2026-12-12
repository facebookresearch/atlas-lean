/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.MeasureTheory.Function.SignedSimpleApprox

open MeasureTheory Filter
open scoped Topology

-- Both infinite signs can occur in one target, without infinite-valued approximants.
example : ∃ s : ℕ → SimpleFunc Bool ℝ,
    Tendsto (fun n ↦ (s n false : EReal)) atTop (𝓝 ⊥) ∧
    Tendsto (fun n ↦ (s n true : EReal)) atTop (𝓝 ⊤) := by
  let f : Bool → EReal := fun b ↦ if b then ⊤ else ⊥
  have hf : Measurable f := .of_discrete
  obtain ⟨s, _, _, hs, _⟩ := SimpleFunc.exists_signed_simple_approx hf
  exact ⟨s, by simpa [f] using hs false, by simpa [f] using hs true⟩

-- Uniform approximation uses the ordinary real metric, even for negative target values.
example {α : Type*} [MeasurableSpace α] : ∃ s : ℕ → SimpleFunc α ℝ,
    TendstoUniformly (fun n x ↦ s n x) (fun _ ↦ (-3 : ℝ)) atTop := by
  obtain ⟨s, _, _, _, hu⟩ := SimpleFunc.exists_signed_simple_approx
    (measurable_const : Measurable (fun _ : α ↦ ((-3 : ℝ) : EReal)))
  refine ⟨s, ?_⟩
  simpa using hu ⟨3, fun _ ↦ by norm_num [EReal.abs_def]⟩
