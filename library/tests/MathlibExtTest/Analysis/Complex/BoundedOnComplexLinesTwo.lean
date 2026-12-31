/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Complex.BoundedOnComplexLinesTwo

/-! # Tests for `BoundedOnComplexLinesTwo` -/

open MathlibExt.Analysis.ComplexLines

example (f : (Fin 2 → ℂ) → ℂ) (hf : Differentiable ℂ f)
    (h : {L : Submodule ℂ (Fin 2 → ℂ) | IsOriginLine L ∧ BoundedOnLine f L}.Infinite) :
    ∀ x, f x = f 0 :=
  eq_at_zero_of_entire_bounded_on_infinitely_many_lines_two f hf h

example (c : ℂ) (x : Fin 2 → ℂ) :
    (fun _ : Fin 2 → ℂ => c) x = (fun _ : Fin 2 → ℂ => c) 0 := by
  refine eq_at_zero_of_entire_bounded_on_infinitely_many_lines_two
    (fun _ => c) (differentiable_const c) ?_ x
  have hinj : Function.Injective (fun t : ℂ => Submodule.span ℂ {![1, t]}) := by
    intro s t h
    dsimp only at h
    have hmem : (![1, s] : Fin 2 → ℂ) ∈ Submodule.span ℂ {![1, t]} :=
      h ▸ Submodule.subset_span (Set.mem_singleton _)
    obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.mp hmem
    have h0 : k = 1 := by simpa using congrFun hk 0
    simpa [h0] using (congrFun hk 1).symm
  refine (Set.infinite_range_of_injective hinj).mono ?_
  rintro _ ⟨t, rfl⟩
  refine ⟨⟨![1, t], ?_, rfl⟩, ⟨‖c‖, fun _ _ => le_rfl⟩⟩
  intro hz
  have := congrFun hz 0
  simp at this
