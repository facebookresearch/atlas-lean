/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Dynamics.BernoulliShiftFactorNonamenableAMR11Problem0034

open MathlibExt.Dynamics.BernoulliShiftFactorNonamenableAMR11Problem0034Wanted

-- The equivariance clause is pointwise, even on constant inputs, and uses left translation.
example (G : Type) [Group G] [Countable G] (h : ¬ IsAmenable G) :
    ∃ f : (G → Fin 2) → G → Fin 3,
      MeasureTheory.MeasurePreserving f (twoShiftMeasure G) (threeShiftMeasure G) ∧
      ∀ (x : G → Fin 2) (a g : G), f (fun b => x (a⁻¹ * b)) g = f x (a⁻¹ * g) := by
  obtain ⟨f, hm, he, hp⟩ := nonamenableTwoShiftFactorsOntoThreeShift_holds G h
  exact ⟨f, ⟨hm, hp⟩, fun x a g => congrFun (he a x) g⟩

-- A parallel edge prevents an edge from being a bridge even when the endpoint pair is unique.
open MathlibExt.Dynamics.BernoulliFactor in
example {G : Type} [Group G] (g : G) (i j : Fin 1 → Fin 2) (hne : i ≠ j) :
    ¬ bridge (fun _ => g) {(1, i), (1, j)} (1, i) := by
  intro h
  apply h.2
  refine ⟨[(false, j)], by simp [step], ?_, ?_⟩
  · have hg : g ≠ 1 := by
      intro hg
      exact h.2 ⟨[], by simp [hg], by simp [visits], by simp [labels]⟩
    simp [visits, step, hg]
  · simp [labels, label, step, Ne.symm hne]
