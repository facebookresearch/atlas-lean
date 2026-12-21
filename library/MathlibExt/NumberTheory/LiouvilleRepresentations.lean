/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Transcendental.Liouville.Residual
import Mathlib.Topology.Baire.BaireMeasurable
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Sums and products of Liouville numbers

## References

* P. Erdős, [*Representations of real numbers as sums and products of Liouville numbers*](https://static.renyi.hu/~p_erdos/1962-18.pdf#page=1),
  Michigan Math. J. 9 (1962), theorem on p. 59.
-/

open Filter

/-- **Representations by Liouville numbers.** Every nonzero real number is both the sum of two
Liouville numbers and the product of two Liouville numbers.

Source: P. Erdős, [*Representations of real numbers as sums and products of Liouville numbers*](https://static.renyi.hu/~p_erdos/1962-18.pdf#page=1),
Michigan Math. J. 9 (1962), theorem on p. 59. -/
public theorem Liouville.exists_sum_and_product (t : ℝ) (ht : t ≠ 0) :
    (∃ x y, Liouville x ∧ Liouville y ∧ t = x + y) ∧
      (∃ u v, Liouville u ∧ Liouville v ∧ t = u * v) := by
  have pull (f : ℝ → ℝ) (hf : Continuous f) (ho : IsOpenMap f) :
      ∀ᶠ x in residual ℝ, Liouville (f x) :=
    (tendsto_residual_of_isOpenMap hf ho).eventually eventually_residual_liouville
  have witness {P : ℝ → Prop} (h : ∀ᶠ x in residual ℝ, P x) : ∃ x, P x :=
    (dense_of_mem_residual (s := {x | P x}) h).nonempty
  constructor
  · have h := pull (fun x ↦ t + -x) (by fun_prop) ((Homeomorph.addLeft t).isOpenMap.comp
        (isOpenMap_neg ℝ))
    obtain ⟨x, hx, hy⟩ := witness (eventually_residual_liouville.and h)
    exact ⟨x, t + -x, hx, hy, by ring⟩
  · have h₁ := pull Real.exp Real.continuous_exp Real.isOpenEmbedding_exp.isOpenMap
    have h₂ := pull (fun x ↦ t * Real.exp (-x)) (by fun_prop)
      ((Homeomorph.mulLeft₀ t ht).isOpenMap.comp (Real.isOpenEmbedding_exp.isOpenMap.comp
        (isOpenMap_neg ℝ)))
    obtain ⟨x, hu, hv⟩ := witness (h₁.and h₂)
    exact ⟨Real.exp x, t * Real.exp (-x), hu, hv, by rw [Real.exp_neg]; field_simp⟩
