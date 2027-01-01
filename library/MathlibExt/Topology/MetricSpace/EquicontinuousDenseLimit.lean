/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.MetricSpace.Defs
public import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.Order.Real

/-!
# Equicontinuous sequences converging on a dense set

Let `F n : X → E` be an equicontinuous sequence of maps from a pseudometric space into a complete
metric space. If `F n a` converges for every `a` in a dense set `A`, then `F n x` converges for
every `x`, and the limit is continuous and agrees with the given limits on `A`.

Each `(F n x)` is Cauchy by equicontinuity and density; the limit inherits the uniform modulus of
continuity.

## Main results

* `Equicontinuous.exists_continuous_tendsto_of_dense`
-/

@[expose] public section

open Filter Metric Set
open scoped NNReal Topology

namespace Equicontinuous

/-- An equicontinuous sequence `F n : X → E` into a complete metric space that converges pointwise
to `g` on a dense set `A` converges pointwise on all of `X` to a continuous `φ` extending `g`. -/
theorem exists_continuous_tendsto_of_dense
    {X E : Type*} [PseudoMetricSpace X] [MetricSpace E] [CompleteSpace E]
    (A : Set X) (hA : Dense A)
    (F : ℕ → X → E) (g : A → E)
    (hF : Equicontinuous F)
    (hconv : ∀ a : A, Tendsto (fun n => F n a) atTop (𝓝 (g a))) :
    ∃ φ : X → E,
      Continuous φ ∧
      (∀ x, Tendsto (fun n => F n x) atTop (𝓝 (φ x))) ∧
      (∀ a : A, φ a = g a) := by
  have hcauchy (x : X) : CauchySeq (F · x) := by
    refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
    obtain ⟨δ, hδ, hclose⟩ := Metric.equicontinuousAt_iff.mp (hF x) (ε / 3) (by positivity)
    obtain ⟨a, ha, hxa⟩ := hA.exists_dist_lt x hδ
    rw [dist_comm] at hxa
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp (hconv ⟨a, ha⟩).cauchySeq (ε / 3) (by positivity)
    refine ⟨N, fun m hm n hn => ?_⟩
    linarith [dist_triangle4_right (F m x) (F n x) (F m a) (F n a), hclose a hxa m,
      hclose a hxa n, hN m hm n hn]
  choose φ hφ using fun x => cauchySeq_tendsto_of_complete (hcauchy x)
  exact ⟨φ, (tendsto_pi_nhds.mpr hφ).continuous_of_equicontinuous hF, hφ,
    fun a => tendsto_nhds_unique (hφ a) (hconv a)⟩

end Equicontinuous
