/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.MetricSpace.ProperSpace

/-! # Countably many continuous tests for uniform approximation -/

open TopologicalSpace

namespace DenseTests

/-- **Countable dense tests.** If $K$ is a compact metric space, then $C(K,\mathbb R)$ is
separable in the uniform norm. There is a single countable dense set $D$ such that for every
$f \in C(K,\mathbb R)$ and every $\varepsilon > 0$, some $g \in D$ satisfies
$\lVert f-g\rVert = \sup_{x\in K}|f(x)-g(x)| < \varepsilon$. If $K$ is empty, every map
has norm zero.

Source: [C. Guo, notes on *Introduction to Geometric Measure Theory* (§2.7, Theorem 2.52 and
proof, pp. 24–25, separability)][guo2018geometric] (not read; unverified).

Source: [The Mathlib Community, *Mathlib* (ContinuousMap.instSeparableSpace,
ContinuousMap.tendsto_iff_tendstoUniformly, TopologicalSpace.exists_countable_dense,
Dense.exists_dist_lt, ContinuousMap.norm_eq_iSup_norm, Real.norm_eq_abs and
norm_of_subsingleton)][mathlib-v4-36-0] (not read; unverified). -/
public theorem tests (K : Type*) [MetricSpace K] [CompactSpace K] :
    SeparableSpace C(K, ℝ) ∧
    (∃ D : Set C(K, ℝ), D.Countable ∧ Dense D ∧
      ∀ f : C(K, ℝ), ∀ ε : ℝ, 0 < ε → ∃ g ∈ D, ‖f - g‖ = ⨆ x, |f x - g x| ∧ ‖f - g‖ < ε) ∧
    (IsEmpty K → ∀ f : C(K, ℝ), ‖f‖ = 0) := by
  have hsep : SeparableSpace C(K, ℝ) := ContinuousMap.instSeparableSpace
  obtain ⟨D, hcount, hdense⟩ := hsep.exists_countable_dense
  refine ⟨hsep, ⟨D, hcount, hdense, ?_⟩, ?_⟩
  · intro f ε hε
    obtain ⟨g, hg, hfg⟩ := hdense.exists_dist_lt f hε
    refine ⟨g, hg, ?_, by rwa [← dist_eq_norm]⟩
    simp only [ContinuousMap.norm_eq_iSup_norm, ContinuousMap.sub_apply, Real.norm_eq_abs]
  · intro hK f
    exact norm_of_subsingleton f

end DenseTests
