/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# Completeness of bounded continuous maps into a closed Euclidean set

For a metric space `X` and a closed set `F ⊆ ℝⁿ`, the bounded continuous maps `X → F`, with the
supremum distance `d_∞(f, g) = sup_x ‖f x - g x‖₂` taken in `[0, ∞]`, form a complete space:
every `d_∞`-Cauchy sequence converges uniformly, and for `d_∞`, to a bounded continuous map
`X → F`.

## Main results

* `MathlibExt.Topology.ContinuousMap.BoundedComplete.boundedContinuousMaps_complete`: the
  statement above.

## Implementation notes

Maps are functions `X → EuclideanSpace ℝ (Fin n)` with values in `F`, so the difference in `d_∞`
is taken in `ℝⁿ`, and `d_∞` is the supremum of the extended norms `‖f x - g x‖ₑ`. A
`d_∞`-Cauchy sequence is uniformly Cauchy. Its pointwise limit exists because `ℝⁿ` is complete,
lies in `F` because `F` is closed, is continuous as a uniform limit, and is bounded because it is
uniformly close to one term of the sequence.

Mathlib's `BoundedContinuousFunction.instCompleteSpace` is a stronger form of this result: it
allows any topological domain and any complete pseudometric target, for Mathlib's own supremum
distance on `X →ᵇ F`.
-/

@[expose] public section

open Filter Topology
open scoped ENNReal

namespace MathlibExt.Topology.ContinuousMap.BoundedComplete

/-- **Completeness of bounded continuous maps into a closed Euclidean set.** Let $X$ be a metric
space and $F$ a closed subset of $\mathbb{R}^n$ with its Euclidean distance. Write $C_b(X, F)$
for the continuous maps $f : X \to F$ for which $\|f(x)\|_2$ is bounded as $x$ ranges over $X$.
Give this space the supremum metric

$$d_\infty(f, g) = \sup_{x \in X} \|f(x) - g(x)\|_2,$$

with the supremum taken in the nonnegative extended reals (it is finite for bounded maps). Then
$C_b(X, F)$ is complete: every $d_\infty$-Cauchy sequence converges uniformly, and for
$d_\infty$, to a bounded continuous map from $X$ to $F$. The difference in the formula is taken
in $\mathbb{R}^n$; $F$ need not be a vector subspace.

Source: [D. R. Wilkins, *Course 221* (Michaelmas Term 2006, §3.10, Theorem 3.21 and
Corollary 3.22, pp. 19–20) (not read; unverified)][wilkins2006course221]. -/
theorem boundedContinuousMaps_complete {X : Type*} [MetricSpace X] {n : ℕ}
    {F : Set (EuclideanSpace ℝ (Fin n))} (hF : IsClosed F) :
    let Cb : Set (X → EuclideanSpace ℝ (Fin n)) :=
      {f | Continuous f ∧ (∀ x, f x ∈ F) ∧ ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C}
    let dInf : (X → EuclideanSpace ℝ (Fin n)) → (X → EuclideanSpace ℝ (Fin n)) → ℝ≥0∞ :=
      fun f g => ⨆ x, ‖f x - g x‖ₑ
    ∀ u : ℕ → X → EuclideanSpace ℝ (Fin n), (∀ k, u k ∈ Cb) →
      (∀ ε > 0, ∃ N, ∀ j ≥ N, ∀ k ≥ N, dInf (u j) (u k) < ε) →
      ∃ g ∈ Cb, TendstoUniformly u g atTop ∧ Tendsto (fun k => dInf (u k) g) atTop (𝓝 0) := by
  intro Cb dInf u hu hcauchy
  simp only [Cb, dInf, Set.mem_ofPred_eq] at hu hcauchy ⊢
  have hUC : UniformCauchySeqOn u atTop Set.univ := by
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hcauchy (ENNReal.ofReal ε) (ENNReal.ofReal_pos.2 hε)
    refine ⟨N, fun j hj k hk x _ => ?_⟩
    have h1 : ENNReal.ofReal (dist (u j x) (u k x)) ≤ ⨆ y, ‖u j y - u k y‖ₑ := by
      rw [dist_eq_norm, ofReal_norm]
      exact le_iSup (fun y => ‖u j y - u k y‖ₑ) x
    exact (ENNReal.ofReal_lt_ofReal_iff hε).1 (h1.trans_lt (hN j hj k hk))
  have hlim : ∀ x, ∃ y, Tendsto (fun k => u k x) atTop (𝓝 y) := fun x =>
    cauchySeq_tendsto_of_complete (hUC.cauchySeq (Set.mem_univ x))
  choose g hg using hlim
  have hunif : TendstoUniformly u g atTop := by
    rw [← tendstoUniformlyOn_univ]
    exact hUC.tendstoUniformlyOn_of_tendsto fun x _ => hg x
  have hdist := Metric.tendstoUniformly_iff.1 hunif
  refine ⟨g, ⟨hunif.continuous (Frequently.of_forall fun k => (hu k).1),
    fun x => hF.mem_of_tendsto (hg x) (Eventually.of_forall fun k => (hu k).2.1 x), ?_⟩,
    hunif, ?_⟩
  · obtain ⟨N, hN⟩ := (hdist 1 one_pos).exists
    obtain ⟨C, hC⟩ := (hu N).2.2
    refine ⟨C + 1, fun x => ?_⟩
    have h1 := hN x
    have h2 := norm_sub_norm_le (g x) (u N x)
    rw [dist_eq_norm] at h1
    linarith [hC x]
  · rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    obtain ⟨r, -, hr, hrε⟩ := ENNReal.lt_iff_exists_real_btwn.1 hε
    have hrpos : 0 < r := ENNReal.ofReal_pos.1 hr
    filter_upwards [hdist r hrpos] with k hk
    refine iSup_le fun x => ?_
    rw [← ofReal_norm, ← dist_eq_norm, dist_comm]
    exact (ENNReal.ofReal_le_ofReal (hk x).le).trans hrε.le

end MathlibExt.Topology.ContinuousMap.BoundedComplete
