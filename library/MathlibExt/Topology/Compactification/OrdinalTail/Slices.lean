/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Compactification.OrdinalTail.Oscillation
public import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Tactic

/-!
# Uniform stabilization for a compact parameter
-/

public noncomputable section

open Set Function Filter Ordinal Order Topology Cardinal
open scoped Topology Cardinal Ordinal
namespace Topology.OrdinalTail

universe u v w
variable {o : Ordinal.{u}}

/-- **A metric observation on an ordinal segment of uncountable cofinality is constant on a tail.**
If $\lambda$ has uncountable cofinality, each continuous map from $[0, \lambda)$ to a metric
space has a cutoff beyond which it agrees exactly with its value at the cutoff.

Source: O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§19′2x, 19.Kx, printed p. 102, for context on compactifications only.
The ordinal statement here is derived. -/
theorem stationary {M : Type*} [MetricSpace M] (cof : ℵ₀ < o.cof) (f : C(Iio o, M)) :
    ∃ a : Iio o, ∀ x ≥ a, f x = f a := by
  classical
  choose b hb using fun n : ℕ => small_tail cof f (ε := 1/((n : ℝ)+1)) (by positivity)
  let a : Iio o := ⟨⨆ n, (b n).val, Ordinal.lift_iSup_lt_of_lt_cof (by simpa using cof)
    (fun n => (b n).property)⟩
  have le (n : ℕ) : b n ≤ a := le_ciSup (f := fun n => (b n).val) Ordinal.bddAbove_of_small n
  refine ⟨a, fun x hx => ?_⟩; by_contra ne
  obtain ⟨n, lt⟩ := exists_nat_one_div_lt (dist_pos.mpr ne)
  exact lt.not_ge (hb n x ((le n).trans hx) a (le n)).le

/-- **One ordinal cutoff freezes every compact-parameter slice of a continuous metric map.**
For a continuous map $f:[0, \lambda)\times K\to M$ with $K$ compact, $M$ metric, and
$\lambda$ of uncountable cofinality, one cutoff works for all $k\in K$: after it the entire
slice equals the continuous slice at the cutoff. No separation assumption on $K$ is needed.

Source: O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§19′2x, 19.Kx, printed p. 102, for context on compactifications only.
The ordinal statement here is derived. -/
theorem uniform_cutoff {K M : Type*} [TopologicalSpace K] [CompactSpace K] [MetricSpace M]
    (cof : ℵ₀ < o.cof) (f : C(Iio o × K, M)) : ∃ a : Iio o, ∀ x ≥ a, ∀ k : K,
      f (x, k) = f (a, k) := by
  obtain ⟨a, ha⟩ := stationary cof (ContinuousMap.curry f)
  exact ⟨a, fun x hx k => congrArg (fun z : C(K, M) => z k) (ha x hx)⟩

end Topology.OrdinalTail
