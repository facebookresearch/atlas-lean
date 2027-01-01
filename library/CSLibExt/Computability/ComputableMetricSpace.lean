/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Computability.Partrec
public import Mathlib.Topology.MetricSpace.Basic

@[expose] public section

namespace CSLibExt.Computability.ComputableMetricSpace

/-- **Uniformly computable names.** Relative to indexed reference points $(s_i)_{i\in I}$
in a metric space, a family $(x_j)_{j\in J}$ has uniformly computable names if one
algorithm returns an index $e(j,k)$ with $d(s_{e(j,k)},x_j)<2^{-k}$ for every $j$ and
$k$. The effective codings of $I$ and $J$ specify the inputs and outputs of the
algorithm. For a singleton family this is the condition that its point has a
computable name. -/
def HasUniformlyComputableNames {X : Type*} [_metric : MetricSpace X]
    {I J : Type*} [_codeI : Primcodable I] [_codeJ : Primcodable J]
    (s : I → X) (x : J → X) : Prop :=
  ∃ e : J × ℕ → I, Computable e ∧
    ∀ (j : J) (k : ℕ), dist (s (e (j, k))) (x j) < (1 / 2 : ℝ) ^ k

/-- **Effective dense sequence.** A sequence $(s_i)_{i\in\mathbb N}$ in a metric
space is dense and effective if its range is dense and the distances $d(s_i,s_j)$
have uniformly computable rational approximations: from $i,j,k$ one can obtain
$m,n\in\mathbb N$ with $\left|\frac{m}{n+1}-d(s_i,s_j)\right|<2^{-k}$. -/
def IsEffectiveDenseSequence {X : Type*} [_metric : MetricSpace X] (s : ℕ → X) : Prop :=
  DenseRange s ∧
    HasUniformlyComputableNames
      (fun p : ℕ × ℕ => (p.1 : ℝ) / ((p.2 : ℝ) + 1))
      (fun p : ℕ × ℕ => dist (s p.1) (s p.2))

end CSLibExt.Computability.ComputableMetricSpace
