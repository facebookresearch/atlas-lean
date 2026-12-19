/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
public import MathlibExt.Topology.ArithmeticalSelfSimilarCompactSetDerived
public import MathlibExt.Topology.ArithmeticalSelfSimilarCompactSetLayerEnumTendsto
public import MathlibExt.Topology.ArithmeticalSelfSimilarCompactSetIsArithmeticalCompactSetDerivedSetIterate
public import MathlibExt.Topology.ArithmeticalSelfSimilarCompactSetUnionLayers
public import MathlibExt.Topology.ArithmeticalSelfSimilarCompactSetIsSelfSimilarCompactSetEnumeration

namespace MetaMathlibExt

@[expose] public section

open Ordinal Filter Topology
open scoped Pointwise

/-- **The closure of $T_0$ is an arithmetical compact set (Theorem 2).** Let $T_0$ be the set of
reals $n / 3^k$, where $n$ and $k$ are natural numbers, $n$ is stable and
$\lVert n \rVert = 3k + 2$ (with $\lVert n \rVert$ the integer complexity of $n$), and let $K$ be
the closure of $T_0$ in $\mathbb{R}$. Then $K$ is an arithmetical compact set of module $3$ and
ratio $3$, and for every natural number $n \ge 1$ the stability gauge $\lVert n \rVert_K$ of $K$
with module $3$ and ratio $3$ equals the stable complexity $\lVert n \rVert_{\mathrm{st}}$.

Source: J. Arias de Reyna, *Arithmetical Self-Similar Compact Sets*, INTEGERS 24
(2024), Article A21, Theorem 2. -/
public theorem_wanted isArithmeticalCompactSet_closure_complexityLayerZero :
    IsArithmeticalCompactSet (closure complexityLayerZero) 3 3 ∧
      ∀ n : ℕ, 0 < n → stabilityGauge (closure complexityLayerZero) 3 3 n = stableComplexity n

end

end MetaMathlibExt
