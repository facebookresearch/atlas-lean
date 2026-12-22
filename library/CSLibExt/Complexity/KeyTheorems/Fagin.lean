/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.KeyTheorems.Fagin.NPOfESO
public import CSLibExt.Complexity.KeyTheorems.Fagin.ESOOfNP

/-!
# Fagin's theorem: NP is existential second-order logic

`fagin`: for an isomorphism-closed class `K` of finite graphs, the decision problem accepting
exactly the bit strings that decode to a member `(n, t)` of `K` with `|t| = n²` is in NP iff `K`
is existential second-order definable. The two directions are
`faginEncodings_mem_NP_of_definable` and `faginESODefinable_of_mem_NP`.

Source:
R. Fagin, "Generalized first-order spectra and polynomial-time recognizable sets", in
Complexity of Computation, SIAM-AMS Proceedings 7 (1974), 43-73.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.Fagin

/-- **Fagin's theorem: NP is existential second-order logic.** Let $K$ be a class of finite
graphs, each given as a pair $(n, t)$ of a number $n$ of vertices and a row-major edge table $t$
(a list of booleans), and suppose that $K$ is closed under graph isomorphism. Then the decision
problem that accepts exactly the bitstrings decoding to a member $(n, t)$ of $K$ whose edge table
has length $n^2$ is in NP if and only if $K$ is definable in existential second-order logic:
there are a first-order formula $\varphi$, a number $k$ and a boolean $b$ such that a graph
$(n, t)$ whose edge table has length $n^2$ belongs to $K$ exactly when either $n > 0$ and some
$k$ relations on its vertices, together with its edge relation, make $\varphi$ true (with every
free variable of $\varphi$ denoting vertex $0$), or $n = 0$ and $b$ is true.

Source: R. Fagin,
"Generalized first-order spectra and polynomial-time recognizable sets", in Complexity of
Computation, SIAM-AMS Proceedings 7 (1974), 43-73. -/
public theorem fagin :
    ∀ K : Set FaginGraph, faginIsoClosed K →
      (faginEncodings K ∈ MetaMathlibExt.ComplexityTheory.NP ↔ faginESODefinable K) :=
  fun K hK => ⟨faginESODefinable_of_mem_NP K hK, faginEncodings_mem_NP_of_definable K⟩

end MetaMathlibExt.Complexity.KeyTheorems.Fagin
