/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Karp.Clique
import CSLibExt.Computability.Complexity.Karp.CliqueCorrect

/-!
# INDEPENDENT-SET with a fixed target size

For a natural number $t$, the decision problem `indSetDecOfSize t` is INDEPENDENT-SET
(`Cslib.Complexity.Karp.indSetDec`) restricted to instances whose target size is $t$: it accepts
the encoding $1^t\,0\,1^n\,0\,b$ of a graph on $n$ vertices with target size $t$ exactly when the
graph has an independent set of exactly $t$ vertices, and it rejects every other bit string. This
file defines it and shows that it rejects every instance whose graph has fewer than $t$ vertices.
That fixed-size INDEPENDENT-SET is decidable in polynomial time is the statement
`Cslib.Complexity.Karp.indSetDecOfSize_mem_P`.

## Main definitions

* `Cslib.Complexity.Karp.indSetDecOfSize`.

## Main statements

* `Cslib.Complexity.Karp.indSetDecOfSize_encodeKG_of_lt`.

## Implementation notes

* The instances, their encoding and their graphs are those of `indSetDec`, through
  `Cslib.Complexity.Karp.kgDec`.

## References

* [L. Mančinska, P. Spaas, T. Spirig and M. Vernooij, *Gap-preserving reductions and
  RE-completeness of independent set games*][mancinska2025independentset]
  (arXiv:2505.05253v2: Section 1, p. 5).
-/

public section

set_option autoImplicit false

namespace Cslib.Complexity.Karp

/-- **INDEPENDENT-SET with target size $t$.** For a natural number $t$, the decision problem
accepts a bit string $x$ exactly when, writing $1$ for true and $0$ for false,
$x = 1^t\,0\,1^n\,0\,b$ for some natural number $n$ and a list of bits $b$ with one entry for each
pair $i < j < n$, such that the graph on $\{0, \dots, n-1\}$ given by $b$ has an independent set
of exactly $t$ vertices. In that graph, distinct $i$ and $j$ are adjacent when the bit of the pair
$\{i, j\}$ is true, the pairs being listed with $i$ ascending and, for each $i$, $j$ descending.

Source: [L. Mančinska, P. Spaas, T. Spirig and M. Vernooij, *Gap-preserving reductions and
RE-completeness of independent set games* (arXiv:2505.05253v2: Section 1, p. 5, the independent
sets of size $t$ of a graph)][mancinska2025independentset]. -/
noncomputable def indSetDecOfSize (t : ℕ) : MetaMathlibExt.ComplexityTheory.DecisionProblem :=
  kgDec fun _ k G => k = t ∧ ∃ s, G.IsNIndepSet k s

/-- `indSetDecOfSize t` is the language of graph instances with target size $t$ and an
independent set of that size. -/
theorem indSetDecOfSize_eq (t : ℕ) :
    indSetDecOfSize t = kgDec fun _ k G => k = t ∧ ∃ s, G.IsNIndepSet k s := by
  unfold indSetDecOfSize
  rfl

/-- **Fewer vertices than the target size.** For natural numbers $n < t$ and every list of bits
$b$, the decision problem INDEPENDENT-SET with target size $t$ rejects the bit string
$1^t\,0\,1^n\,0\,b$.

Source: the ATLAS roadmap page *Polynomial-time decision for independent sets of fixed size*,
which states that the answer is no when $n < t$. -/
theorem indSetDecOfSize_encodeKG_of_lt {t n : ℕ} (bits : List Bool) (h : n < t) :
    indSetDecOfSize t (encodeKG t n bits) = false := by
  -- A graph on `n` vertices has no independent set of `t > n` vertices.
  rw [Bool.eq_false_iff, ne_eq, indSetDecOfSize, kgDec_encodeKG_eq_true]
  rintro ⟨-, -, s, hs⟩
  have hcard := s.card_le_univ
  rw [hs.card_eq, Fintype.card_fin] at hcard
  omega

end Cslib.Complexity.Karp
