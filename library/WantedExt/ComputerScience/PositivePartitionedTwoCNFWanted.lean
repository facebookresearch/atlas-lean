/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Complexity.Classes
public import CSLibExt.Computability.CookLevin

@[expose] public section

namespace Cslib.Complexity.Classes

/-- **Satisfying-assignment count for positive partitioned 2-CNF.**
Return the number of satisfying assignments of the encoded formula. The input is
`n₁` true bits, a false bit, `n₂` true bits, a false bit, and exactly `n₁ * n₂` adjacency
bits in row-major order. Entry `(i, j)` is true precisely when the clause `Xᵢ ∨ Yⱼ` occurs.
Assignments include all `n₁ + n₂` variables, including isolated vertices. Malformed inputs
have count zero. -/
noncomputable def positivePartitionedTwoCNFCount (input : List Bool) : ℕ :=
  match Cslib.CookLevin.readUnaryLength input with
  | none => 0
  | some (n₁, rest) =>
    match Cslib.CookLevin.readUnaryLength rest with
    | none => 0
    | some (n₂, edges) =>
      if edges.length = n₁ * n₂ then
        Set.ncard {a : (Fin n₁ → Bool) × (Fin n₂ → Bool) |
          ∀ (i : Fin n₁) (j : Fin n₂),
            edges.getD (i.val * n₂ + j.val) false = true →
              a.1 i = true ∨ a.2 j = true}
      else 0

/-- **Counting satisfying assignments of positive partitioned 2-CNF formulas is #P-complete.**
For disjoint finite Boolean variable sets `X₁, …, Xₙ₁` and `Y₁, …, Yₙ₂` and a bipartite
edge set `E`, count the assignments satisfying `⋀ (i, j) ∈ E, (Xᵢ ∨ Yⱼ)`. Partition sizes
are encoded in unary, followed by the row-major adjacency matrix, as in
`positivePartitionedTwoCNFCount`; malformed inputs return zero. All declared variables,
including isolated vertices, are counted. Completeness uses polynomial-time adaptive oracle
reductions, as in `SharpPComplete`.

Source: N. Dalvi and D. Suciu, "The dichotomy of probabilistic inference for unions of
conjunctive queries", Journal of the ACM 59(6), Article 30 (2012), Theorem 5.1 in the authors'
copy <https://homes.cs.washington.edu/~suciu/jacm-dichotomy.pdf>, credited there to
J. S. Provan and M. O. Ball, "The complexity of counting cuts and of computing the probability
that a graph is connected", SIAM Journal on Computing 12(4) (1983). -/
theorem_wanted positivePartitionedTwoCNFCount_sharpPComplete :
    SharpPComplete positivePartitionedTwoCNFCount

end Cslib.Complexity.Classes
