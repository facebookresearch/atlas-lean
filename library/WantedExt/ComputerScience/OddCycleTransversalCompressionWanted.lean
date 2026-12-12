/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.DynamicProgramming.OddCycleTransversalCompression

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.OddCycleTransversal.Compression

open Finset

noncomputable section

open Classical in
/-- **Odd cycle transversal compression via minimum vertex separators.**
For the finite simple graph of an odd cycle transversal instance, a transversal `Z`
of size `k + 1` and a proper two-colouring of its complement, there are at most
`3^(k+1)` independent three-way guesses. For each guess, a size-at-most-`k`
transversal with the guessed intersection and colours exists exactly when the
change and retain sets have a separator `X` with `|Z₀| + |X| ≤ k`.
Every such separator reconstructs the transversal `Z₀ ∪ X`, certifying the
existing feasibility predicate. The additive budget avoids truncated natural
subtraction when `|Z₀| > k`; when `|Z₀| ≤ k` it is the page's `|X| ≤ k - |Z₀|`.
Separators may delete terminals, including intersections of the two terminal sets.
A maximum integral flow exists, and every maximum flow yields a minimum separator
by residual reachability, with cardinality equal to its value. This specifies the
flow reduction used for the compression oracle of `iterativeCompression`.

Sources: Reed, Smith and Vetta, "Finding Odd Cycle Transversals", Operations
Research Letters 32(4), 2004; Hüffner, "Algorithm Engineering for Optimal Graph
Bipartization", Journal of Graph Algorithms and Applications 13(2), 2009, §4.2;
Cygan et al., *Parameterized Algorithms*, Springer, 2015, §4.1.1 (p. 80) and
§4.4, Lemmas 4.15 and 4.16 (pp. 92–94), with `W = Z₁ ∪ Z₂` in `G - Z₀`.
https://www.mimuw.edu.pl/~malcin/book/parameterized-algorithms.pdf
Hüffner builds the vertex-split network. The sources do not state its
capacities, the existence of a maximum integral flow, or the minimum
separator read off residual reachability.
-/
theorem_wanted oddCycleTransversalCompression
    (i : OddCycleTransversalInstance) (Z : Finset (Fin i.1))
    (hZ : Z.card = i.2.2 + 1) (fstar : (Remaining i Z).Coloring (Fin 2)) :
    Fintype.card {g : Guess i Z // IsValidGuess g} ≤ 3 ^ (i.2.2 + 1) ∧
      ∀ g : Guess i Z, IsValidGuess g →
        let C := change g fstar
        let R := retain g fstar
        ((∃ X', IsCompression g X') ↔
          ∃ X : Finset (Outside i Z),
            (part g 0).card + X.card ≤ i.2.2 ∧ Separates C R X) ∧
        (∀ X : Finset (Outside i Z),
          (part g 0).card + X.card ≤ i.2.2 → Separates C R X →
            IsCompression g (part g 0 ∪ X.image Subtype.val) ∧
              OddCycleTransversalFeasible i) ∧
        (∃ f : SplitVertex i Z → SplitVertex i Z → ℕ, IsMaximumFlow C R f) ∧
        (∀ f : SplitVertex i Z → SplitVertex i Z → ℕ, IsMaximumFlow C R f →
          let X := flowSeparator C R f
          Separates C R X ∧ X.card = flowValue f ∧
            ∀ Y : Finset (Outside i Z), Separates C R Y → X.card ≤ Y.card)

end

end MetaMathlibExt.Complexity.NPComplete.OddCycleTransversal.Compression
