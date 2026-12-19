/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`lean/ComparatorChallenges/RyserOddExtensions.lean`, lines 50–66
(`openai/math` at `3344da59991ed94f9ba711217b29c1d760badfa6`).
Original copyright notice: none stated in the source file.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: OpenAI (project attribution in `lean/formalization.yaml`).
Adapted portion: the odd-extension part of `eventualOddFailures_and_infinite`.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Nat.Prime.Defs
public import MathlibExt.Combinatorics.SetFamily.PartiteHypergraph

/-! # Counterexamples to Ryser's covering conjecture in odd extension degrees -/

namespace SetFamily

/-- **Ryser counterexamples in odd extension degrees.** This is a proof target from
Theorem 1.1 of the cited preprint, not a construction proved here.

The preprint claims that for every sufficiently large prime
`p ≡ 2 (mod 3)`, there is a threshold `D ≥ 3`, depending on `p`, such that every odd `d ≥ D`
admits a nonempty finite intersecting, `r`-partite and `r`-uniform hypergraph of rank
`r = p ^ d + 1`. Its matching number is `1` and its vertex cover number is `r`, so its vertex
cover number exceeds `(r - 1)` times its matching number.

Source: OpenAI, *A counterexample to Ryser's covering conjecture* (September 23, 2026),
[Theorem 1.1][paper]; see the [comparator statement][comparator], first conjunct.

[paper]: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/A-Counterexample-to-Rysers-Covering-Conjecture-September-23-2026/paper.pdf
[comparator]: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/RyserOddExtensions.lean#L50-L66
-/
public theorem_wanted ryser_counterexamples_in_odd_extension_degrees :
    ∃ P : ℕ, ∀ p : ℕ, P ≤ p → p.Prime → p % 3 = 2 →
      ∃ D : ℕ, 3 ≤ D ∧ ∀ d : ℕ, D ≤ d → Odd d →
        let r := p ^ d + 1
        ∃ (m : ℕ) (H : Finset (Finset (Fin m))) (part : Fin m → Fin r),
          0 < r ∧ H.Nonempty ∧ IsPartiteUniform H part ∧ IsUniform H r ∧ IsIntersecting H ∧
            (∃ C, IsVertexCover H C) ∧ matchingNumber H = 1 ∧ vertexCoverNumber H = r ∧
            (r - 1) * matchingNumber H < vertexCoverNumber H

end SetFamily
