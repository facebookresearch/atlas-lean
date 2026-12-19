/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`lean/ComparatorChallenges/InfiniteMatroid.lean` (OpenAI, `openai/math` at `3344da59`):
Copyright (c) OpenAI.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: OpenAI (no individual authors are named in the source).
Adapted portion: the ambient type and `self_dual_infinite_counterexample` statement.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.Matroid.PackingCovering

namespace Matroid

/-- **Two self-dual matroids with no packing-covering partition, as a statement to prove.**
Let `D` be the disjoint union, over all natural numbers `m`, of Boolean functions on `m` bits,
including zero-bit functions. Show that the type `E = ℤ × D` is countably infinite and admits two
self-dual matroids, both with ground set all of `E`, such that no union of one independent set
from each is `E`, and that the same pair has no packing-covering partition, with covering in the
contractions onto the retained covering part.

Source: OpenAI, [`docs/185.md`][scope], the challenge's scope note. The packing/covering
conjecture it refers to is Conjecture 1.2 of N. Bowler and J. Carmesin, *Matroid intersection,
base packing and base covering for infinite matroids*, arXiv:1202.3409v2 (2012), p. 3.

[scope]: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/185.md
-/
public theorem_wanted self_dual_infinite_counterexample :
    let E := ℤ × ((m : ℕ) × ((Fin m → Bool) → Bool))
    Countable E ∧ Infinite E ∧
      ∃ M₀ M₁ : Matroid E,
        M₀.E = Set.univ ∧ M₁.E = Set.univ ∧
        M₀.dual = M₀ ∧ M₁.dual = M₁ ∧
        (∀ I₀ I₁ : Set E, M₀.Indep I₀ → M₁.Indep I₁ → I₀ ∪ I₁ ≠ Set.univ) ∧
        ¬ M₀.HasPackingCovering M₁

end Matroid
