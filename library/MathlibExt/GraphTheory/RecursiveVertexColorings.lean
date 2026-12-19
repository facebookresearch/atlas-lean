/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import MathlibExt.Computability.TuringMachine.Recursive.Equiv

/-!
# Recursive vertex colorings

For a graph on a vertex set `V ⊆ ℕ` and an integer `k ≥ 1`, `recursivelyKColorable` gives the
proposition that a total computable function `f : ℕ → ℕ` colors every vertex with a color in
`{1, …, k}` and gives adjacent vertices distinct colors, pinned by an `Iff` to that existence
statement.

## Main definitions

* `recursivelyKColorable`: recursive `k`-colorability of a graph on a subset of `ℕ`.

## Implementation notes

The proposition is the existence statement itself, so the `Iff` holds by `Iff.rfl`. The
hypothesis `1 ≤ k` describes the instances of the definition; the proposition does not use it.
The declaration keeps the full name of the statement it realizes, in the namespace
`MathlibExt.GraphTheory.RecursiveVertexColoringsWanted`.

## References

* W. Gasarch, *A survey of recursive combinatorics*, *Handbook of Recursive Mathematics*,
  vol. 2 (1998), §5.1, Definitions 5.2 and 5.6, pp. 30–31 of
  https://www.cs.umd.edu/~gasarch/papers/rcombsur.pdf.
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.GraphTheory.RecursiveVertexColoringsWanted

-- The hypothesis `1 ≤ k` belongs to the statement and is kept: the source defines recursive
-- `k`-colorability for `k ≥ 1`, and the proposition does not use it. The unused-variables linter
-- is off for this reason.
set_option linter.unusedVariables false in
/-- **Recursive vertex colorings.** For a vertex set `V ⊆ ℕ` and an integer `k ≥ 1`,
a graph on `V` is recursively `k`-colorable when there exists a total computable function
`f : ℕ → ℕ` assigning every vertex a color in `{1, …, k}` and assigning distinct colors
to adjacent vertices. The returned proposition records this definition; computability
concerns the color-selection function itself.

Source: W. Gasarch, *A survey of recursive combinatorics*,
*Handbook of Recursive Mathematics*, vol. 2 (1998), §5.1, Definitions 5.2 and 5.6,
pp. 30–31 of the [author's copy](https://www.cs.umd.edu/~gasarch/papers/rcombsur.pdf). -/
def recursivelyKColorable (V : Set ℕ) (G : SimpleGraph V) (k : ℕ) (hk : 1 ≤ k) :
    {p : Prop // p ↔ ∃ f : ℕ → ℕ, Computable f ∧
      (∀ v : V, 1 ≤ f v.val ∧ f v.val ≤ k) ∧
      (∀ v w : V, G.Adj v w → f v.val ≠ f w.val)} :=
  ⟨∃ f : ℕ → ℕ, Computable f ∧
      (∀ v : V, 1 ≤ f v.val ∧ f v.val ≤ k) ∧
      (∀ v w : V, G.Adj v w → f v.val ≠ f w.val), Iff.rfl⟩

end MathlibExt.GraphTheory.RecursiveVertexColoringsWanted
