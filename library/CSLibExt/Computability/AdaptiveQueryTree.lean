/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Basic

/-!
# Decision trees with adaptive binary queries

`OracleInlining.Tree` is a finite procedure that asks keys with Boolean answers and returns a value,
and `OracleInlining.run` gives its query transcript and its output on an oracle. Both keep their full
names from `CSLibExt.Computability.Complexity.AdaptiveOracleInlining`, which imports this module.
-/

@[expose] public section

namespace OracleInlining

/-- **Finite procedure with adaptive binary answers.**
A leaf returns its value. An internal node asks its key and branches to the false or true
continuation. Repeated keys and early termination are allowed.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 2 exercises, Exercise 12, p. 63,
<https://theory.cs.princeton.edu/complexity/book.pdf>. These trees represent bounded oracle
interactions in the exercise. -/
inductive Tree (K V : Type*) where
  | done (v : V) | ask (k : K) (no yes : Tree K V)
  deriving Repr

/-- **Run a procedure and return its ordered query transcript and output.**
The oracle is a deterministic Boolean-valued function of keys. Every query on the chosen
path appears once at its actual position; calls on unchosen branches do not appear.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 2 exercises, Exercise 12, p. 63,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This finite execution semantics makes
the adaptive substitution precise. -/
def run {K V} (a : K → Bool) : Tree K V → List K × V
  | .done v => ([],v)
  | .ask k n y => let r := if a k then run a y else run a n; (k::r.1,r.2)

end OracleInlining
