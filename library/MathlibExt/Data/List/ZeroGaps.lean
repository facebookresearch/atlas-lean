/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Basic

/-! # Zero-gap coordinates for binary words: rendering and parsing -/

@[expose] public section
namespace ZeroGaps

/-- **Render a list of completed zero gaps and a final zero tail.**
Each completed length emits that many zeros followed by one, even for a zero-length gap.
The final length emits only zeros. In particular the empty word has no completed gap and
final length zero.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 2,
§2.3, p. 4, <https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The
source expression repeats bounded gaps ending in one, then emits a final gap. -/
def render (gs : List Nat) (tail : Nat) : List Bool := match gs with
  | [] => List.replicate tail false
  | n::ns => List.replicate n false ++ true :: render ns tail

/-- **Parse the gap lengths, including empty initial and trailing gaps.**
Scan left to right with the current run length. A one commits a completed gap and resets
the counter. At end of input return the final count separately; the public input to the
scan can include zeros already counted on the left.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 2,
§2.3, p. 4, <https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. This
parser implements the expression's factorization. -/
def scan : Nat → List Bool → List Nat × Nat
  | n, [] => ([],n)
  | n, false::w => scan (n+1) w
  | n, true::w => let r := scan 0 w; (n::r.1,r.2)

end ZeroGaps
