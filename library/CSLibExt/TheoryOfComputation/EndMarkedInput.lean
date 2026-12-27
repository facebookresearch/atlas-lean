/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Init

/-!
# End-marked input

The left and right end-markers `⊢` and `⊣`, the alphabet `Σ̃ = Σ ∪ {⊢, ⊣}` extended by them,
and the reading of an input word `w ∈ Σ*` as `⊢w⊣`, for realtime automata that read their
input once, from left to right, between the two end-markers.

## Implementation notes

The declarations keep the namespace `Cslib.RealtimeA1CAWanted` of the realtime alternating
one-counter automata, whose module imports this one, so that their pages keep their links.
-/

@[expose] public section

namespace Cslib.RealtimeA1CAWanted

/-- **End-markers.** The left end-marker `⊢` and the right end-marker `⊣`. -/
inductive EndMarker where
  | left : EndMarker
  | right : EndMarker
deriving DecidableEq

/-- **End-marked alphabet.** The extended alphabet `Σ̃ = Σ ∪ {⊢, ⊣}`. The markers
are separate constructors, so they lie outside `Σ` by construction. -/
inductive ExtSym (Symbol : Type*) where
  | sym : Symbol → ExtSym Symbol
  | marker : EndMarker → ExtSym Symbol
deriving DecidableEq

/-- **End-marked input.** An input `w ∈ Σ*` read as `⊢w⊣`. -/
def extendInput {Symbol : Type*} (w : List Symbol) : List (ExtSym Symbol) :=
  ExtSym.marker EndMarker.left :: (w.map ExtSym.sym) ++ [ExtSym.marker EndMarker.right]

end Cslib.RealtimeA1CAWanted
