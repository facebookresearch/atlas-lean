/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.PNat.Defs
public import Mathlib.Data.Finset.Defs

@[expose] public section

namespace Cslib.ComputerScience.ThresholdAutomatonSketch

/-- **Threshold comparison.** An atom compares $m x$ with
$e_0+\sum_{i\in I}e_i p_i$, requiring or excluding one of the three order outcomes.
The multiplier is a positive integer literal or an indeterminate. Each affine coefficient
is an integer literal or an indeterminate from the same set. -/
structure GuardAtom (X P S : Type*) where
  /-- **Tested counter.** The coordinate $x$ on the left of the comparison. -/
  counter : X
  /-- **Counter multiplier.** The entry $m$ multiplying the tested counter. -/
  multiplier : ℕ+ ⊕ S
  /-- **Constant coefficient.** The entry $e_0$ independent of the parameters. -/
  offset : ℤ ⊕ S
  /-- **Parameter indices.** The finite set $I$ over which the affine sum is taken. -/
  indices : Finset P
  /-- **Parameter coefficients.** The entry $e_i$ multiplying $p_i$ for each $i\in I$;
  entries outside $I$ are ignored. -/
  weight : P → ℤ ⊕ S
  /-- **Order outcome.** The distinguished outcome $o\in\{<,=,>\}$ of comparing the
  left side with the right side. -/
  outcome : Ordering
  /-- **Comparison polarity.** If true the outcome must be $o$; otherwise it must
  differ from $o$. -/
  agrees : Bool

/-- **Threshold-automaton sketch.** A sketch has one initial location and, for each rule,
a source, a destination, a finite conjunction of threshold comparisons, and a fixed
increment in $\{0,1\}$ for each counter. The same coefficient indeterminates are
available in every rule. -/
structure Sketch (L X P S R : Type*) where
  /-- **Initial location.** The location $a$ occupied by every process initially. -/
  initial : L
  /-- **Rule source.** The location from which rule $r$ takes one process. -/
  src : R → L
  /-- **Rule destination.** The location to which rule $r$ sends that process. -/
  dst : R → L
  /-- **Rule guard.** The list of comparisons that must all hold before $r$ fires;
  the empty list imposes no condition. -/
  tests : R → List (GuardAtom X P S)
  /-- **Counter increments.** A true entry at $(r,x)$ adds one to counter $x$ when
  rule $r$ fires; a false entry adds zero. -/
  adds : R → X → Bool

end Cslib.ComputerScience.ThresholdAutomatonSketch
