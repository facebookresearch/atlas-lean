/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ArithmeticFunction.OddPerfectSupport.Batches

/-!
# Branches for the square of five

The search with exponent two has a long branch in which the next
unlisted primes include eleven, thirteen, seventeen, and nineteen.
Name the two lists where we separate the larger subtrees. Each name
is defined using the same expansions and cuts as in the proof.
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.OddPerfectSupport

/-- Take the first choice three times after expanding the initial state
for exponent two. -/
def squareSeventeen : List Position :=
  let a := (expand false (expand false (startAt 2))).take 1
  let b := (expand false a).take 1
  (expand false b).take 1

/-- Expand the branch with the later exponent alternatives at thirteen,
eleven, and seventeen and the first choice of the new base after seventeen. -/
def squareBands : List Position :=
  let a := (expand false squareSeventeen).drop 1
  let b := (expand false a).take 1
  let c := (expand false b).drop 1
  let d := (expand false c).drop 1
  expand false d

end MetaMathlibExt.OddPerfectSupport
