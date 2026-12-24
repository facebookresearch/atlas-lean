/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.AffineQuadraticSurdsThroughFifty
meta import MathlibExt.NumberTheory.AffineQuadraticSurdsThroughFifty

#print axioms MetaMathlibExt.first_repetitions_of_the_continued_fractions_of_shifted_square_roots

open MetaMathlibExt MetaMathlibExt.FriendlySurds

-- $D=2$ has preperiod two and period two; $D=3$ is purely periodic with period eight.
#guard rad 0 == 2 && first 0 == 2 && period 0 == 2
#guard rad 1 == 3 && first 1 == 0 && period 1 == 8
#guard rad 12 == 17 && first 12 == 1 && period 12 == 6
#guard lengths 0 == 2 && frequencies 0 == 1 && lengths 2 == 6 && frequencies 2 == 10

/-- The quotients of $(3+2\sqrt2)/5$ repeat with the stored period from the stored preperiod
(both equal to two, by the checks above). -/
example : periodicAt 0 (first 0) (period 0) :=
  (first_repetitions_of_the_continued_fractions_of_shifted_square_roots.2.1 0).1
