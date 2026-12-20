/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PairedQuarticFrobeniusTypesThroughFiveHundred
meta import MathlibExt.NumberTheory.PairedQuarticFrobeniusTypesThroughFiveHundred

#print axioms MetaMathlibExt.joint_frobenius_degrees_of_two_quartics_through_prime_499

open MetaMathlibExt.LeidenQuartics

-- First complete splittings: $f$ at 83 and $g$ at 29.
#guard primes 22 == 83 && pattern 22 false == [1, 1, 1, 1]
#guard primes 9 == 29 && pattern 9 true == [1, 1, 1, 1]
-- Repeated factors of $g$ at 2 and 5.
#guard primes 0 == 2 && pattern 0 true == [] && primes 2 == 5 && pattern 2 true == []
#guard (factors 22 false).length == 4 && list 22 (1, 5, 0, 0, 0) == [5, 1]
#guard partA 2 == [1, 3] && partB 2 == [2, 2] && census 2 2 == 18
