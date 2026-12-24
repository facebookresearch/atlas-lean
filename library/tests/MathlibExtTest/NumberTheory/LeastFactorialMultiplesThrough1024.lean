/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.LeastFactorialMultiplesThrough1024
meta import MathlibExt.NumberTheory.LeastFactorialMultiplesThrough1024

#print axioms MetaMathlibExt.least_factorial_multiples_of_composite_integers_through_1024

open MetaMathlibExt.SteinFactorial

#guard n 0 = 4
#guard n 957 = 961
#guard composites.card = 851
-- s(4) = 4 with largest prime factor 2; s(961) = 62 with largest prime factor 31.
#guard threshold 0 = 4
#guard largest 0 = 2
#guard threshold 957 = 62
#guard largest 957 = 31
