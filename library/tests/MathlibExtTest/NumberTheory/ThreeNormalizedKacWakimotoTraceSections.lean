/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ThreeNormalizedKacWakimotoTraceSections
meta import MathlibExt.NumberTheory.ThreeNormalizedKacWakimotoTraceSections

#print axioms MetaMathlibExt.three_normalized_trace_series_and_a_two_triangular_number_census

open MetaMathlibExt.OnoThreeTraces

-- Triangular numbers of positive and negative integers, and the character modulo four.
#guard triangular 4 == 10
#guard triangular (-5) == 10
#guard chi 1 == 1 && chi 3 == -1 && chi 6 == 0
-- One coefficient identity from the main theorem.
example : PowerSeries.coeff 96 (K (-1)) = 0 :=
  MetaMathlibExt.three_normalized_trace_series_and_a_two_triangular_number_census.2.2.2.2.1
