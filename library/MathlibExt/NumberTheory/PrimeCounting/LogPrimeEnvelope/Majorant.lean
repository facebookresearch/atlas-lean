/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.PrimeCounting.LogPrimeEnvelope.Mass
import MathlibExt.NumberTheory.PrimeCounting.LogPrimeEnvelope.Band0
import MathlibExt.NumberTheory.PrimeCounting.LogPrimeEnvelope.Band1
import MathlibExt.NumberTheory.PrimeCounting.LogPrimeEnvelope.Band2
import MathlibExt.NumberTheory.PrimeCounting.LogPrimeEnvelope.Band3
import MathlibExt.NumberTheory.PrimeCounting.LogPrimeEnvelope.Band4
import MathlibExt.NumberTheory.PrimeCounting.LogPrimeEnvelope.Band5
import MathlibExt.NumberTheory.PrimeCounting.LogPrimeEnvelope.Band6
import MathlibExt.NumberTheory.PrimeCounting.LogPrimeEnvelope.Band7
import MathlibExt.NumberTheory.PrimeCounting.LogPrimeEnvelope.Band8
import MathlibExt.NumberTheory.PrimeCounting.LogPrimeEnvelope.Band9

/-!
# A step majorant for the signed sum of floors

The first ten blocks have 131072 entries each. Beyond them the reciprocal
sum controls the difference, without further enumeration.
-/

namespace MetaMathlibExt.LogPrimeEnvelope

/-- At every natural number the signed floor sum is at most one plus the
number of attained thresholds, with a further 1384 from 1310720 onwards. -/
public theorem majorant (u : ℕ) :
    floors pos u - floors neg u ≤
      1 + countSteps steps u + (if 1310720 ≤ u then 1384 else 0) := by
  split
  · exact tail_comparison ‹_›
  rw [add_zero]
  by_cases h0 : u < 131072
  · exact comparison (by decide) (by decide) band0 (by omega) (by omega)
  by_cases h1 : u < 262144
  · exact comparison (by decide) (by decide) band1 (by omega) (by omega)
  by_cases h2 : u < 393216
  · exact comparison (by decide) (by decide) band2 (by omega) (by omega)
  by_cases h3 : u < 524288
  · exact comparison (by decide) (by decide) band3 (by omega) (by omega)
  by_cases h4 : u < 655360
  · exact comparison (by decide) (by decide) band4 (by omega) (by omega)
  by_cases h5 : u < 786432
  · exact comparison (by decide) (by decide) band5 (by omega) (by omega)
  by_cases h6 : u < 917504
  · exact comparison (by decide) (by decide) band6 (by omega) (by omega)
  by_cases h7 : u < 1048576
  · exact comparison (by decide) (by decide) band7 (by omega) (by omega)
  by_cases h8 : u < 1179648
  · exact comparison (by decide) (by decide) band8 (by omega) (by omega)
  exact comparison (by decide) (by decide) band9 (by omega) (by omega)

end MetaMathlibExt.LogPrimeEnvelope
