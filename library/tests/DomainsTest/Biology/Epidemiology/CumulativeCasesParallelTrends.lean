/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.CumulativeCasesParallelTrends

/-!
# Failure of parallel trends for cumulative epidemic cases: tests

The full name and universe of the theorem that the failure of parallel trends is proved under.
-/

namespace DomainsTest.Biology.Epidemiology.CumulativeCasesParallelTrends

open WantedExt.Biology.CumulativeCasesParallelTrendsWanted

-- The theorem is stated at any universe of the sample space.
example := @cumulative_cases_parallel_trends_failure.{0}

end DomainsTest.Biology.Epidemiology.CumulativeCasesParallelTrends
