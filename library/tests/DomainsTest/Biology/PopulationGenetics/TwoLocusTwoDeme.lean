/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.TwoLocusTwoDeme
import Mathlib.Tactic.Convert
import Mathlib.Tactic.NormNum

/-!
# Tests of the two-locus two-deme projection

`DomainsTest.Biology.PopulationGenetics.TwoLocusTwoDeme.params` and
`DomainsTest.Biology.PopulationGenetics.TwoLocusTwoDeme.state` give asymmetric,
nonzero selection, migration, recombination and linkage disequilibria.
`DomainsTest.Biology.PopulationGenetics.TwoLocusTwoDeme.state_valid` verifies
membership in the state space; all four gametes have positive frequencies in
both demes. `DomainsTest.Biology.PopulationGenetics.TwoLocusTwoDeme.deme_one` and
`DomainsTest.Biology.PopulationGenetics.TwoLocusTwoDeme.deme_two` apply
`WantedExt.Biology.TwoLocusTwoDemeWanted.twoLocusTwoDeme_gamete_projection` to
check the three derivatives numerically in each deme.

## References

A. Akerman and R. Bürger, "The consequences of gene flow for local
adaptation and differentiation: a two-locus two-deme model", Journal of
Mathematical Biology 68 (2014), Section 2, fitness scheme (2.1), assumption
(2.3a), gamete equations (2.5) and dynamics (2.7),
https://doi.org/10.1007/s00285-013-0660-z.
-/

namespace DomainsTest.Biology.PopulationGenetics.TwoLocusTwoDeme

open WantedExt.Biology.TwoLocusTwoDemeWanted
open MathlibExt.Biology.PopulationGenetics.Linkage

private noncomputable def params : Params where
  α k := if k then 2 else -3
  β k := if k then 5 else -7
  m k := if k then 1 / 10 else 2 / 15
  ρ := 1 / 6
  ρ_nonneg := by norm_num
  m_nonneg k := by cases k <;> norm_num
  α_sign := by norm_num
  β_sign := by norm_num

private noncomputable def state : State where
  p k := if k then 3 / 5 else 1 / 3
  q k := if k then 2 / 5 else 3 / 4
  D k := if k then 1 / 50 else -1 / 24

private theorem state_valid : IsState state := by
  constructor
  · intro k ⟨a, b⟩
    cases k <;> cases a <;> cases b <;> norm_num [gameteLaw, state]
  · intro k
    cases k <;> norm_num [linkageDiseq, gameteLaw, state]

private theorem deme_one :
    pDot params (fun j => gameteLaw state j) true = 83 / 150 ∧
    qDot params (fun j => gameteLaw state j) true = 51 / 40 ∧
    dDot params (fun j => gameteLaw state j) true = -41 / 6000 := by
  convert twoLocusTwoDeme_gamete_projection params state true state_valid using 1 <;>
    norm_num [params, state]

private theorem deme_two :
    pDot params (fun j => gameteLaw state j) false = -611 / 1800 ∧
    qDot params (fun j => gameteLaw state j) false = -1481 / 1200 ∧
    dDot params (fun j => gameteLaw state j) false = -913 / 9000 := by
  convert twoLocusTwoDeme_gamete_projection params state false state_valid using 1 <;>
    norm_num [params, state]

end DomainsTest.Biology.PopulationGenetics.TwoLocusTwoDeme
