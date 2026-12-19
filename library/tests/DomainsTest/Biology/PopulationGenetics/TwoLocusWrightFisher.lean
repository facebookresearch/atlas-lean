/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.PopulationGenetics.TwoLocusWrightFisher
import Mathlib.Tactic.NormNum

/-!
# Tests for the two-locus haploid Wright–Fisher chain

With selection coefficients $s_j = s_k = 1$, the chromosome $PP$ has fitness
$(3 / 2) (3 / 2) = 9 / 4$ and the chromosome $PQ$ has fitness $(3 / 2) (1 / 2) = 3 / 4$. In a
population of two chromosomes, both $PP$, the frequency of $PP$ is $1$ and that of $QQ$ is $0$.
For two chromosomes, with no selection and no recombination, the chain started at a census $c_0$
has first census $c_0$ with probability one.
-/

namespace DomainsTest.Biology.PopulationGenetics.TwoLocusWrightFisher

open WantedExt.Biology.TwoLocusWrightFisherWanted

example : haploidFitness 1 1 (true, true) = 9 / 4 := by
  norm_num [haploidFitness]

example : haploidFitness 1 1 (true, false) = 3 / 4 := by
  norm_num [haploidFitness]

example :
    censusFreq 1 ⟨fun g => if g = (true, true) then 2 else 0, by decide⟩ (true, true) = 1 := by
  norm_num [censusFreq]

example :
    censusFreq 1 ⟨fun g => if g = (true, true) then 2 else 0, by decide⟩ (false, false) = 0 := by
  norm_num [censusFreq]

example (c₀ : Census 1) :
    (twoLocusHaploidWrightFisherChain 1 0 0 0 one_pos ⟨by norm_num, by norm_num⟩
      ⟨by norm_num, by norm_num⟩ ⟨le_rfl, zero_le_one⟩ c₀).1 {ω | ω 0 = c₀} = 1 :=
  (twoLocusHaploidWrightFisherChain 1 0 0 0 one_pos ⟨by norm_num, by norm_num⟩
    ⟨by norm_num, by norm_num⟩ ⟨le_rfl, zero_le_one⟩ c₀).2.2.2.1

end DomainsTest.Biology.PopulationGenetics.TwoLocusWrightFisher
