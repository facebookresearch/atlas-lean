/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.AsymptomaticTravelReproductionNumber
import Mathlib.Tactic.NormNum

/-!
# Tests for asymptomatic infection and travel restrictions

Two interior parameter choices give the same nonzero reproduction number after changing
the latent progression rate, travel fraction and population size. Endpoint examples also
cover zero transmission and exclusively noninfectious asymptomatic cases.

Source: V. Colizza, A. Barrat, M. Barthélemy, A.-J. Valleron and A. Vespignani,
"Modeling the worldwide spread of pandemic influenza: baseline case and containment
interventions", PLoS Medicine 4(1) (2007), e13, Methods, "The Model" and
"Reproductive Number R0", https://doi.org/10.1371/journal.pmed.0040013.
-/

open MathlibExt.Biology.Epidemiology.NextGenerationMatrix
open WantedExt.Biology.AsymptomaticTravelReproductionNumberWanted

namespace DomainsTest.Biology.AsymptomaticTravelReproductionNumber

example :
    R0 (infectionMatrix 3 (1 / 2) 100 100)
      (transitionMatrix 4 2 (1 / 3) (2 / 5)) = 5 / 4 := by
  rw [R0_eq 3 4 2 (1 / 3) (2 / 5) (1 / 2) 100
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Set.mem_Icc]) (by norm_num [Set.mem_Icc])
    (by norm_num [Set.mem_Icc])]
  norm_num

example :
    R0 (infectionMatrix 3 (1 / 2) 250 250)
      (transitionMatrix (1 / 7) 2 (1 / 3) (4 / 5)) = 5 / 4 := by
  rw [R0_eq 3 (1 / 7) 2 (1 / 3) (4 / 5) (1 / 2) 250
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Set.mem_Icc]) (by norm_num [Set.mem_Icc])
    (by norm_num [Set.mem_Icc])]
  norm_num

example :
    R0 (infectionMatrix 0 (1 / 2) 100 100)
      (transitionMatrix 4 2 (1 / 3) (2 / 5)) = 0 := by
  rw [R0_eq 0 4 2 (1 / 3) (2 / 5) (1 / 2) 100
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Set.mem_Icc]) (by norm_num [Set.mem_Icc])
    (by norm_num [Set.mem_Icc])]
  norm_num

example :
    R0 (infectionMatrix 3 0 100 100)
      (transitionMatrix 4 2 1 (2 / 5)) = 0 := by
  rw [R0_eq 3 4 2 1 (2 / 5) 0 100
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Set.mem_Icc]) (by norm_num [Set.mem_Icc])
    (by norm_num [Set.mem_Icc])]
  norm_num

end DomainsTest.Biology.AsymptomaticTravelReproductionNumber
